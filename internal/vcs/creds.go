// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package vcs

import (
	"context"
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"
	"crypto/sha256"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"time"
)

const maxSavedCredentialsPerUser = 32

// CredentialSummary is the public, secret-redacted representation returned to UI callers.
type CredentialSummary struct {
	ID          string    `json:"id"`
	Host        string    `json:"host"`
	Forge       ForgeKind `json:"forge"`
	Kind        AuthKind  `json:"kind"` // pat | ssh_key
	Username    string    `json:"username,omitempty"`
	AuthorName  string    `json:"authorName,omitempty"`
	AuthorEmail string    `json:"authorEmail,omitempty"`
	SecretHint  string    `json:"secretHint"`
	UpdatedAt   string    `json:"updatedAt"`
}

// UpsertCredentialInput defines a user's per-host PAT or SSH key registration payload.
type UpsertCredentialInput struct {
	Host        string    `json:"host"`
	Forge       ForgeKind `json:"forge,omitempty"`
	Kind        AuthKind  `json:"kind"` // pat | ssh_key
	Username    string    `json:"username,omitempty"`
	Secret      string    `json:"secret"`
	AuthorName  string    `json:"authorName,omitempty"`
	AuthorEmail string    `json:"authorEmail,omitempty"`
}

// SharedCredentialRule defines a server-managed shared Git credential restricted by host and repo path prefixes.
type SharedCredentialRule struct {
	Host            string    `json:"host"`
	Forge           ForgeKind `json:"forge,omitempty"`
	Kind            AuthKind  `json:"kind"` // pat | ssh_key
	Username        string    `json:"username,omitempty"`
	Token           string    `json:"token,omitempty"`
	SSHKeyFile      string    `json:"sshKeyFile,omitempty"`
	SSHPrivateKey   string    `json:"sshPrivateKey,omitempty"`
	AllowedPrefixes []string  `json:"allowedPrefixes"` // Required (e.g. ["formal-lab/"] or ["*"])
	CommitterName   string    `json:"committerName,omitempty"`
	CommitterEmail  string    `json:"committerEmail,omitempty"`
}

// StoredUserCredential represents a validated per-user Git host credential record passed to or
// returned from a `Vault` backend. `Vault` implementations are responsible for encrypting `Secret` at rest.
type StoredUserCredential struct {
	CredentialSummary
	OwnerID string `json:"ownerId"`
	Secret  string `json:"-"`
}

// StoredDeployKey represents an Ed25519 SSH deploy keypair bound to a workspace in a `Vault`.
// `Vault` implementations are responsible for encrypting `PrivateKey` at rest.
type StoredDeployKey struct {
	WorkspaceID string `json:"workspaceId"`
	PublicKey   string `json:"publicKey"`
	PrivateKey  []byte `json:"-"`
	CreatedAt   string `json:"createdAt"`
}

// Vault abstracts persistence and encryption-at-rest for per-user Git credentials and
// per-workspace SSH deploy keys so external deployments can replace the default AES-256-GCM
// `vault.json` implementation (`FileVault`) with a database or KMS-backed store.
type Vault interface {
	ListUserCredentials(ctx context.Context, ownerID string) ([]CredentialSummary, error)
	ResolveUserCredential(ctx context.Context, ownerID, host string, kind AuthKind) (*StoredUserCredential, error)
	UpsertUserCredential(ctx context.Context, rec StoredUserCredential) (CredentialSummary, error)
	DeleteUserCredential(ctx context.Context, ownerID, credID string) error

	GetDeployKey(ctx context.Context, wsID string) (*StoredDeployKey, error)
	PutDeployKey(ctx context.Context, key StoredDeployKey, overwrite bool) (*StoredDeployKey, error)
	DeleteDeployKey(ctx context.Context, wsID string) error
}

var _ Vault = (*FileVault)(nil)

type storedUserCred struct {
	ID              string    `json:"id"`
	OwnerID         string    `json:"ownerId"`
	Host            string    `json:"host"`
	Forge           ForgeKind `json:"forge"`
	Kind            AuthKind  `json:"kind"`
	Username        string    `json:"username,omitempty"`
	AuthorName      string    `json:"authorName,omitempty"`
	AuthorEmail     string    `json:"authorEmail,omitempty"`
	SecretHint      string    `json:"secretHint"`
	EncryptedSecret string    `json:"encryptedSecret"`
	UpdatedAt       string    `json:"updatedAt"`
}

type storedDeployKey struct {
	WorkspaceID   string `json:"workspaceId"`
	PublicKey     string `json:"publicKey"`
	EncryptedPriv string `json:"encryptedPriv"`
	CreatedAt     string `json:"createdAt"`
}

type vaultDiskFormat struct {
	Version    int                        `json:"version"`
	UserCreds  map[string]storedUserCred  `json:"userCreds"`
	DeployKeys map[string]storedDeployKey `json:"deployKeys"`
}

// FileVault is the default single-node `Vault` implementation backed by an AES-256-GCM encrypted
// `vault.json` file (or in-memory AES-256-GCM storage when `vaultDir` is empty).
type FileVault struct {
	vaultPath string
	aead      cipher.AEAD

	mu         sync.RWMutex
	userCreds  map[string]storedUserCred
	deployKeys map[string]storedDeployKey
}

// NewFileVault constructs an AES-256-GCM encrypted `FileVault` backed by `vaultDir/vault.json`.
// When `vaultDir` is empty, secrets remain AES-256-GCM encrypted in memory without touching disk.
func NewFileVault(vaultDir, masterKeyRaw string) (*FileVault, error) {
	var vaultPath string
	var keyBytes []byte

	if strings.TrimSpace(vaultDir) != "" {
		absDir, err := filepath.Abs(vaultDir)
		if err != nil {
			return nil, err
		}
		if err := os.MkdirAll(absDir, 0o700); err != nil {
			return nil, fmt.Errorf("failed to create VCS credential vault directory: %w", err)
		}
		_ = os.Chmod(absDir, 0o700)
		vaultPath = filepath.Join(absDir, "vault.json")

		if strings.TrimSpace(masterKeyRaw) != "" {
			keyBytes = deriveMasterKey(masterKeyRaw)
		} else {
			var kErr error
			keyBytes, kErr = loadOrCreateMasterKeyFile(filepath.Join(absDir, "master.key"))
			if kErr != nil {
				return nil, kErr
			}
		}
	} else {
		if strings.TrimSpace(masterKeyRaw) != "" {
			keyBytes = deriveMasterKey(masterKeyRaw)
		} else {
			keyBytes = make([]byte, 32)
			_, _ = rand.Read(keyBytes)
		}
	}

	block, err := aes.NewCipher(keyBytes)
	if err != nil {
		return nil, err
	}
	aead, err := cipher.NewGCM(block)
	if err != nil {
		return nil, err
	}

	v := &FileVault{
		vaultPath:  vaultPath,
		aead:       aead,
		userCreds:  make(map[string]storedUserCred),
		deployKeys: make(map[string]storedDeployKey),
	}
	if vaultPath != "" {
		if err := v.loadFromDisk(); err != nil {
			return nil, err
		}
	}
	return v, nil
}

func checkVaultContext(ctx context.Context) error {
	if ctx != nil {
		return ctx.Err()
	}
	return nil
}

func (v *FileVault) encryptSecret(plaintext []byte, aad string) (string, error) {
	nonce := make([]byte, v.aead.NonceSize())
	if _, err := rand.Read(nonce); err != nil {
		return "", err
	}
	sealed := v.aead.Seal(nonce, nonce, plaintext, []byte(aad))
	return base64.StdEncoding.EncodeToString(sealed), nil
}

func (v *FileVault) decryptSecret(encoded, aad string) ([]byte, error) {
	raw, err := base64.StdEncoding.DecodeString(encoded)
	if err != nil {
		return nil, err
	}
	ns := v.aead.NonceSize()
	if len(raw) < ns {
		return nil, errors.New("corrupted encrypted credential")
	}
	return v.aead.Open(nil, raw[:ns], raw[ns:], []byte(aad))
}

func (v *FileVault) loadFromDisk() error {
	if v.vaultPath == "" {
		return nil
	}
	raw, err := os.ReadFile(v.vaultPath)
	if err != nil {
		if os.IsNotExist(err) {
			return nil
		}
		return err
	}
	var disk vaultDiskFormat
	if err := json.Unmarshal(raw, &disk); err != nil {
		return fmt.Errorf("corrupted VCS vault file: %w", err)
	}
	if disk.UserCreds != nil {
		v.userCreds = disk.UserCreds
	}
	if disk.DeployKeys != nil {
		v.deployKeys = disk.DeployKeys
	}
	return nil
}

func (v *FileVault) persistLocked() error {
	if v.vaultPath == "" {
		return nil
	}
	disk := vaultDiskFormat{
		Version:    1,
		UserCreds:  v.userCreds,
		DeployKeys: v.deployKeys,
	}
	encoded, err := json.MarshalIndent(disk, "", "  ")
	if err != nil {
		return err
	}
	dir := filepath.Dir(v.vaultPath)
	tmp, err := os.CreateTemp(dir, ".vault-tmp-*")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	if _, wErr := tmp.Write(append(encoded, '\n')); wErr != nil {
		_ = tmp.Close()
		_ = os.Remove(tmpName)
		return wErr
	}
	if cErr := tmp.Close(); cErr != nil {
		_ = os.Remove(tmpName)
		return cErr
	}
	_ = os.Chmod(tmpName, 0o600)
	if rErr := os.Rename(tmpName, v.vaultPath); rErr != nil {
		_ = os.Remove(tmpName)
		return rErr
	}
	return nil
}

func (v *FileVault) ListUserCredentials(ctx context.Context, ownerID string) ([]CredentialSummary, error) {
	if err := checkVaultContext(ctx); err != nil {
		return nil, err
	}
	if v == nil || strings.TrimSpace(ownerID) == "" {
		return nil, nil
	}
	v.mu.RLock()
	var out []CredentialSummary
	for _, rec := range v.userCreds {
		if rec.OwnerID != ownerID {
			continue
		}
		out = append(out, CredentialSummary{
			ID:          rec.ID,
			Host:        rec.Host,
			Forge:       rec.Forge,
			Kind:        rec.Kind,
			Username:    rec.Username,
			AuthorName:  rec.AuthorName,
			AuthorEmail: rec.AuthorEmail,
			SecretHint:  rec.SecretHint,
			UpdatedAt:   rec.UpdatedAt,
		})
	}
	v.mu.RUnlock()

	sortCredentialSummaries(out)
	return out, nil
}

func (v *FileVault) ResolveUserCredential(ctx context.Context, ownerID, host string, kind AuthKind) (*StoredUserCredential, error) {
	if err := checkVaultContext(ctx); err != nil {
		return nil, err
	}
	if v == nil || ownerID == "" || host == "" {
		return nil, nil
	}
	v.mu.RLock()
	defer v.mu.RUnlock()

	for _, rec := range v.userCreds {
		if rec.OwnerID == ownerID && rec.Host == host && rec.Kind == kind {
			aad := fmt.Sprintf("user:%s:%s:%s:%s", rec.ID, rec.OwnerID, rec.Host, rec.Kind)
			secretBytes, dErr := v.decryptSecret(rec.EncryptedSecret, aad)
			if dErr != nil {
				return nil, fmt.Errorf("failed to decrypt stored Git credential for %s: %w", host, dErr)
			}
			return &StoredUserCredential{
				CredentialSummary: CredentialSummary{
					ID:          rec.ID,
					Host:        rec.Host,
					Forge:       rec.Forge,
					Kind:        rec.Kind,
					Username:    rec.Username,
					AuthorName:  rec.AuthorName,
					AuthorEmail: rec.AuthorEmail,
					SecretHint:  rec.SecretHint,
					UpdatedAt:   rec.UpdatedAt,
				},
				OwnerID: rec.OwnerID,
				Secret:  string(secretBytes),
			}, nil
		}
	}
	return nil, nil
}

func (v *FileVault) UpsertUserCredential(ctx context.Context, in StoredUserCredential) (CredentialSummary, error) {
	if err := checkVaultContext(ctx); err != nil {
		return CredentialSummary{}, err
	}
	if v == nil {
		return CredentialSummary{}, errors.New("credential vault is not configured")
	}

	v.mu.Lock()
	defer v.mu.Unlock()

	recID := ""
	for id, existing := range v.userCreds {
		if existing.OwnerID == in.OwnerID && existing.Host == in.Host && existing.Kind == in.Kind {
			recID = id
			break
		}
	}
	if recID == "" {
		count := 0
		for _, existing := range v.userCreds {
			if existing.OwnerID == in.OwnerID {
				count++
			}
		}
		if count >= maxSavedCredentialsPerUser {
			return CredentialSummary{}, fmt.Errorf("maximum number of saved Git credentials (%d) reached", maxSavedCredentialsPerUser)
		}
		recID = strings.TrimSpace(in.ID)
		if recID == "" {
			recID = newCredRecordID()
		}
	}

	aad := fmt.Sprintf("user:%s:%s:%s:%s", recID, in.OwnerID, in.Host, in.Kind)
	enc, err := v.encryptSecret([]byte(in.Secret), aad)
	if err != nil {
		return CredentialSummary{}, err
	}

	updatedAt := strings.TrimSpace(in.UpdatedAt)
	if updatedAt == "" {
		updatedAt = time.Now().UTC().Format(time.RFC3339)
	}
	hint := in.SecretHint
	if hint == "" {
		hint = maskSecretHint(in.Kind, in.Secret)
	}

	rec := storedUserCred{
		ID:              recID,
		OwnerID:         in.OwnerID,
		Host:            in.Host,
		Forge:           in.Forge,
		Kind:            in.Kind,
		Username:        in.Username,
		AuthorName:      in.AuthorName,
		AuthorEmail:     in.AuthorEmail,
		SecretHint:      hint,
		EncryptedSecret: enc,
		UpdatedAt:       updatedAt,
	}
	prev, hadPrev := v.userCreds[recID]
	v.userCreds[recID] = rec
	if pErr := v.persistLocked(); pErr != nil {
		if hadPrev {
			v.userCreds[recID] = prev
		} else {
			delete(v.userCreds, recID)
		}
		return CredentialSummary{}, pErr
	}

	return CredentialSummary{
		ID:          rec.ID,
		Host:        rec.Host,
		Forge:       rec.Forge,
		Kind:        rec.Kind,
		Username:    rec.Username,
		AuthorName:  rec.AuthorName,
		AuthorEmail: rec.AuthorEmail,
		SecretHint:  rec.SecretHint,
		UpdatedAt:   rec.UpdatedAt,
	}, nil
}

func (v *FileVault) DeleteUserCredential(ctx context.Context, ownerID, credID string) error {
	if err := checkVaultContext(ctx); err != nil {
		return err
	}
	if v == nil {
		return ErrCredentialNotFound
	}
	v.mu.Lock()
	defer v.mu.Unlock()

	rec, exists := v.userCreds[credID]
	if !exists || rec.OwnerID != ownerID {
		return ErrCredentialNotFound
	}
	delete(v.userCreds, credID)
	if err := v.persistLocked(); err != nil {
		v.userCreds[credID] = rec
		return err
	}
	return nil
}

func (v *FileVault) GetDeployKey(ctx context.Context, wsID string) (*StoredDeployKey, error) {
	if err := checkVaultContext(ctx); err != nil {
		return nil, err
	}
	if v == nil || wsID == "" {
		return nil, nil
	}
	v.mu.RLock()
	dk, ok := v.deployKeys[wsID]
	v.mu.RUnlock()
	if !ok {
		return nil, nil
	}
	var priv []byte
	if dk.EncryptedPriv != "" {
		decrypted, err := v.decryptSecret(dk.EncryptedPriv, "deploy:"+wsID)
		if err != nil {
			return nil, err
		}
		priv = decrypted
	}
	return &StoredDeployKey{
		WorkspaceID: dk.WorkspaceID,
		PublicKey:   dk.PublicKey,
		PrivateKey:  priv,
		CreatedAt:   dk.CreatedAt,
	}, nil
}

func (v *FileVault) PutDeployKey(ctx context.Context, key StoredDeployKey, overwrite bool) (*StoredDeployKey, error) {
	if err := checkVaultContext(ctx); err != nil {
		return nil, err
	}
	if v == nil || strings.TrimSpace(key.WorkspaceID) == "" {
		return nil, errors.New("workspace ID is required")
	}
	wsID := strings.TrimSpace(key.WorkspaceID)

	v.mu.Lock()
	defer v.mu.Unlock()

	if existing, ok := v.deployKeys[wsID]; ok && !overwrite {
		var priv []byte
		if existing.EncryptedPriv != "" {
			dec, dErr := v.decryptSecret(existing.EncryptedPriv, "deploy:"+wsID)
			if dErr != nil {
				return nil, dErr
			}
			priv = dec
		}
		return &StoredDeployKey{
			WorkspaceID: existing.WorkspaceID,
			PublicKey:   existing.PublicKey,
			PrivateKey:  priv,
			CreatedAt:   existing.CreatedAt,
		}, nil
	}

	enc, err := v.encryptSecret(key.PrivateKey, "deploy:"+wsID)
	if err != nil {
		return nil, err
	}
	createdAt := strings.TrimSpace(key.CreatedAt)
	if createdAt == "" {
		createdAt = time.Now().UTC().Format(time.RFC3339)
	}
	prev, hadPrev := v.deployKeys[wsID]
	v.deployKeys[wsID] = storedDeployKey{
		WorkspaceID:   wsID,
		PublicKey:     key.PublicKey,
		EncryptedPriv: enc,
		CreatedAt:     createdAt,
	}
	if pErr := v.persistLocked(); pErr != nil {
		if hadPrev {
			v.deployKeys[wsID] = prev
		} else {
			delete(v.deployKeys, wsID)
		}
		return nil, pErr
	}
	cpPriv := append([]byte(nil), key.PrivateKey...)
	return &StoredDeployKey{
		WorkspaceID: wsID,
		PublicKey:   key.PublicKey,
		PrivateKey:  cpPriv,
		CreatedAt:   createdAt,
	}, nil
}

func (v *FileVault) DeleteDeployKey(ctx context.Context, wsID string) error {
	if err := checkVaultContext(ctx); err != nil {
		return err
	}
	if v == nil || wsID == "" {
		return nil
	}
	v.mu.Lock()
	defer v.mu.Unlock()
	rec, exists := v.deployKeys[wsID]
	if !exists {
		return nil
	}
	delete(v.deployKeys, wsID)
	if err := v.persistLocked(); err != nil {
		v.deployKeys[wsID] = rec
		return err
	}
	return nil
}

// BrokerConfig configures `CredentialBroker` with an optional custom `Vault` backend
// (defaulting to `FileVault` using `VaultDir` and `MasterKeyRaw` when `Vault` is nil).
type BrokerConfig struct {
	Vault        Vault
	VaultDir     string
	MasterKeyRaw string
	AllowAmbient bool
	SharedRules  []SharedCredentialRule
}

// CredentialBroker manages the 4-tier Git credential hierarchy while delegating secret persistence
// and encryption-at-rest to a pluggable `Vault` implementation (`FileVault` by default).
type CredentialBroker struct {
	vault        Vault
	allowAmbient bool
	sharedRules  []SharedCredentialRule
}

// LoadSharedRulesFromJSON parses a JSON file containing `[]SharedCredentialRule`.
func LoadSharedRulesFromJSON(filePath string) ([]SharedCredentialRule, error) {
	trimmed := strings.TrimSpace(filePath)
	if trimmed == "" {
		return nil, nil
	}
	raw, err := os.ReadFile(trimmed)
	if err != nil {
		return nil, fmt.Errorf("failed to read shared Git credentials file %q: %w", trimmed, err)
	}
	var rules []SharedCredentialRule
	if err := json.Unmarshal(raw, &rules); err != nil {
		return nil, fmt.Errorf("invalid JSON in shared Git credentials file %q: %w", trimmed, err)
	}
	for i := range rules {
		r := &rules[i]
		r.Host = NormalizeCredentialHost(r.Host)
		if r.Host == "" {
			return nil, fmt.Errorf("shared Git credential rule #%d is missing host", i+1)
		}
		if len(r.AllowedPrefixes) == 0 {
			return nil, fmt.Errorf("shared Git credential rule for %q requires non-empty allowedPrefixes", r.Host)
		}
		if r.SSHKeyFile != "" && r.SSHPrivateKey == "" {
			kb, kErr := os.ReadFile(r.SSHKeyFile)
			if kErr != nil {
				return nil, fmt.Errorf("failed to read shared SSH key file %q: %w", r.SSHKeyFile, kErr)
			}
			r.SSHPrivateKey = string(kb)
		}
	}
	return rules, nil
}

func NewCredentialBroker(cfg BrokerConfig) (*CredentialBroker, error) {
	vault := cfg.Vault
	if vault == nil {
		fv, err := NewFileVault(cfg.VaultDir, cfg.MasterKeyRaw)
		if err != nil {
			return nil, err
		}
		vault = fv
	}
	return &CredentialBroker{
		vault:        vault,
		allowAmbient: cfg.AllowAmbient,
		sharedRules:  cfg.SharedRules,
	}, nil
}

func (b *CredentialBroker) AllowAmbient() bool {
	return b != nil && b.allowAmbient
}

func (b *CredentialBroker) HasSharedRules() bool {
	return b != nil && len(b.sharedRules) > 0
}

func deriveMasterKey(raw string) []byte {
	trimmed := strings.TrimSpace(raw)
	if len(trimmed) == 64 {
		if decoded, err := hex.DecodeString(trimmed); err == nil && len(decoded) == 32 {
			return decoded
		}
	}
	if decoded, err := base64.StdEncoding.DecodeString(trimmed); err == nil && len(decoded) == 32 {
		return decoded
	}
	sum := sha256.Sum256([]byte(trimmed))
	return sum[:]
}

func loadOrCreateMasterKeyFile(keyPath string) ([]byte, error) {
	if existing, err := os.ReadFile(keyPath); err == nil {
		trimmed := strings.TrimSpace(string(existing))
		if decoded, dErr := hex.DecodeString(trimmed); dErr == nil && len(decoded) == 32 {
			return decoded, nil
		}
	}
	var raw [32]byte
	if _, err := rand.Read(raw[:]); err != nil {
		return nil, err
	}
	hexStr := hex.EncodeToString(raw[:]) + "\n"
	if err := os.WriteFile(keyPath, []byte(hexStr), 0o600); err != nil {
		return nil, fmt.Errorf("failed to persist VCS vault key: %w", err)
	}
	_ = os.Chmod(keyPath, 0o600)
	return raw[:], nil
}

// NormalizeCredentialHost extracts a canonical lowercase hostname from either a bare host or a full Git URL.
func NormalizeCredentialHost(raw string) string {
	s := strings.TrimSpace(raw)
	if s == "" {
		return ""
	}
	if parsed, err := ParseRemoteURL(s); err == nil && parsed.Host != "" {
		return parsed.Host
	}
	return normalizeHostPattern(s)
}

func maskSecretHint(kind AuthKind, secret string) string {
	t := strings.TrimSpace(secret)
	if kind == AuthSSHKey {
		return "SSH private key"
	}
	if len(t) <= 8 {
		return "••••"
	}
	return t[:4] + "••••" + t[len(t)-4:]
}

func newCredRecordID() string {
	var buf [8]byte
	_, _ = rand.Read(buf[:])
	return "cred_" + hex.EncodeToString(buf[:])
}

func sortCredentialSummaries(items []CredentialSummary) {
	sort.Slice(items, func(i, j int) bool {
		if items[i].Host != items[j].Host {
			return items[i].Host < items[j].Host
		}
		return items[i].Kind < items[j].Kind
	})
}

// ListUserCredentials returns redacted credential summaries belonging strictly to `ownerID`.
func (b *CredentialBroker) ListUserCredentials(ctx context.Context, ownerID string) ([]CredentialSummary, error) {
	if err := checkVaultContext(ctx); err != nil {
		return nil, err
	}
	if b == nil || b.vault == nil || strings.TrimSpace(ownerID) == "" {
		return nil, nil
	}
	items, err := b.vault.ListUserCredentials(ctx, strings.TrimSpace(ownerID))
	if err != nil {
		return nil, err
	}
	sortCredentialSummaries(items)
	return items, nil
}

// UpsertUserCredential validates and stores (or updates) a PAT or SSH private key for `(ownerID, host, kind)`.
func (b *CredentialBroker) UpsertUserCredential(ctx context.Context, ownerID string, in UpsertCredentialInput) (CredentialSummary, error) {
	if err := checkVaultContext(ctx); err != nil {
		return CredentialSummary{}, err
	}
	if b == nil || b.vault == nil {
		return CredentialSummary{}, errors.New("credential broker is not configured")
	}
	owner := strings.TrimSpace(ownerID)
	if owner == "" || owner == "system" {
		return CredentialSummary{}, errors.New("authenticated user is required to store Git credentials")
	}
	host := NormalizeCredentialHost(in.Host)
	if host == "" || strings.HasPrefix(host, ".") {
		return CredentialSummary{}, errors.New("valid Git host (e.g. github.com or gitlab.example.edu) is required")
	}
	kind := in.Kind
	if kind == "" {
		kind = AuthPAT
	}
	if kind != AuthPAT && kind != AuthSSHKey {
		return CredentialSummary{}, fmt.Errorf("unsupported credential kind %q (expected pat or ssh_key)", kind)
	}
	secret := strings.TrimSpace(in.Secret)
	if secret == "" {
		return CredentialSummary{}, errors.New("token or SSH private key cannot be empty")
	}
	if len(secret) > 32<<10 {
		return CredentialSummary{}, errors.New("credential secret exceeds maximum size")
	}
	if kind == AuthSSHKey && !strings.Contains(secret, "PRIVATE KEY-----") {
		return CredentialSummary{}, errors.New("SSH key must be a PEM-formatted private key (-----BEGIN ... PRIVATE KEY-----)")
	}

	forgeDriver := DetectForge(host, NormalizeForgeKind(string(in.Forge)))
	rec := StoredUserCredential{
		CredentialSummary: CredentialSummary{
			ID:          newCredRecordID(),
			Host:        host,
			Forge:       forgeDriver.ID(),
			Kind:        kind,
			Username:    strings.TrimSpace(in.Username),
			AuthorName:  sanitizeGitIdentField(in.AuthorName),
			AuthorEmail: sanitizeGitIdentField(in.AuthorEmail),
			SecretHint:  maskSecretHint(kind, secret),
			UpdatedAt:   time.Now().UTC().Format(time.RFC3339),
		},
		OwnerID: owner,
		Secret:  secret,
	}
	return b.vault.UpsertUserCredential(ctx, rec)
}

// DeleteUserCredential removes a stored credential owned by `ownerID`.
func (b *CredentialBroker) DeleteUserCredential(ctx context.Context, ownerID, credID string) error {
	if err := checkVaultContext(ctx); err != nil {
		return err
	}
	if b == nil || b.vault == nil {
		return ErrCredentialNotFound
	}
	return b.vault.DeleteUserCredential(ctx, strings.TrimSpace(ownerID), strings.TrimSpace(credID))
}

// EnsureWorkspaceDeployKey returns the existing Ed25519 deploy public key for `wsID`,
// or generates and stores a fresh keypair when `regenerate == true` or none exists yet.
func (b *CredentialBroker) EnsureWorkspaceDeployKey(ctx context.Context, wsID string, regenerate bool) (string, error) {
	if err := checkVaultContext(ctx); err != nil {
		return "", err
	}
	cleanWs := strings.TrimSpace(wsID)
	if b == nil || b.vault == nil || cleanWs == "" {
		return "", errors.New("workspace ID is required")
	}
	if !regenerate {
		existing, err := b.vault.GetDeployKey(ctx, cleanWs)
		if err != nil {
			return "", err
		}
		if existing != nil && existing.PublicKey != "" {
			return existing.PublicKey, nil
		}
	}

	pub, priv, err := GenerateEd25519DeployKey("proof-forest:" + cleanWs)
	if err != nil {
		return "", err
	}
	saved, err := b.vault.PutDeployKey(ctx, StoredDeployKey{
		WorkspaceID: cleanWs,
		PublicKey:   pub,
		PrivateKey:  priv,
		CreatedAt:   time.Now().UTC().Format(time.RFC3339),
	}, regenerate)
	if err != nil {
		return "", err
	}
	if saved != nil && saved.PublicKey != "" {
		return saved.PublicKey, nil
	}
	return pub, nil
}

// GetWorkspaceDeployPublicKey returns the public SSH deploy key for `wsID` if one has been generated.
func (b *CredentialBroker) GetWorkspaceDeployPublicKey(ctx context.Context, wsID string) (string, error) {
	if err := checkVaultContext(ctx); err != nil {
		return "", err
	}
	cleanWs := strings.TrimSpace(wsID)
	if b == nil || b.vault == nil || cleanWs == "" {
		return "", nil
	}
	dk, err := b.vault.GetDeployKey(ctx, cleanWs)
	if err != nil || dk == nil {
		return "", err
	}
	return dk.PublicKey, nil
}

// DeleteWorkspaceSecrets purges any stored deploy key when a workspace is deleted.
func (b *CredentialBroker) DeleteWorkspaceSecrets(ctx context.Context, wsID string) error {
	if err := checkVaultContext(ctx); err != nil {
		return err
	}
	cleanWs := strings.TrimSpace(wsID)
	if b == nil || b.vault == nil || cleanWs == "" {
		return nil
	}
	return b.vault.DeleteDeployKey(ctx, cleanWs)
}

// Resolve selects the highest-priority applicable credential for `(ownerID, wsID, rawRemoteURL)`:
//  1. Workspace Deploy Key (for SSH remotes when generated on `wsID`)
//  2. Per-User Saved Credential (`ownerID` + `host` matching scheme)
//  3. Server Shared Credential (`host` + `allowedPrefixes` matching `repoPath` and scheme)
//  4. HostAmbient (`AUTH_MODE=none` local binary mode)
//  5. Anonymous (`AuthNone` for public HTTPS clones)
func (b *CredentialBroker) Resolve(ctx context.Context, ownerID, wsID, rawRemoteURL string) (ResolvedCredential, error) {
	if err := checkVaultContext(ctx); err != nil {
		return ResolvedCredential{}, err
	}
	if b == nil {
		return ResolvedCredential{Source: AuthSourceNone, Kind: AuthNone, Forge: ForgeGeneric}, nil
	}

	parsed, pErr := ParseRemoteURL(rawRemoteURL)
	forge := DetectForge(rawRemoteURL, "")

	if pErr == nil {
		isSSH := parsed.Scheme == "ssh"
		isHTTP := parsed.Scheme == "https" || parsed.Scheme == "http"

		// 1. Workspace-scoped SSH Deploy Key
		if isSSH && wsID != "" && b.vault != nil {
			dk, err := b.vault.GetDeployKey(ctx, wsID)
			if err != nil {
				return ResolvedCredential{}, err
			}
			if dk != nil && len(dk.PrivateKey) > 0 {
				return ResolvedCredential{
					Source:        AuthSourceDeployKey,
					Kind:          AuthDeployKey,
					Forge:         forge.ID(),
					Host:          parsed.Host,
					SSHPrivateKey: dk.PrivateKey,
				}, nil
			}
		}

		// 2. Per-User Credential (`ownerID` + `parsed.Host`)
		if ownerID != "" && b.vault != nil && (isHTTP || isSSH) {
			wantKind := AuthPAT
			if isSSH {
				wantKind = AuthSSHKey
			}
			rec, err := b.vault.ResolveUserCredential(ctx, ownerID, parsed.Host, wantKind)
			if err != nil {
				return ResolvedCredential{}, err
			}
			if rec != nil && rec.Secret != "" {
				userForge := DetectForge(parsed.Host, rec.Forge)
				httpUser := rec.Username
				if httpUser == "" {
					httpUser = userForge.HTTPSGitUsername()
				}
				out := ResolvedCredential{
					Source:        AuthSourceUser,
					Kind:          rec.Kind,
					Forge:         userForge.ID(),
					Host:          parsed.Host,
					HTTPSUsername: httpUser,
					Author: GitIdentity{
						Name:  rec.AuthorName,
						Email: rec.AuthorEmail,
					},
				}
				if rec.Kind == AuthPAT {
					out.Token = rec.Secret
				} else {
					out.SSHPrivateKey = []byte(rec.Secret)
				}
				return out, nil
			}
		}

		// 3. Server-Managed Shared Credential (enforcing `allowedPrefixes`)
		for _, rule := range b.sharedRules {
			if rule.Host != parsed.Host || !matchesRepoPrefixAllowlist(parsed.RepoPath, rule.AllowedPrefixes) {
				continue
			}
			ruleForge := DetectForge(parsed.Host, rule.Forge)
			committer := GitIdentity{
				Name:  firstNonBlank(rule.CommitterName, "Proof Forest Server"),
				Email: firstNonBlank(rule.CommitterEmail, "vcs@proof-forest.local"),
			}
			if isHTTP && rule.Kind == AuthPAT && rule.Token != "" {
				return ResolvedCredential{
					Source:        AuthSourceShared,
					Kind:          AuthPAT,
					Forge:         ruleForge.ID(),
					Host:          parsed.Host,
					HTTPSUsername: firstNonBlank(rule.Username, ruleForge.HTTPSGitUsername()),
					Token:         rule.Token,
					Committer:     committer,
				}, nil
			}
			if isSSH && (rule.Kind == AuthSSHKey || rule.Kind == AuthDeployKey) && rule.SSHPrivateKey != "" {
				return ResolvedCredential{
					Source:        AuthSourceShared,
					Kind:          AuthSSHKey,
					Forge:         ruleForge.ID(),
					Host:          parsed.Host,
					SSHPrivateKey: []byte(rule.SSHPrivateKey),
					Committer:     committer,
				}, nil
			}
		}
	}

	// 4. HostAmbient (strictly single-user local host mode)
	if b.allowAmbient {
		return ResolvedCredential{
			Source: AuthSourceAmbient,
			Kind:   AuthAmbient,
			Forge:  forge.ID(),
			Host:   parsed.Host,
		}, nil
	}

	return ResolvedCredential{
		Source: AuthSourceNone,
		Kind:   AuthNone,
		Forge:  forge.ID(),
		Host:   parsed.Host,
	}, nil
}

func matchesRepoPrefixAllowlist(repoPath string, prefixes []string) bool {
	if len(prefixes) == 0 {
		return false
	}
	lowerRepo := strings.ToLower(strings.Trim(repoPath, "/"))
	for _, rawPref := range prefixes {
		p := strings.ToLower(strings.TrimSpace(rawPref))
		if p == "" {
			continue
		}
		if p == "*" {
			return true
		}
		cleanPref := strings.Trim(p, "/")
		if lowerRepo == cleanPref || strings.HasPrefix(lowerRepo, cleanPref+"/") {
			return true
		}
	}
	return false
}
