package vcs

import (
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
	WorkspaceID     string `json:"workspaceId"`
	PublicKey       string `json:"publicKey"`
	EncryptedPriv   string `json:"encryptedPriv"`
	CreatedAt       string `json:"createdAt"`
}

type vaultDiskFormat struct {
	Version    int                        `json:"version"`
	UserCreds  map[string]storedUserCred  `json:"userCreds"`
	DeployKeys map[string]storedDeployKey `json:"deployKeys"`
}

type BrokerConfig struct {
	VaultDir     string
	MasterKeyRaw string
	AllowAmbient bool
	SharedRules  []SharedCredentialRule
}

// CredentialBroker manages the 4-tier Git credential hierarchy with AES-256-GCM encryption at rest.
type CredentialBroker struct {
	vaultPath    string
	aead         cipher.AEAD
	allowAmbient bool
	sharedRules  []SharedCredentialRule

	mu         sync.RWMutex
	userCreds  map[string]storedUserCred
	deployKeys map[string]storedDeployKey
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
	var vaultPath string
	var keyBytes []byte

	if strings.TrimSpace(cfg.VaultDir) != "" {
		absDir, err := filepath.Abs(cfg.VaultDir)
		if err != nil {
			return nil, err
		}
		if err := os.MkdirAll(absDir, 0o700); err != nil {
			return nil, fmt.Errorf("failed to create VCS credential vault directory: %w", err)
		}
		_ = os.Chmod(absDir, 0o700)
		vaultPath = filepath.Join(absDir, "vault.json")

		if strings.TrimSpace(cfg.MasterKeyRaw) != "" {
			keyBytes = deriveMasterKey(cfg.MasterKeyRaw)
		} else {
			var kErr error
			keyBytes, kErr = loadOrCreateMasterKeyFile(filepath.Join(absDir, "master.key"))
			if kErr != nil {
				return nil, kErr
			}
		}
	} else {
		if strings.TrimSpace(cfg.MasterKeyRaw) != "" {
			keyBytes = deriveMasterKey(cfg.MasterKeyRaw)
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

	b := &CredentialBroker{
		vaultPath:    vaultPath,
		aead:         aead,
		allowAmbient: cfg.AllowAmbient,
		sharedRules:  cfg.SharedRules,
		userCreds:    make(map[string]storedUserCred),
		deployKeys:   make(map[string]storedDeployKey),
	}
	if vaultPath != "" {
		if err := b.loadFromDisk(); err != nil {
			return nil, err
		}
	}
	return b, nil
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

func (b *CredentialBroker) encryptSecret(plaintext []byte, aad string) (string, error) {
	nonce := make([]byte, b.aead.NonceSize())
	if _, err := rand.Read(nonce); err != nil {
		return "", err
	}
	sealed := b.aead.Seal(nonce, nonce, plaintext, []byte(aad))
	return base64.StdEncoding.EncodeToString(sealed), nil
}

func (b *CredentialBroker) decryptSecret(encoded, aad string) ([]byte, error) {
	raw, err := base64.StdEncoding.DecodeString(encoded)
	if err != nil {
		return nil, err
	}
	ns := b.aead.NonceSize()
	if len(raw) < ns {
		return nil, errors.New("corrupted encrypted credential")
	}
	return b.aead.Open(nil, raw[:ns], raw[ns:], []byte(aad))
}

func (b *CredentialBroker) loadFromDisk() error {
	if b.vaultPath == "" {
		return nil
	}
	raw, err := os.ReadFile(b.vaultPath)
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
		b.userCreds = disk.UserCreds
	}
	if disk.DeployKeys != nil {
		b.deployKeys = disk.DeployKeys
	}
	return nil
}

func (b *CredentialBroker) persistLocked() error {
	if b.vaultPath == "" {
		return nil
	}
	disk := vaultDiskFormat{
		Version:    1,
		UserCreds:  b.userCreds,
		DeployKeys: b.deployKeys,
	}
	encoded, err := json.MarshalIndent(disk, "", "  ")
	if err != nil {
		return err
	}
	dir := filepath.Dir(b.vaultPath)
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
	if rErr := os.Rename(tmpName, b.vaultPath); rErr != nil {
		_ = os.Remove(tmpName)
		return rErr
	}
	return nil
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

// ListUserCredentials returns redacted credential summaries belonging strictly to `ownerID`.
func (b *CredentialBroker) ListUserCredentials(ownerID string) []CredentialSummary {
	if b == nil || strings.TrimSpace(ownerID) == "" {
		return nil
	}
	b.mu.RLock()
	var out []CredentialSummary
	for _, rec := range b.userCreds {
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
	b.mu.RUnlock()

	sort.Slice(out, func(i, j int) bool {
		if out[i].Host != out[j].Host {
			return out[i].Host < out[j].Host
		}
		return out[i].Kind < out[j].Kind
	})
	return out
}

// UpsertUserCredential stores or updates an encrypted PAT or SSH private key for `(ownerID, host, kind)`.
func (b *CredentialBroker) UpsertUserCredential(ownerID string, in UpsertCredentialInput) (CredentialSummary, error) {
	if b == nil {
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
	forgeKind := forgeDriver.ID()

	b.mu.Lock()
	defer b.mu.Unlock()

	// Replace existing `(owner, host, kind)` entry if one already exists
	recID := ""
	for id, existing := range b.userCreds {
		if existing.OwnerID == owner && existing.Host == host && existing.Kind == kind {
			recID = id
			break
		}
	}
	if recID == "" {
		// Enforce reasonable per-user cap (32 host credentials)
		count := 0
		for _, existing := range b.userCreds {
			if existing.OwnerID == owner {
				count++
			}
		}
		if count >= 32 {
			return CredentialSummary{}, errors.New("maximum number of saved Git credentials (32) reached")
		}
		recID = newCredRecordID()
	}

	aad := fmt.Sprintf("user:%s:%s:%s:%s", recID, owner, host, kind)
	enc, err := b.encryptSecret([]byte(secret), aad)
	if err != nil {
		return CredentialSummary{}, err
	}

	rec := storedUserCred{
		ID:              recID,
		OwnerID:         owner,
		Host:            host,
		Forge:           forgeKind,
		Kind:            kind,
		Username:        strings.TrimSpace(in.Username),
		AuthorName:      sanitizeGitIdentField(in.AuthorName),
		AuthorEmail:     sanitizeGitIdentField(in.AuthorEmail),
		SecretHint:      maskSecretHint(kind, secret),
		EncryptedSecret: enc,
		UpdatedAt:       time.Now().UTC().Format(time.RFC3339),
	}
	prev, hadPrev := b.userCreds[recID]
	b.userCreds[recID] = rec
	if pErr := b.persistLocked(); pErr != nil {
		if hadPrev {
			b.userCreds[recID] = prev
		} else {
			delete(b.userCreds, recID)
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

// DeleteUserCredential removes a stored credential owned by `ownerID`.
func (b *CredentialBroker) DeleteUserCredential(ownerID, credID string) error {
	if b == nil {
		return ErrCredentialNotFound
	}
	b.mu.Lock()
	defer b.mu.Unlock()

	rec, exists := b.userCreds[credID]
	if !exists || rec.OwnerID != ownerID {
		return ErrCredentialNotFound
	}
	delete(b.userCreds, credID)
	if err := b.persistLocked(); err != nil {
		b.userCreds[credID] = rec
		return err
	}
	return nil
}

// EnsureWorkspaceDeployKey returns the existing Ed25519 deploy public key for `wsID`,
// or generates and encrypts a fresh keypair when `regenerate == true` or none exists yet.
func (b *CredentialBroker) EnsureWorkspaceDeployKey(wsID string, regenerate bool) (string, error) {
	if b == nil || strings.TrimSpace(wsID) == "" {
		return "", errors.New("workspace ID is required")
	}
	b.mu.Lock()
	defer b.mu.Unlock()

	if existing, ok := b.deployKeys[wsID]; ok && !regenerate {
		return existing.PublicKey, nil
	}

	pub, priv, err := GenerateEd25519DeployKey("proof-forest:" + wsID)
	if err != nil {
		return "", err
	}
	aad := "deploy:" + wsID
	enc, err := b.encryptSecret(priv, aad)
	if err != nil {
		return "", err
	}

	prev, hadPrev := b.deployKeys[wsID]
	b.deployKeys[wsID] = storedDeployKey{
		WorkspaceID:   wsID,
		PublicKey:     pub,
		EncryptedPriv: enc,
		CreatedAt:     time.Now().UTC().Format(time.RFC3339),
	}
	if pErr := b.persistLocked(); pErr != nil {
		if hadPrev {
			b.deployKeys[wsID] = prev
		} else {
			delete(b.deployKeys, wsID)
		}
		return "", pErr
	}
	return pub, nil
}

// GetWorkspaceDeployPublicKey returns the public SSH deploy key for `wsID` if one has been generated.
func (b *CredentialBroker) GetWorkspaceDeployPublicKey(wsID string) string {
	if b == nil || wsID == "" {
		return ""
	}
	b.mu.RLock()
	dk, ok := b.deployKeys[wsID]
	b.mu.RUnlock()
	if !ok {
		return ""
	}
	return dk.PublicKey
}

// DeleteWorkspaceSecrets purges any stored deploy key when a workspace is deleted.
func (b *CredentialBroker) DeleteWorkspaceSecrets(wsID string) {
	if b == nil || wsID == "" {
		return
	}
	b.mu.Lock()
	defer b.mu.Unlock()
	if _, exists := b.deployKeys[wsID]; exists {
		delete(b.deployKeys, wsID)
		_ = b.persistLocked()
	}
}

// Resolve selects the highest-priority applicable credential for `(ownerID, wsID, rawRemoteURL)`:
//   1. Workspace Deploy Key (for SSH remotes when generated on `wsID`)
//   2. Per-User Saved Credential (`ownerID` + `host` matching scheme)
//   3. Server Shared Credential (`host` + `allowedPrefixes` matching `repoPath` and scheme)
//   4. HostAmbient (`AUTH_MODE=none` local binary mode)
//   5. Anonymous (`AuthNone` for public HTTPS clones)
func (b *CredentialBroker) Resolve(ownerID, wsID, rawRemoteURL string) ResolvedCredential {
	if b == nil {
		return ResolvedCredential{Source: AuthSourceNone, Kind: AuthNone, Forge: ForgeGeneric}
	}

	parsed, pErr := ParseRemoteURL(rawRemoteURL)
	forge := DetectForge(rawRemoteURL, "")

	b.mu.RLock()
	defer b.mu.RUnlock()

	if pErr == nil {
		isSSH := parsed.Scheme == "ssh"
		isHTTP := parsed.Scheme == "https" || parsed.Scheme == "http"

		// 1. Workspace-scoped SSH Deploy Key
		if isSSH && wsID != "" {
			if dk, ok := b.deployKeys[wsID]; ok {
				if priv, dErr := b.decryptSecret(dk.EncryptedPriv, "deploy:"+wsID); dErr == nil {
					return ResolvedCredential{
						Source:        AuthSourceDeployKey,
						Kind:          AuthDeployKey,
						Forge:         forge.ID(),
						Host:          parsed.Host,
						SSHPrivateKey: priv,
					}
				}
			}
		}

		// 2. Per-User Credential (`ownerID` + `parsed.Host`)
		if ownerID != "" {
			wantKind := AuthPAT
			if isSSH {
				wantKind = AuthSSHKey
			}
			if isHTTP || isSSH {
				for _, rec := range b.userCreds {
					if rec.OwnerID == ownerID && rec.Host == parsed.Host && rec.Kind == wantKind {
						aad := fmt.Sprintf("user:%s:%s:%s:%s", rec.ID, rec.OwnerID, rec.Host, rec.Kind)
						secretBytes, dErr := b.decryptSecret(rec.EncryptedSecret, aad)
						if dErr != nil {
							continue
						}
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
							out.Token = string(secretBytes)
						} else {
							out.SSHPrivateKey = secretBytes
						}
						return out
					}
				}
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
				}
			}
			if isSSH && (rule.Kind == AuthSSHKey || rule.Kind == AuthDeployKey) && rule.SSHPrivateKey != "" {
				return ResolvedCredential{
					Source:        AuthSourceShared,
					Kind:          AuthSSHKey,
					Forge:         ruleForge.ID(),
					Host:          parsed.Host,
					SSHPrivateKey: []byte(rule.SSHPrivateKey),
					Committer:     committer,
				}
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
		}
	}

	return ResolvedCredential{
		Source: AuthSourceNone,
		Kind:   AuthNone,
		Forge:  forge.ID(),
		Host:   parsed.Host,
	}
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
