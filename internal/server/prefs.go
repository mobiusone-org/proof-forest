// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package server

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

const (
	maxUserPinnedWorkspaces = 100
	maxUserRecentWorkspaces = 30
	defaultQuickRecentLimit = 6
	defaultQueryPageLimit   = 50
	maxQueryPageLimit       = 200
)

// RecentWorkspaceRef records when a specific user last opened a workspace.
type RecentWorkspaceRef struct {
	ID       string `json:"id"`
	OpenedAt string `json:"openedAt"`
}

// UserWorkspacePrefs stores per-user Quick Switcher pins (in fixed user-controlled order)
// and per-user recent open history (isolated from other users' edits).
type UserWorkspacePrefs struct {
	PinnedIDs []string             `json:"pinnedIds"`
	Recent    []RecentWorkspaceRef `json:"recent"`
}

// UserWorkspacePrefsUpdate describes an atomic pin/unpin/reorder or recent-open update.
type UserWorkspacePrefsUpdate struct {
	PinnedIDs     *[]string `json:"pinnedIds,omitempty"`
	PinID         string    `json:"pinId,omitempty"`
	UnpinID       string    `json:"unpinId,omitempty"`
	TouchRecentID string    `json:"touchRecentId,omitempty"`
}

// WorkspaceQueryOptions configures scoped workspace listing, filtering, and pagination.
type WorkspaceQueryOptions struct {
	Scope  string
	Query  string
	EnvID  string
	Sort   string
	Limit  int
	Offset int
}

// WorkspaceQueryResult carries both backward-compatible `Workspaces` and structured Quick Switcher / Portal slices.
type WorkspaceQueryResult struct {
	Workspaces   []WorkspaceMeta `json:"workspaces"`
	Pinned       []WorkspaceMeta `json:"pinned,omitempty"`
	Recent       []WorkspaceMeta `json:"recent,omitempty"`
	Samples      []WorkspaceMeta `json:"samples,omitempty"`
	PinnedIDs    []string        `json:"pinnedIds"`
	Total        int             `json:"total"`
	OwnedTotal   int             `json:"ownedTotal"`
	PortalTotal  int             `json:"portalTotal"`
	SamplesTotal int             `json:"samplesTotal"`
}

func emptyUserWorkspacePrefs() UserWorkspacePrefs {
	return UserWorkspacePrefs{
		PinnedIDs: []string{},
		Recent:    []RecentWorkspaceRef{},
	}
}

func sanitizeUserWorkspacePrefs(in UserWorkspacePrefs) UserWorkspacePrefs {
	out := emptyUserWorkspacePrefs()
	seenPins := make(map[string]bool, len(in.PinnedIDs))
	for _, rawID := range in.PinnedIDs {
		id := strings.TrimSpace(rawID)
		if ValidateWorkspaceID(id) != nil || seenPins[id] {
			continue
		}
		seenPins[id] = true
		out.PinnedIDs = append(out.PinnedIDs, id)
		if len(out.PinnedIDs) >= maxUserPinnedWorkspaces {
			break
		}
	}

	seenRecent := make(map[string]bool, len(in.Recent))
	for _, rec := range in.Recent {
		id := strings.TrimSpace(rec.ID)
		if ValidateWorkspaceID(id) != nil || seenRecent[id] {
			continue
		}
		seenRecent[id] = true
		ts := strings.TrimSpace(rec.OpenedAt)
		if ts == "" {
			ts = time.Now().UTC().Format(time.RFC3339)
		}
		out.Recent = append(out.Recent, RecentWorkspaceRef{
			ID:       id,
			OpenedAt: ts,
		})
		if len(out.Recent) >= maxUserRecentWorkspaces {
			break
		}
	}
	return out
}

func (s *WorkspaceStore) userPrefsFilePath(userID string) (string, error) {
	uid := strings.TrimSpace(userID)
	if s == nil || s.rootDir == "" || uid == "" || uid == OwnerSystem {
		return "", errors.New("user prefs unavailable")
	}
	sum := sha256.Sum256([]byte(uid))
	return filepath.Join(s.rootDir, ".user-prefs", hex.EncodeToString(sum[:])+".json"), nil
}

func (s *WorkspaceStore) readUserWorkspacePrefsLocked(userID string) UserWorkspacePrefs {
	p, err := s.userPrefsFilePath(userID)
	if err != nil {
		return emptyUserWorkspacePrefs()
	}
	info, err := os.Lstat(p)
	if err != nil || info.IsDir() || info.Mode()&os.ModeSymlink != 0 || info.Size() > 512<<10 {
		return emptyUserWorkspacePrefs()
	}
	b, err := os.ReadFile(p)
	if err != nil {
		return emptyUserWorkspacePrefs()
	}
	var raw UserWorkspacePrefs
	if err := json.Unmarshal(b, &raw); err != nil {
		return emptyUserWorkspacePrefs()
	}
	return sanitizeUserWorkspacePrefs(raw)
}

func (s *WorkspaceStore) writeUserWorkspacePrefsLocked(userID string, prefs UserWorkspacePrefs) (UserWorkspacePrefs, error) {
	clean := sanitizeUserWorkspacePrefs(prefs)
	if s == nil || s.rootDir == "" || s.readOnlyDisk {
		return clean, nil
	}
	p, err := s.userPrefsFilePath(userID)
	if err != nil {
		return clean, nil
	}
	dir := filepath.Dir(p)
	if info, lErr := os.Lstat(dir); lErr == nil && info.Mode()&os.ModeSymlink != 0 {
		return clean, errors.New("user prefs directory cannot be a symlink")
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return clean, err
	}
	b, err := json.MarshalIndent(clean, "", "  ")
	if err != nil {
		return clean, err
	}
	if err := atomicWriteFile(p, append(b, '\n')); err != nil {
		return clean, err
	}
	return clean, nil
}

// GetUserWorkspacePrefs returns the caller's saved Quick Switcher pins and recent history.
func (s *WorkspaceStore) GetUserWorkspacePrefs(ctx context.Context, userID string) (UserWorkspacePrefs, error) {
	if err := checkStoreContext(ctx); err != nil {
		return emptyUserWorkspacePrefs(), err
	}
	if s == nil || strings.TrimSpace(userID) == "" {
		return emptyUserWorkspacePrefs(), nil
	}
	s.prefsMu.Lock()
	defer s.prefsMu.Unlock()
	return s.readUserWorkspacePrefsLocked(userID), nil
}

// UpdateUserWorkspacePrefs atomically updates a user's pinned workspace order and/or recent open history.
func (s *WorkspaceStore) UpdateUserWorkspacePrefs(ctx context.Context, userID string, upd UserWorkspacePrefsUpdate) (UserWorkspacePrefs, error) {
	if err := checkStoreContext(ctx); err != nil {
		return emptyUserWorkspacePrefs(), err
	}
	if s == nil || strings.TrimSpace(userID) == "" {
		return emptyUserWorkspacePrefs(), nil
	}
	if pinID := strings.TrimSpace(upd.PinID); pinID != "" {
		if err := ValidateWorkspaceID(pinID); err != nil {
			return emptyUserWorkspacePrefs(), err
		}
	}
	if unpinID := strings.TrimSpace(upd.UnpinID); unpinID != "" {
		if err := ValidateWorkspaceID(unpinID); err != nil {
			return emptyUserWorkspacePrefs(), err
		}
	}
	if touchID := strings.TrimSpace(upd.TouchRecentID); touchID != "" {
		if err := ValidateWorkspaceID(touchID); err != nil {
			return emptyUserWorkspacePrefs(), err
		}
	}

	var knownIDs map[string]bool
	if s.metaIndex != nil || s.systemSnaps != nil {
		knownIDs = make(map[string]bool)
		s.indexMu.RLock()
		for id := range s.metaIndex {
			knownIDs[id] = true
		}
		s.indexMu.RUnlock()
		for id := range s.systemSnaps {
			knownIDs[id] = true
		}
		if pinID := strings.TrimSpace(upd.PinID); pinID != "" {
			knownIDs[pinID] = true
		}
		if touchID := strings.TrimSpace(upd.TouchRecentID); touchID != "" {
			knownIDs[touchID] = true
		}
		if upd.PinnedIDs != nil {
			for _, raw := range *upd.PinnedIDs {
				if clean := strings.TrimSpace(raw); clean != "" {
					knownIDs[clean] = true
				}
			}
		}
	}

	s.prefsMu.Lock()
	defer s.prefsMu.Unlock()

	cur := s.readUserWorkspacePrefsLocked(userID)
	if len(knownIDs) > 0 {
		prunedPins := make([]string, 0, len(cur.PinnedIDs))
		for _, id := range cur.PinnedIDs {
			if knownIDs[id] {
				prunedPins = append(prunedPins, id)
			}
		}
		cur.PinnedIDs = prunedPins

		prunedRecent := make([]RecentWorkspaceRef, 0, len(cur.Recent))
		for _, rec := range cur.Recent {
			if knownIDs[rec.ID] {
				prunedRecent = append(prunedRecent, rec)
			}
		}
		cur.Recent = prunedRecent
	}

	if upd.PinnedIDs != nil {
		nextPins := make([]string, 0, len(*upd.PinnedIDs))
		for _, raw := range *upd.PinnedIDs {
			id := strings.TrimSpace(raw)
			if err := ValidateWorkspaceID(id); err != nil {
				return cur, err
			}
			nextPins = append(nextPins, id)
		}
		cur.PinnedIDs = nextPins
	}
	if pinID := strings.TrimSpace(upd.PinID); pinID != "" {
		already := false
		for _, id := range cur.PinnedIDs {
			if id == pinID {
				already = true
				break
			}
		}
		if !already {
			cur.PinnedIDs = append(cur.PinnedIDs, pinID)
		}
	}
	if unpinID := strings.TrimSpace(upd.UnpinID); unpinID != "" {
		filtered := make([]string, 0, len(cur.PinnedIDs))
		for _, id := range cur.PinnedIDs {
			if id != unpinID {
				filtered = append(filtered, id)
			}
		}
		cur.PinnedIDs = filtered
	}
	if touchID := strings.TrimSpace(upd.TouchRecentID); touchID != "" {
		nowStr := time.Now().UTC().Format(time.RFC3339)
		nextRecent := make([]RecentWorkspaceRef, 0, len(cur.Recent)+1)
		nextRecent = append(nextRecent, RecentWorkspaceRef{
			ID:       touchID,
			OpenedAt: nowStr,
		})
		for _, rec := range cur.Recent {
			if rec.ID != touchID {
				nextRecent = append(nextRecent, rec)
			}
		}
		cur.Recent = nextRecent
	}

	return s.writeUserWorkspacePrefsLocked(userID, cur)
}

func matchesWorkspaceFilter(meta WorkspaceMeta, lowerQuery, envID string) bool {
	if envID != "" && !strings.EqualFold(strings.TrimSpace(meta.EnvironmentID), envID) {
		return false
	}
	if lowerQuery == "" {
		return true
	}
	if strings.Contains(strings.ToLower(meta.Title), lowerQuery) ||
		strings.Contains(strings.ToLower(meta.Description), lowerQuery) ||
		strings.Contains(strings.ToLower(meta.ID), lowerQuery) ||
		strings.Contains(strings.ToLower(meta.GitBranch), lowerQuery) {
		return true
	}
	if meta.OwnerLabel != "" {
		lbl := strings.ToLower(meta.OwnerLabel)
		if strings.Contains(lbl, lowerQuery) || strings.Contains("@"+lbl, lowerQuery) {
			return true
		}
	}
	return false
}

func sortWorkspaceMetas(items []WorkspaceMeta, mode string, recentOpenedAt map[string]string) {
	switch strings.ToLower(strings.TrimSpace(mode)) {
	case "title":
		sort.Slice(items, func(i, j int) bool {
			ti := strings.ToLower(items[i].Title)
			tj := strings.ToLower(items[j].Title)
			if ti != tj {
				return ti < tj
			}
			return items[i].ID < items[j].ID
		})
	case "recent":
		sort.Slice(items, func(i, j int) bool {
			ri := recentOpenedAt[items[i].ID]
			rj := recentOpenedAt[items[j].ID]
			if ri != rj {
				return ri > rj
			}
			if items[i].UpdatedAt != items[j].UpdatedAt {
				return items[i].UpdatedAt > items[j].UpdatedAt
			}
			return items[i].ID < items[j].ID
		})
	default:
		sort.Slice(items, func(i, j int) bool {
			if items[i].UpdatedAt != items[j].UpdatedAt {
				return items[i].UpdatedAt > items[j].UpdatedAt
			}
			return items[i].ID < items[j].ID
		})
	}
}

func paginateWorkspaceMetas(items []WorkspaceMeta, offset, limit int) []WorkspaceMeta {
	if offset < 0 {
		offset = 0
	}
	if limit <= 0 {
		limit = defaultQueryPageLimit
	} else if limit > maxQueryPageLimit {
		limit = maxQueryPageLimit
	}
	if offset >= len(items) {
		return []WorkspaceMeta{}
	}
	end := offset + limit
	if end > len(items) {
		end = len(items)
	}
	out := make([]WorkspaceMeta, end-offset)
	copy(out, items[offset:end])
	return out
}

// QueryWorkspaces resolves scoped workspace lists (`quick`, `mine`, `portal`, `samples`) for principal `p`.
// Unauthenticated callers never receive user-owned workspaces in any list scope.
func (s *WorkspaceStore) QueryWorkspaces(ctx context.Context, p Principal, opts WorkspaceQueryOptions) (*WorkspaceQueryResult, error) {
	if err := checkStoreContext(ctx); err != nil {
		return nil, err
	}
	scope := strings.ToLower(strings.TrimSpace(opts.Scope))
	lowerQuery := strings.ToLower(strings.TrimSpace(opts.Query))
	envFilter := strings.TrimSpace(opts.EnvID)

	samplesList := make([]WorkspaceMeta, 0, len(s.systemOrder))
	samplesByID := make(map[string]WorkspaceMeta, len(s.systemOrder))
	for _, slug := range s.systemOrder {
		if sysSnap, ok := s.systemSnaps[slug]; ok {
			ann := AnnotateMetaForPrincipal(sysSnap.WorkspaceMeta, p)
			samplesList = append(samplesList, ann)
			samplesByID[ann.ID] = ann
		}
	}

	// Unauthenticated callers (e.g., stateless playground) receive only Built-in Samples.
	if !p.Authenticated {
		filteredSamples := make([]WorkspaceMeta, 0, len(samplesList))
		for _, sm := range samplesList {
			if matchesWorkspaceFilter(sm, lowerQuery, envFilter) {
				filteredSamples = append(filteredSamples, sm)
			}
		}
		if scope == "mine" || scope == "portal" {
			return &WorkspaceQueryResult{
				Workspaces:   []WorkspaceMeta{},
				PinnedIDs:    []string{},
				SamplesTotal: len(samplesList),
			}, nil
		}
		return &WorkspaceQueryResult{
			Workspaces:   filteredSamples,
			Samples:      filteredSamples,
			PinnedIDs:    []string{},
			Total:        len(filteredSamples),
			SamplesTotal: len(samplesList),
		}, nil
	}

	var ownedList []WorkspaceMeta
	ownedByID := make(map[string]WorkspaceMeta)
	var portalCandidates []WorkspaceMeta
	readableSharedByID := make(map[string]WorkspaceMeta)

	s.indexMu.RLock()
	for _, meta := range s.metaIndex {
		if CanWriteWorkspace(meta, p) {
			ann := AnnotateMetaForPrincipal(meta, p)
			ownedList = append(ownedList, ann)
			ownedByID[ann.ID] = ann
			continue
		}
		if s.sharedMode && s.allowPublicListing && meta.OwnerID != OwnerSystem {
			normVis, err := NormalizeVisibility(meta.Visibility)
			if err == nil && (normVis == VisibilityMembers || normVis == VisibilityPublic) {
				ann := AnnotateMetaForPrincipal(meta, p)
				portalCandidates = append(portalCandidates, ann)
				readableSharedByID[ann.ID] = ann
			}
		}
	}
	s.indexMu.RUnlock()

	sortWorkspaceMetas(ownedList, "updated", nil)
	sortWorkspaceMetas(portalCandidates, "updated", nil)
	portalTotalCount := len(portalCandidates)
	if s.maxPublicListed > 0 && portalTotalCount > s.maxPublicListed {
		portalTotalCount = s.maxPublicListed
	}

	prefs := emptyUserWorkspacePrefs()
	if p.CanPersist && p.UserID != "" {
		loadedPrefs, pErr := s.GetUserWorkspacePrefs(ctx, p.UserID)
		if pErr != nil {
			return nil, pErr
		}
		prefs = loadedPrefs
	}

	pinnedMetas := make([]WorkspaceMeta, 0, len(prefs.PinnedIDs))
	activePinnedIDs := make([]string, 0, len(prefs.PinnedIDs))
	pinnedSet := make(map[string]bool, len(prefs.PinnedIDs))
	for _, id := range prefs.PinnedIDs {
		if pinnedSet[id] {
			continue
		}
		if m, ok := ownedByID[id]; ok {
			pinnedMetas = append(pinnedMetas, m)
			activePinnedIDs = append(activePinnedIDs, id)
			pinnedSet[id] = true
		} else if m, ok := readableSharedByID[id]; ok {
			pinnedMetas = append(pinnedMetas, m)
			activePinnedIDs = append(activePinnedIDs, id)
			pinnedSet[id] = true
		} else if m, ok := samplesByID[id]; ok {
			pinnedMetas = append(pinnedMetas, m)
			activePinnedIDs = append(activePinnedIDs, id)
			pinnedSet[id] = true
		}
	}

	recentOpenedAt := make(map[string]string, len(prefs.Recent))
	for _, rec := range prefs.Recent {
		recentOpenedAt[rec.ID] = rec.OpenedAt
	}

	switch scope {
	case "mine":
		filtered := make([]WorkspaceMeta, 0, len(ownedList))
		for _, m := range ownedList {
			if matchesWorkspaceFilter(m, lowerQuery, envFilter) {
				filtered = append(filtered, m)
			}
		}
		sortMode := opts.Sort
		if sortMode == "" {
			sortMode = "recent"
		}
		sortWorkspaceMetas(filtered, sortMode, recentOpenedAt)
		page := paginateWorkspaceMetas(filtered, opts.Offset, opts.Limit)
		return &WorkspaceQueryResult{
			Workspaces:   page,
			PinnedIDs:    activePinnedIDs,
			Total:        len(filtered),
			OwnedTotal:   len(ownedList),
			PortalTotal:  portalTotalCount,
			SamplesTotal: len(samplesList),
		}, nil

	case "portal":
		filtered := make([]WorkspaceMeta, 0, len(portalCandidates))
		for _, m := range portalCandidates {
			if matchesWorkspaceFilter(m, lowerQuery, envFilter) {
				filtered = append(filtered, m)
			}
		}
		sortWorkspaceMetas(filtered, opts.Sort, nil)
		if s.maxPublicListed > 0 && len(filtered) > s.maxPublicListed {
			filtered = filtered[:s.maxPublicListed]
		}
		page := paginateWorkspaceMetas(filtered, opts.Offset, opts.Limit)
		return &WorkspaceQueryResult{
			Workspaces:   page,
			PinnedIDs:    activePinnedIDs,
			Total:        len(filtered),
			OwnedTotal:   len(ownedList),
			PortalTotal:  portalTotalCount,
			SamplesTotal: len(samplesList),
		}, nil

	case "samples":
		filtered := make([]WorkspaceMeta, 0, len(samplesList))
		for _, m := range samplesList {
			if matchesWorkspaceFilter(m, lowerQuery, envFilter) {
				filtered = append(filtered, m)
			}
		}
		return &WorkspaceQueryResult{
			Workspaces:   filtered,
			Samples:      filtered,
			PinnedIDs:    activePinnedIDs,
			Total:        len(filtered),
			OwnedTotal:   len(ownedList),
			PortalTotal:  portalTotalCount,
			SamplesTotal: len(samplesList),
		}, nil

	default: // "" or "quick"
		recentMetas := make([]WorkspaceMeta, 0, defaultQuickRecentLimit)
		recentAdded := make(map[string]bool, defaultQuickRecentLimit)
		for _, rec := range prefs.Recent {
			if len(recentMetas) >= defaultQuickRecentLimit {
				break
			}
			if pinnedSet[rec.ID] || recentAdded[rec.ID] {
				continue
			}
			if m, ok := ownedByID[rec.ID]; ok {
				recentMetas = append(recentMetas, m)
				recentAdded[rec.ID] = true
			} else if m, ok := readableSharedByID[rec.ID]; ok {
				recentMetas = append(recentMetas, m)
				recentAdded[rec.ID] = true
			}
		}
		for _, m := range ownedList {
			if len(recentMetas) >= defaultQuickRecentLimit {
				break
			}
			if pinnedSet[m.ID] || recentAdded[m.ID] {
				continue
			}
			recentMetas = append(recentMetas, m)
			recentAdded[m.ID] = true
		}

		combined := make([]WorkspaceMeta, 0, len(pinnedMetas)+len(recentMetas)+len(samplesList))
		seenCombined := make(map[string]bool, len(pinnedMetas)+len(recentMetas)+len(samplesList))
		for _, m := range pinnedMetas {
			if !seenCombined[m.ID] {
				seenCombined[m.ID] = true
				combined = append(combined, m)
			}
		}
		for _, m := range recentMetas {
			if !seenCombined[m.ID] {
				seenCombined[m.ID] = true
				combined = append(combined, m)
			}
		}
		for _, m := range samplesList {
			if !seenCombined[m.ID] {
				seenCombined[m.ID] = true
				combined = append(combined, m)
			}
		}

		if lowerQuery != "" || envFilter != "" {
			filteredCombined := make([]WorkspaceMeta, 0, len(combined))
			for _, m := range combined {
				if matchesWorkspaceFilter(m, lowerQuery, envFilter) {
					filteredCombined = append(filteredCombined, m)
				}
			}
			combined = filteredCombined
		}

		return &WorkspaceQueryResult{
			Workspaces:   combined,
			Pinned:       pinnedMetas,
			Recent:       recentMetas,
			Samples:      samplesList,
			PinnedIDs:    activePinnedIDs,
			Total:        len(combined),
			OwnedTotal:   len(ownedList),
			PortalTotal:  portalTotalCount,
			SamplesTotal: len(samplesList),
		}, nil
	}
}
