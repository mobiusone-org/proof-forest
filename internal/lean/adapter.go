// SPDX-License-Identifier: AGPL-3.0-or-later
// Copyright (C) 2026 MobiusOne.org and contributors

package lean

import (
	"context"
	"strings"
	"sync"

	"github.com/mobiusone-org/proof-forest/internal/prover"
)

// Adapter implements `prover.Adapter` for Lean 4, encapsulating Lean import graph resolution,
// extractor subprocess management, tactical rule synthesis, and span-based proof mutations
// completely behind the engine-agnostic Worker API v1 boundary.
type Adapter struct {
	// NonBlockingBusy instructs the adapter to return `prover.ErrWorkerBusy` (HTTP 503)
	// immediately when all local subprocess slots are occupied (used inside `cmd/lean-worker`
	// so queueing stays centralized in the API server).
	NonBlockingBusy bool
}

// NewLocalAdapter constructs an in-process Lean 4 `prover.Adapter` for single-binary execution.
func NewLocalAdapter() *Adapter {
	return &Adapter{NonBlockingBusy: false}
}

// NewDaemonAdapter constructs a non-blocking Lean 4 `prover.Adapter` for `cmd/lean-worker`.
func NewDaemonAdapter() *Adapter {
	return &Adapter{NonBlockingBusy: true}
}

// Info reports the Lean 4 worker's protocol version, environment identity, capabilities, and slot health.
func (a *Adapter) Info(_ context.Context) prover.WorkerInfoResponse {
	return NewWorkerHealthResponse(DetectLocalLeanToolchain())
}

// Elaborate resolves intra-workspace `.lean` imports, runs the Lean 4 kernel InfoTree extractor,
// normalizes UTF-16 source spans and diagnostics, and synthesizes interactive rule actions.
func (a *Adapter) Elaborate(ctx context.Context, meta prover.DispatchContext, in prover.ElaborateInput) (*prover.ProofForest, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	filename := strings.TrimSpace(in.Filename)
	if filename == "" {
		filename = DefaultLeanFilename
	}
	if meta.WorkspaceID == "" {
		meta.WorkspaceID = strings.TrimSpace(in.AffinityKey)
	}

	disp, release := a.makeRequestDispatcher(meta)
	defer release()

	forest, err := elaborateLeanSourceStrict(ctx, meta, disp, filename, in.Source, in.Files, in.LeanOptions...)
	if err != nil {
		return nil, err
	}
	info := a.Info(ctx)
	if forest.EnvironmentID == "" {
		forest.EnvironmentID = info.Environment.ID
	}
	if forest.EngineVersion == "" {
		forest.EngineVersion = forest.LeanVersion
	}
	return forest, nil
}

// Mutate applies a whiteboard proof mutation (`apply_tactic`, `connect_lemma`, `prune_node`,
// `add_theorem`, `extract_lemma`), re-verifying through the Lean 4 kernel inside the worker.
func (a *Adapter) Mutate(ctx context.Context, meta prover.DispatchContext, in prover.MutateInput) (*prover.MutateResponse, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if meta.WorkspaceID == "" {
		if in.AffinityKey != "" {
			meta.WorkspaceID = strings.TrimSpace(in.AffinityKey)
		} else {
			meta.WorkspaceID = strings.TrimSpace(in.Request.WorkspaceID)
		}
	}

	disp, release := a.makeRequestDispatcher(meta)
	defer release()

	opts := in.LeanOptions
	if len(opts) == 0 {
		opts = in.Request.LeanOptions
	}
	res, err := MutateLeanProof(ctx, meta, disp, in.Request, in.Files, opts...)
	if err != nil {
		return nil, err
	}
	if res != nil && res.Forest != nil {
		info := a.Info(ctx)
		if res.Forest.EnvironmentID == "" {
			res.Forest.EnvironmentID = info.Environment.ID
		}
		if res.Forest.EngineVersion == "" {
			res.Forest.EngineVersion = res.Forest.LeanVersion
		}
	}
	return res, nil
}

// makeRequestDispatcher constructs a request-scoped `WorkerDispatcher` that lazily acquires
// at most one local subprocess slot on first kernel miss and holds it across any multi-step
// `Mutate` verification so warm `EnvCache` affinity (and actor isolation in `full` mode) is
// preserved without mid-mutation `503 Busy` preemption.
func (a *Adapter) makeRequestDispatcher(meta prover.DispatchContext) (WorkerDispatcher, func()) {
	d := &localAdapterDispatcher{
		nonBlocking: a != nil && a.NonBlockingBusy,
		actorKey:    strings.TrimSpace(meta.ActorKey),
		affinityKey: strings.TrimSpace(meta.WorkspaceID),
	}
	return d, d.release
}

type localAdapterDispatcher struct {
	nonBlocking bool
	actorKey    string
	affinityKey string

	mu   sync.Mutex
	slot *leanWorkerSlot
}

func (d *localAdapterDispatcher) isKernelBackend() bool { return true }

func (d *localAdapterDispatcher) release() {
	d.mu.Lock()
	sl := d.slot
	d.slot = nil
	d.mu.Unlock()
	if sl != nil {
		globalWorkerPool.releaseSlot(sl)
	}
}

func (d *localAdapterDispatcher) Dispatch(ctx context.Context, meta DispatchContext, filename, cleanSource string, res WorkspaceResolution) (*ProofForest, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	rt := DetectLocalLeanToolchain()
	if !rt.LeanDetected || rt.LeanPath == "" {
		return nil, ErrLeanToolchainNotFound
	}

	act := d.actorKey
	if act == "" {
		act = strings.TrimSpace(meta.ActorKey)
	}
	aff := d.affinityKey
	if aff == "" {
		aff = strings.TrimSpace(meta.WorkspaceID)
	}

	d.mu.Lock()
	held := d.slot
	d.mu.Unlock()

	if held != nil {
		return held.elaborateWithDeps(ctx, rt.LeanPath, act, aff, filename, cleanSource, res)
	}

	if d.nonBlocking {
		sl, ok := globalWorkerPool.tryAcquireSlot(act, aff)
		if !ok {
			return nil, ErrWorkerBusy
		}
		d.mu.Lock()
		d.slot = sl
		d.mu.Unlock()
		return sl.elaborateWithDeps(ctx, rt.LeanPath, act, aff, filename, cleanSource, res)
	}

	// Single-binary mode: wait cooperatively for a local slot while honoring ctx cancellation.
	for {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		waitCh := globalWorkerPool.waitSignal()
		if sl, ok := globalWorkerPool.tryAcquireSlot(act, aff); ok {
			if err := ctx.Err(); err != nil {
				globalWorkerPool.releaseSlot(sl)
				return nil, err
			}
			d.mu.Lock()
			d.slot = sl
			d.mu.Unlock()
			return sl.elaborateWithDeps(ctx, rt.LeanPath, act, aff, filename, cleanSource, res)
		}
		select {
		case <-ctx.Done():
			return nil, ctx.Err()
		case <-waitCh:
		}
	}
}
