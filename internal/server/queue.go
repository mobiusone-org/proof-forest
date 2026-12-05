package server

import (
	"context"
	"errors"
	"fmt"
	"math"
	"net"
	"net/http"
	"os"
	"strconv"
	"strings"
	"sync"
	"time"

	"proof-forest/internal/lean"
)

const (
	defaultMaxQueueDepth     = 32
	defaultMaxPerActorQueued = 6
	defaultCooldownStrikes   = 2
	defaultCooldownWindow    = 60 * time.Second
	defaultCooldownDuration  = 15 * time.Second
)

type queueRejectionError struct {
	msg string
}

func (e *queueRejectionError) Error() string             { return e.msg }
func (e *queueRejectionError) IsDispatchRejection() bool { return true }

var (
	// ErrQueueFull indicates the API server's shared waiting queue reached capacity (`HTTP 503`).
	ErrQueueFull error = &queueRejectionError{msg: "elaboration queue is full; please retry shortly"}

	// ErrActorQueueLimit indicates a single actor exceeded their allowed concurrent/queued budget (`HTTP 429`).
	ErrActorQueueLimit error = &queueRejectionError{msg: "too many concurrent elaboration requests; wait for your active proof check to finish"}

	// ErrActorCooldown indicates a single actor repeatedly triggered worker timeouts or memory limits (`HTTP 429`).
	ErrActorCooldown error = &queueRejectionError{msg: "repeated elaboration timeouts or memory overruns; rate-limited briefly"}
)

// CooldownError wraps `ErrActorCooldown` with the remaining cooldown duration for `Retry-After`.
type CooldownError struct {
	RetryAfter time.Duration
}

func (e *CooldownError) Error() string {
	secs := e.RetryAfterSeconds()
	return fmt.Sprintf("repeated elaboration timeouts or memory overruns; rate-limited for %ds", secs)
}

func (e *CooldownError) Unwrap() error             { return ErrActorCooldown }
func (e *CooldownError) IsDispatchRejection() bool { return true }

func (e *CooldownError) RetryAfterSeconds() int {
	if e == nil || e.RetryAfter <= 0 {
		return 1
	}
	secs := int(math.Ceil(e.RetryAfter.Seconds()))
	if secs < 1 {
		return 1
	}
	return secs
}

// RequestActor identifies the caller for fair scheduling and rate-limiting.
// Phase 3's `Authenticator` plugs into `ActorResolver` to resolve authenticated UserIDs.
type RequestActor struct {
	Key string
}

// ActorResolver resolves the scheduling identity for an HTTP request.
type ActorResolver interface {
	ResolveActor(r *http.Request) RequestActor
}

type ipActorResolver struct{}

func (ipActorResolver) ResolveActor(r *http.Request) RequestActor {
	if r == nil {
		return RequestActor{Key: "ip:loopback"}
	}
	host, _ := splitNormalizedHostPort(r.RemoteAddr)
	if host == "" || isLoopbackHost(host) {
		return RequestActor{Key: "ip:loopback"}
	}
	if ip := net.ParseIP(host); ip != nil {
		return RequestActor{Key: "ip:" + ip.String()}
	}
	return RequestActor{Key: "ip:" + host}
}

// QueueConfig configures the API server's centralized fair elaboration scheduler.
type QueueConfig struct {
	MaxConcurrency      int
	MaxQueueDepth       int
	MaxPerActorInFlight int
	MaxPerActorQueued   int
	CooldownStrikes     int
	CooldownWindow      time.Duration
	CooldownDuration    time.Duration
	Now                 func() time.Time
}

type queuedTicket struct {
	actor      string
	grantCh    chan struct{}
	granted    bool
	abortedErr error
}

// FairQueueDispatcher centralizes all elaboration queueing in the API server:
//   - Round-robin scheduling across distinct actors
//   - Per-actor concurrency and queue depth caps
//   - Immediate cancellation when `ctx.Done()` fires while still waiting in queue
//   - Per-actor cooldown after repeated worker timeouts or subprocess memory-limit kills
type FairQueueDispatcher struct {
	cfg     QueueConfig
	backend lean.WorkerDispatcher

	mu              sync.Mutex
	inFlightTotal   int
	inFlightByActor map[string]int
	actorQueues     map[string][]*queuedTicket
	actorRing       []string
	rrCursor        int
	totalQueued     int
	strikesByActor  map[string][]time.Time
	cooldownUntil   map[string]time.Time
}

func envPositiveInt(name string) int {
	if raw := strings.TrimSpace(os.Getenv(name)); raw != "" {
		if v, err := strconv.Atoi(raw); err == nil && v > 0 {
			return v
		}
	}
	return 0
}

func envPositiveDuration(name string) time.Duration {
	if raw := strings.TrimSpace(os.Getenv(name)); raw != "" {
		if d, err := time.ParseDuration(raw); err == nil && d > 0 {
			return d
		}
	}
	return 0
}

// NewFairQueueDispatcher constructs a FairQueueDispatcher wrapping `backend` (defaulting to `lean.DefaultWorkerDispatcher()`).
func NewFairQueueDispatcher(cfg QueueConfig, backend lean.WorkerDispatcher) *FairQueueDispatcher {
	if cfg.MaxConcurrency <= 0 {
		cfg.MaxConcurrency = envPositiveInt("PROOF_FOREST_MAX_CONCURRENT_ELAB")
	}
	if cfg.MaxQueueDepth <= 0 {
		if v := envPositiveInt("PROOF_FOREST_MAX_QUEUE_DEPTH"); v > 0 {
			cfg.MaxQueueDepth = v
		} else {
			cfg.MaxQueueDepth = defaultMaxQueueDepth
		}
	}
	if cfg.MaxPerActorInFlight <= 0 {
		cfg.MaxPerActorInFlight = envPositiveInt("PROOF_FOREST_MAX_PER_ACTOR_INFLIGHT")
	}
	if cfg.MaxPerActorQueued <= 0 {
		if v := envPositiveInt("PROOF_FOREST_MAX_PER_ACTOR_QUEUED"); v > 0 {
			cfg.MaxPerActorQueued = v
		} else {
			cfg.MaxPerActorQueued = defaultMaxPerActorQueued
		}
	}
	if cfg.CooldownStrikes <= 0 {
		if v := envPositiveInt("PROOF_FOREST_TIMEOUT_STRIKES"); v > 0 {
			cfg.CooldownStrikes = v
		} else {
			cfg.CooldownStrikes = defaultCooldownStrikes
		}
	}
	if cfg.CooldownWindow <= 0 {
		if d := envPositiveDuration("PROOF_FOREST_TIMEOUT_WINDOW"); d > 0 {
			cfg.CooldownWindow = d
		} else {
			cfg.CooldownWindow = defaultCooldownWindow
		}
	}
	if cfg.CooldownDuration <= 0 {
		if d := envPositiveDuration("PROOF_FOREST_TIMEOUT_COOLDOWN"); d > 0 {
			cfg.CooldownDuration = d
		} else {
			cfg.CooldownDuration = defaultCooldownDuration
		}
	}
	if cfg.Now == nil {
		cfg.Now = time.Now
	}
	if backend == nil {
		backend = lean.DefaultWorkerDispatcher()
	}

	return &FairQueueDispatcher{
		cfg:             cfg,
		backend:         backend,
		inFlightByActor: make(map[string]int),
		actorQueues:     make(map[string][]*queuedTicket),
		strikesByActor:  make(map[string][]time.Time),
		cooldownUntil:   make(map[string]time.Time),
	}
}

func (q *FairQueueDispatcher) effectiveMaxConcurrency() int {
	if q.cfg.MaxConcurrency > 0 {
		return q.cfg.MaxConcurrency
	}
	return lean.EffectiveWorkerCapacity()
}

func (q *FairQueueDispatcher) effectiveMaxPerActorInFlight(maxConc int) int {
	if q.cfg.MaxPerActorInFlight > 0 {
		if q.cfg.MaxPerActorInFlight > maxConc {
			return maxConc
		}
		return q.cfg.MaxPerActorInFlight
	}
	// Reserve capacity on multi-slot pools so one actor never monopolizes all slots:
	// 1..3 slots -> 1 in-flight per actor; 4+ slots -> 2 in-flight per actor.
	if maxConc >= 4 {
		return 2
	}
	return 1
}

func (q *FairQueueDispatcher) Dispatch(ctx context.Context, meta lean.DispatchContext, filename, cleanSource string, res lean.WorkspaceResolution) (*lean.ProofForest, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	actor := strings.TrimSpace(meta.ActorKey)
	if actor == "" {
		actor = "ip:loopback"
	}

	release, err := q.acquire(ctx, actor)
	if err != nil {
		return nil, err
	}

	// `ctx` remains cancellable during any pre-execution busy/warmup wait; the underlying worker
	// backend detaches cancellation (`context.WithoutCancel`) once a warm Lean slot accepts the job.
	forest, execErr := q.backend.Dispatch(ctx, meta, filename, cleanSource, res)
	release(execErr)
	return forest, execErr
}

func (q *FairQueueDispatcher) acquire(ctx context.Context, actor string) (func(error), error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}

	maxConc := q.effectiveMaxConcurrency()
	maxPerActor := q.effectiveMaxPerActorInFlight(maxConc)

	q.mu.Lock()
	now := q.cfg.Now()
	if until, ok := q.cooldownUntil[actor]; ok {
		if now.Before(until) {
			rem := until.Sub(now)
			q.mu.Unlock()
			return nil, &CooldownError{RetryAfter: rem}
		}
		delete(q.cooldownUntil, actor)
	}

	// Fast path: immediate admission when capacity is free and nobody is queued ahead of us.
	if q.totalQueued == 0 && q.inFlightTotal < maxConc && q.inFlightByActor[actor] < maxPerActor {
		q.inFlightTotal++
		q.inFlightByActor[actor]++
		q.mu.Unlock()
		return q.makeReleaseFunc(actor), nil
	}

	if q.inFlightByActor[actor]+len(q.actorQueues[actor]) >= maxPerActor+q.cfg.MaxPerActorQueued {
		q.mu.Unlock()
		return nil, ErrActorQueueLimit
	}
	if q.totalQueued >= q.cfg.MaxQueueDepth {
		q.mu.Unlock()
		return nil, ErrQueueFull
	}

	ticket := &queuedTicket{
		actor:   actor,
		grantCh: make(chan struct{}),
	}
	if len(q.actorQueues[actor]) == 0 {
		q.actorRing = append(q.actorRing, actor)
	}
	q.actorQueues[actor] = append(q.actorQueues[actor], ticket)
	q.totalQueued++
	q.scheduleLocked(maxConc, maxPerActor)
	q.mu.Unlock()

	select {
	case <-ticket.grantCh:
		if ticket.abortedErr != nil {
			return nil, ticket.abortedErr
		}
		release := q.makeReleaseFunc(actor)
		if err := ctx.Err(); err != nil {
			// Canceled right as the ticket was granted before starting worker execution:
			// hand the slot straight to the next waiting actor without touching `lean-worker`.
			release(nil)
			return nil, err
		}
		return release, nil

	case <-ctx.Done():
		q.mu.Lock()
		if !ticket.granted {
			q.removeTicketLocked(ticket)
			q.scheduleLocked(maxConc, maxPerActor)
			q.mu.Unlock()
			return nil, ctx.Err()
		}
		aborted := ticket.abortedErr
		q.mu.Unlock()
		if aborted != nil {
			return nil, aborted
		}
		q.makeReleaseFunc(actor)(nil)
		return nil, ctx.Err()
	}
}

func (q *FairQueueDispatcher) makeReleaseFunc(actor string) func(error) {
	var once sync.Once
	return func(execErr error) {
		once.Do(func() {
			maxConc := q.effectiveMaxConcurrency()
			maxPerActor := q.effectiveMaxPerActorInFlight(maxConc)

			q.mu.Lock()
			if q.inFlightTotal > 0 {
				q.inFlightTotal--
			}
			if cur := q.inFlightByActor[actor]; cur <= 1 {
				delete(q.inFlightByActor, actor)
			} else {
				q.inFlightByActor[actor] = cur - 1
			}

			if errors.Is(execErr, lean.ErrWorkerTimeout) || errors.Is(execErr, lean.ErrWorkerMemoryLimit) {
				q.recordStrikeLocked(actor)
			}

			q.scheduleLocked(maxConc, maxPerActor)
			q.mu.Unlock()
		})
	}
}

func (q *FairQueueDispatcher) sweepExpiredStateLocked(now time.Time) {
	cutoff := now.Add(-q.cfg.CooldownWindow)
	for actor, until := range q.cooldownUntil {
		if !now.Before(until) {
			delete(q.cooldownUntil, actor)
		}
	}
	for actor, strikes := range q.strikesByActor {
		if len(strikes) == 0 || strikes[len(strikes)-1].Before(cutoff) {
			delete(q.strikesByActor, actor)
		}
	}
}

func (q *FairQueueDispatcher) recordStrikeLocked(actor string) {
	now := q.cfg.Now()
	if len(q.strikesByActor)+len(q.cooldownUntil) > 128 {
		q.sweepExpiredStateLocked(now)
	}
	cutoff := now.Add(-q.cfg.CooldownWindow)
	prev := q.strikesByActor[actor]
	kept := prev[:0]
	for _, ts := range prev {
		if !ts.Before(cutoff) {
			kept = append(kept, ts)
		}
	}
	kept = append(kept, now)
	if len(kept) < q.cfg.CooldownStrikes {
		q.strikesByActor[actor] = kept
		return
	}

	delete(q.strikesByActor, actor)
	until := now.Add(q.cfg.CooldownDuration)
	q.cooldownUntil[actor] = until

	// Immediately drain any queued requests belonging to the cooled-down actor so their backlog
	// cannot continue thrashing warm workers.
	if pending := q.actorQueues[actor]; len(pending) > 0 {
		cdErr := &CooldownError{RetryAfter: q.cfg.CooldownDuration}
		for _, t := range pending {
			t.granted = true
			t.abortedErr = cdErr
			close(t.grantCh)
		}
		q.totalQueued -= len(pending)
		delete(q.actorQueues, actor)
		q.removeActorFromRingLocked(actor)
	}
}

func (q *FairQueueDispatcher) removeTicketLocked(target *queuedTicket) {
	list := q.actorQueues[target.actor]
	for i, t := range list {
		if t == target {
			list = append(list[:i], list[i+1:]...)
			q.totalQueued--
			break
		}
	}
	if len(list) == 0 {
		delete(q.actorQueues, target.actor)
		q.removeActorFromRingLocked(target.actor)
	} else {
		q.actorQueues[target.actor] = list
	}
}

func (q *FairQueueDispatcher) removeActorFromRingLocked(actor string) {
	for i, a := range q.actorRing {
		if a == actor {
			q.actorRing = append(q.actorRing[:i], q.actorRing[i+1:]...)
			if len(q.actorRing) == 0 {
				q.rrCursor = 0
			} else if i < q.rrCursor {
				q.rrCursor--
			} else if q.rrCursor >= len(q.actorRing) {
				q.rrCursor = 0
			}
			return
		}
	}
}

func (q *FairQueueDispatcher) scheduleLocked(maxConc, maxPerActor int) {
	for q.inFlightTotal < maxConc && len(q.actorRing) > 0 {
		ringLen := len(q.actorRing)
		if q.rrCursor >= ringLen || q.rrCursor < 0 {
			q.rrCursor = 0
		}

		grantedOne := false
		for step := 0; step < ringLen; step++ {
			idx := (q.rrCursor + step) % ringLen
			actor := q.actorRing[idx]
			queue := q.actorQueues[actor]
			if len(queue) == 0 {
				continue
			}
			if q.inFlightByActor[actor] >= maxPerActor {
				continue
			}

			ticket := queue[0]
			queue = queue[1:]
			q.totalQueued--
			if len(queue) == 0 {
				delete(q.actorQueues, actor)
				q.actorRing = append(q.actorRing[:idx], q.actorRing[idx+1:]...)
				if len(q.actorRing) == 0 {
					q.rrCursor = 0
				} else {
					q.rrCursor = idx % len(q.actorRing)
				}
			} else {
				q.actorQueues[actor] = queue
				q.rrCursor = (idx + 1) % len(q.actorRing)
			}

			ticket.granted = true
			q.inFlightTotal++
			q.inFlightByActor[actor]++
			close(ticket.grantCh)
			grantedOne = true
			break
		}

		if !grantedOne {
			break
		}
	}
}
