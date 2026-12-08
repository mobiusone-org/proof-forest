# Proof Forest

**English** · [日本語](README.ja.md)

An interactive proof-engineering environment that renders **`bussproofs.sty`-style formal derivation trees** on an infinite browser whiteboard while maintaining lossless round-trip synchronization with proof scripts (Lean 4 `.lean`).

## Features

- **`bussproofs.sty` Sequent Derivation Trees & Overlap-Free Auto-Layout**
  - Eliminates boxed card chrome and vertical connector clutter, rendering publication-grade derivation trees composed purely of sequents ($\Gamma, h : P \vdash Q$), 1px horizontal inference bars, and right-aligned rule labels (`→I`, `∧I`, `App`, `Ind`, etc.).
  - Measures exact offscreen typography bounds across subtrees, right-hand rule labels, and theorem captions so multiple derivation trees pack automatically without overlap.
  - Scales UI panels, code editor metrics, sequent bounds, and inference bar widths synchronously from `85%` to `150%` via the topbar text-size control.
- **Persistent Multi-File Workspaces & Local `import` Resolution**
  - Manages both single-file and multi-file projects as persistent server directories under `./workspaces/<project-id>/`, cleanly separating pure `.lean` source files from `<Stem>.proof-forest.json` layout sidecars.
  - Supports drag-and-drop import of `.lean` / `.zip` files or entire local folders, as well as workspace `.zip` and single-file export (either pure `.lean` + `.proof-forest.json` sidecar or embedded `/-! @proof-forest -/` metadata).
  - Resolves intra-workspace `import` graphs (e.g., `import TypeSafety.Syntax`) in topological order, surfaces exported theorems as `Lem (...)` rule candidates, and automatically diagnoses circular `import` chains.
- **Multi-Kernel-Ready `Source Studio` & Bidirectional Sync**
  - Isolates prover-specific syntax, vocabulary, and comment conventions behind [`driver.go`](internal/lean/driver.go) (`ProverDriver`) on the backend and [`web/js/languages/`](web/js/languages/) (`LanguageProfile`) on the frontend to accommodate additional kernels (such as Rocq `.v`).
  - Includes zero-dependency syntax highlighting (CSS Custom Highlight API with DOM fallback), scoped symbol occurrence highlights, sequent-aware ($\Gamma$ / $\phi$) code completion, scoped & workspace-wide symbol rename (preserving whiteboard layout sidecars with immediate kernel re-elaboration), focused theorem range brackets & spotlight bands, inline diagnostic squiggles, a theorem outline jumper, one-click local `import` navigation, and backslash math input (`\to` → `→`).
- **Interactive Proof Construction on the Whiteboard**
  - Synthesizes context-aware inference rule candidates for open obligations (`sorry`) from hypotheses $\Gamma$, target goal $\phi$, and in-scope theorems (same-file and imported) for one-click application.
  - Supports free-form tactic entry, contextual right-click menus on empty canvas and sequents, subgoal extraction (`Extract Theorem…`), drag-to-connect `○` ports onto open `sorry` goals (with automatic declaration reordering), detachable premise subtrees (`◦ ⊢ φ` reference stubs), and per-file Undo / Redo (`⌘Z` / `⌘⇧Z`).
- **Curated Formal Verification Suites**
  - Ships with 5 built-in Lean 4 workspaces: Intuitionistic Logic & Gödel–Gentzen `¬¬` translation (`IntuitionisticLogic.lean`), Hoare Logic & loop invariants (`HoareLogic.lean`), a certified expression-to-stack compiler (`StackCompiler.lean`), a 3-module CBV type-safety proof (`TypeSafety/{Syntax,Progress,Preservation}.lean`), and a ~1,650-node Pigeonhole / sorting-network / BDD benchmark (`ScaleVerification.lean`).
- **Dark Graphite & Paper Light Flat Color System**
  - Switches atomically in a single frame between a matte Dark Graphite theme and a publication-inspired Paper Light theme built strictly from root semantic tokens.
- **Isolated Kernel Container, Single-Binary Portability & 60–120 FPS Rendering**
  - Built strictly with the Go standard library (`CGO_ENABLED=0`) and vanilla ES modules — zero external runtime dependencies.
  - Extracts sequent transitions and kernel diagnostics from Lean 4 `InfoTree` / `MetavarContext` via a network-isolated, read-only `lean-worker` container backed by an in-memory environment LRU cache.
  - Sustains 60–120 FPS on `ScaleVerification.lean` (~1,650 nodes) via 2D R-Tree spatial indexing ($O(\log N)$ culling), 3-tier LOD, and demand-driven rendering (inspectable live via bottom-left `METRICS`).

## Getting Started

### A. Isolated Two-Container Stack (Recommended: Docker / Colima)
Starts the lightweight web/API server (`proof-forest`) alongside the sandboxed Lean 4 kernel container (`lean-worker`, built by default from the lightweight `worker-slim` proof-only target). Workspace files persist under `./workspaces/`.

```bash
docker compose up -d --build
```
* Open `http://127.0.0.1:8420` in your browser.
* By default, the backend runs in **`proof-only` mode** (disallowing metaprogramming/IO execution while tracking user `axiom` dependencies). For single-user loopback use requiring full Lean 4 metaprogramming, start with `LEAN_WORKER_TARGET=worker-full PROOF_FOREST_LEAN_MODE=full docker compose up -d --build` (or `-lean-mode full` on the standalone binary).
* For shared or public non-loopback deployments behind TLS, set `PROOF_FOREST_ALLOWED_HOSTS="proof.example.edu"` together with either `AUTH_MODE=public` (stateless Lean 4 Web-style playground with zero server disk writes) or `AUTH_MODE=proxy` + `TRUSTED_PROXY_CIDRS` (authenticated per-user workspaces, `unlisted` link sharing, and 1-click Fork behind `oauth2-proxy`, Authelia, Caddy, Cloudflare Access, or Tailscale; set `PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND=true` to also let guests try the playground before signing in).
* Run `docker compose down` to stop the stack.

### B. Standalone Host Binary
```bash
go build -o proof-forest .
./proof-forest -addr 127.0.0.1:8420
```
Open `http://127.0.0.1:8420` in your browser (detects the local `lean` toolchain on `PATH` or `~/.elan/bin`; Lean 4 is required for kernel elaboration and interactive proof editing).

### C. Shared & Reverse-Proxy Deployments (`AUTH_MODE=public` / `proxy`)

When running `AUTH_MODE=proxy` (trusting `X-Forwarded-User` from peers in `TRUSTED_PROXY_CIDRS`), **both** preconditions below MUST hold at all times — if either breaks, an attacker can forge the user header and read, overwrite, or delete other users' private workspaces:

1. **Port `8420` is reachable only through the reverse proxy.** Keep `PROOF_FOREST_BIND_ADDR=127.0.0.1` when the proxy runs on the same host, or connect the proxy and `proof-forest` over an internal Docker network without publishing `8420` externally. Never add a Docker bridge subnet to `TRUSTED_PROXY_CIDRS` while `0.0.0.0:8420` is published, because NATted external clients can appear with the bridge gateway IP.
2. **The proxy strips and overwrites incoming identity headers.** Configure the proxy to discard any client-sent `X-Forwarded-User` (or `PROOF_FOREST_PROXY_USER_HEADER`), `X-Forwarded-For`, and `X-Forwarded-Proto` headers on every request, including unauthenticated requests when `PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND=true`.

| Variable | Default | Purpose |
| :--- | :--- | :--- |
| `AUTH_MODE` | `none` | `none` (single-user loopback), `public` (stateless playground, zero disk writes), or `proxy` (authenticated workspaces + `unlisted` links + Fork) |
| `PROOF_FOREST_BIND_ADDR` | `127.0.0.1` | Container-published host bind IP (`compose.yaml`, overrides `-addr` for startup exposure checks); `AUTH_MODE=none` and `full` mode refuse accidental non-loopback exposure |
| `PROOF_FOREST_ALLOWED_HOSTS` | loopback only | Comma-separated allowed `Host` headers or `.domain` suffixes (e.g. `proof.example.edu`) |
| `TRUSTED_PROXY_CIDRS` | `127.0.0.0/8,::1/128` | Proxy peer IP/CIDR allowlist trusted to supply `X-Forwarded-*` headers |
| `PROOF_FOREST_PROXY_USER_HEADER` | `X-Forwarded-User` | Header carrying the authenticated user ID in `proxy` mode |
| `PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND` | `false` | Allow unauthenticated visitors in `proxy` mode to use the stateless playground and open `unlisted` links |
| `PROOF_FOREST_ALLOW_INSECURE_NONE` / `PROOF_FOREST_ALLOW_INSECURE_HTTP` | `false` | Explicit opt-ins to permit `AUTH_MODE=none` on non-loopback bindings or plain HTTP on non-loopback `proxy` requests |
| `PROOF_FOREST_WORKSPACES_DIR` | `./workspaces` | Persistent workspace directory (`250` files / `32 MiB` max per workspace across all modes, including `none`) |
| `PROOF_FOREST_MAX_WORKSPACES_PER_USER` / `PROOF_FOREST_LEGACY_OWNER` | `64` / *(empty)* | Per-user workspace cap in shared modes / User ID to claim pre-existing unowned workspaces on startup |
| `PROOF_FOREST_LEAN_MODE` | `proof-only` | `proof-only` (blocks `#eval`/IO/metaprogramming) or `full` (single-user loopback only) |
| `LEAN_WORKER_URL` / `LEAN_WORKER_PROCS` / `LEAN_WORKER_TIMEOUT` | *(local)* / `2` (`compose`) / `10s` (`25s` full) | Comma-separated `lean-worker` URLs, persistent Lean slots per worker (`1..16`), and per-elaboration timeout |
| `LEAN_SUBPROCESS_MAX_RSS_MB` / `LEAN_SUBPROCESS_RECYCLE_RSS_MB` / `LEAN_SUBPROCESS_MAX_REQS` | `1536` / `1024` / `250` | Per-subprocess hard RSS kill limit, post-request soft RSS recycle threshold, and request recycle count |
| `PROOF_FOREST_MAX_CONCURRENT_ELAB` / `PROOF_FOREST_MAX_QUEUE_DEPTH` | worker capacity / `32` | Global concurrent elaborations and bounded fair-queue depth (`503` / `elaborationSkipped` when full) |
| `PROOF_FOREST_MAX_PER_ACTOR_INFLIGHT` / `PROOF_FOREST_MAX_PER_ACTOR_QUEUED` | `1` (`2` if `≥ 4` slots) / `6` | Per-actor in-flight and queued elaboration caps (`429` when exceeded) |
| `PROOF_FOREST_TIMEOUT_STRIKES` / `PROOF_FOREST_TIMEOUT_WINDOW` / `PROOF_FOREST_TIMEOUT_COOLDOWN` | `2` / `60s` / `15s` | Repeated-timeout strike count, observation window, and actor cooldown duration |

## Controls & Shortcuts

| Input | Action |
| :--- | :--- |
| **`Select & Move` (`V`): Empty-space drag / `Shift` + click** | Marquee-select or toggle multiple theorem trees & standalone notes, then drag any selected item to move together (`Esc` clears) |
| **Right-drag / `Pan` (`H`) / `Space` + drag / Two-finger scroll** | Pan canvas from anywhere (`Pan` mode suppresses element hover, drag, and accidental clicks) |
| **Pinch / Scroll wheel** | Smooth cursor-anchored zoom |
| **Drag bottom caption / root conclusion** | Move entire theorem derivation tree (sequent-anchored notes follow automatically) |
| **Drag caption `○` port** | Connect proven theorem onto an open `sorry` goal (auto-reorders `.lean` declarations if needed) |
| **Drag premise sequent** | Detach subtree onto free canvas space (leaves `◦ ⊢ φ` stub + dashed leader; double-click to snap back) |
| **Right-click empty canvas** | Create new theorem at cursor (`New Theorem Here…`), add note, auto-arrange, or Undo/Redo |
| **Click open goal (`sorry`) / Right-click sequent / Inspector** | Apply inference rule, extract standalone theorem, fold/unfold premises, or `Reset to sorry` |
| **Topbar `Board` / `Code` switch (`⌘\` / `|`)** | Swap between Whiteboard-first (`Board`) and Code-first (`Code`: full-height center editor + side map) |
| **Canvas top-right `Fullscreen` (`\`)** | Collapse/restore both side panes for fullscreen whiteboard (split-edge `‹` / `›` tabs or `E` / `B` toggle individually) |
| **`\to` + `Space` / `Tab` in `Source`** | Expand Lean 4 backslash math/logic abbreviations (also active in `Inspector` and `New Theorem`; JIS `¥` / KS `₩` map to `\`) |
| **`Ctrl + Space` / Auto-complete · `F2` (`Rename`) in `Source`** | Sequent-aware ($\Gamma$ / $\phi$) code completion · Scoped hypothesis or workspace-wide theorem rename |
| **`⌘/` · `Alt + ↑/↓` · `⌘↵` · `⌘S` in `Source`** | Toggle comment · Step through open goals/errors · Elaborate · Save to workspace & elaborate |
| **Gutter `↗` · `F12` · `⌘ + Click` · Inspector `↗` chip** | Jump directly to imported module file or referenced theorem declaration & derivation tree (cross-file) |
| **Topbar `?` button (`?` key)** | Open keyboard shortcuts & backslash math input reference |
| **`⌘Z` / `⌘⇧Z` (Topbar / Right-click menu)** | Undo / Redo proof steps and layout edits (native text Undo / Redo when editor is focused) |
| **Bottom-right `OVERVIEW` / Bottom-left `METRICS`** | Toggle overview minimap / Toggle on-demand engine performance telemetry |
