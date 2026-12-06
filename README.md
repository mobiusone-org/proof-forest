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

## Controls & Shortcuts

| Input | Action |
| :--- | :--- |
| **Right-drag / Background drag / Two-finger scroll** | Pan canvas from anywhere (direct right-drag, or `Space` + drag) |
| **Pinch / Scroll wheel** | Smooth cursor-anchored zoom |
| **Drag bottom caption / root conclusion** | Move entire theorem derivation tree |
| **Drag caption `○` port (or `Shift` + drag)** | Connect proven theorem onto an open `sorry` goal (auto-reorders `.lean` declarations if needed) |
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
