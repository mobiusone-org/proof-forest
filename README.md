# Proof Forest

**English** · [日本語](README.ja.md)

[![CI](https://github.com/mobiusone-org/proof-forest/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/mobiusone-org/proof-forest/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/mobiusone-org/proof-forest?include_prereleases&label=release)](https://github.com/mobiusone-org/proof-forest/releases)
[![Lean 4](https://img.shields.io/badge/Lean_4-%E2%89%A5_4.36-2563eb)](https://lean-lang.org/)
[![Go Reference](https://pkg.go.dev/badge/github.com/mobiusone-org/proof-forest/proofforest.svg)](https://pkg.go.dev/github.com/mobiusone-org/proof-forest/proofforest)
[![License: AGPL-3.0-or-later](https://img.shields.io/badge/license-AGPL--3.0--or--later-blue)](LICENSING.md)

An interactive proof environment for **Lean 4** that visualizes and builds formal derivation trees on an infinite browser whiteboard, synchronized two-way with `.lean` proof scripts.

![Proof Forest — Interactive derivation whiteboard, rule inspector, and synchronized Lean 4 source](docs/images/whiteboard-dark.png)

## Features

- **Visual Derivation Whiteboard**
  - Renders theorems as sequent derivation trees ($\Gamma \vdash \varphi$) with horizontal inference bars and rule labels, packed automatically without overlap.
  - Freely move trees, detach premise subtrees, attach notes to sequents or the canvas, switch between bottom-up (`Gentzen`) and `Top-Down` orientations, compact long $\Gamma$ contexts, fold deep premises, inspect cross-theorem links, and navigate via a resizable `OVERVIEW` minimap.
- **Interactive Proof Construction**
  - Right-click any open goal (`sorry`) — or select it to inspect its context $\Gamma$ in the `Inspector` — to apply context-aware inference rule suggestions synthesized from hypotheses, logical connectives, and in-scope or imported theorems, or enter custom Lean 4 tactics.
  - Create new theorems on the canvas, extract open subgoals into standalone lemmas, and drag a proven theorem's `○` port onto an open `sorry` goal to apply it (automatically reordering declarations when needed).
- **Two-Way Sync with Lean 4 (`Board` & `Code` Views)**
  - Toggle between a whiteboard-first view (`Board`) and an editor-first view (`Code`); selecting a sequent highlights the corresponding proof line, while editing `.lean` code re-verifies with Lean 4 and preserves custom whiteboard positions.
  - Includes syntax highlighting, inline kernel diagnostics, sequent-aware completion, backslash math input (`\to` → `→`), scoped and cross-file symbol rename, theorem outline navigation, go-to-definition, and a 1-click code minimap with theorem status and diagnostic/occurrence markers.
- **Multi-File Workspaces, Git & Sharing**
  - Resolves intra-workspace `import` dependencies across multi-file Lean 4 projects while keeping `.lean` files pure by storing whiteboard positions and notes in `.proof-forest.json` sidecars (or optionally embedded as a `/-! @proof-forest -/` comment on single-file export).
  - Import or export `.lean` files, folders, and `.zip` archives; initialize or clone **Git** repositories (branches, commits, pull/push/sync, SSH deploy keys, and tokens) from the `Files` pane; open any **public GitHub repository** directly in read-only mode (`?gh=owner/repo[@ref]` with optional `&dir=...` scope, live derivation trials, and 1-click Fork); and share read-only links or fork workspaces in shared deployments.
- **Themes, Text Scaling & Example Suites**
  - Switch instantly between **Dark Graphite** and **Paper Light** themes, and scale UI panels, editor text, and derivation typography together (`80%`–`150%`).
  - Ships with 5 built-in Lean 4 workspaces: Intuitionistic Logic (`IntuitionisticLogic.lean`), Hoare Logic (`HoareLogic.lean`), a verified stack compiler (`StackCompiler.lean`), multi-file CBV type safety (`TypeSafety/`), and a 1,650+ node scale benchmark (`ScaleVerification.lean`).

| Paper Light · Multi-File & Git | Code-First View (`Code` Mode) |
| :---: | :---: |
| ![Multi-file workspace and Git controls in Paper Light theme](docs/images/multifile-light.png) | ![Code-first view with center Lean 4 editor, code minimap, and live derivation map](docs/images/code-view.png) |

## Getting Started

### Docker Compose (Recommended)

Starts the web server alongside an isolated Lean 4 worker container. Workspaces persist under `./workspaces/`.

```bash
docker compose up -d --build
```

- Open `http://127.0.0.1:8080` in your browser.
- Run `docker compose down` to stop.

### Standalone Binary

Requires a local Lean 4 toolchain on `PATH` or `~/.elan/bin`.

```bash
go build -o proof-forest .
./proof-forest -addr 127.0.0.1:8420
```

Open `http://127.0.0.1:8420` in your browser.

For headless CI quality gates, automated grading, or pre-generating derivation forest bundles without starting the web server, use `proof-forest verify` (supports Lean 4.36+; exits with code `3` / `unsupported_toolchain` on older toolchains):

```bash
./proof-forest verify -fail-on-sorry -fail-on-custom-axioms ./path/to/lean-project
./proof-forest verify -out ./verified-bundle -json ./path/to/lean-project
```

## Controls & Shortcuts

| Input | Action |
| :--- | :--- |
| **`Select & Move` (`V`) · Empty-space drag / `Shift + Click`** | Marquee-select or toggle multiple trees and notes, then drag together (`Esc` clears) |
| **Right-drag / `Pan` (`H`) / `Space` + drag / Two-finger scroll** | Pan the whiteboard from anywhere |
| **Pinch / Scroll wheel** | Zoom toward cursor (`100%` badge resets zoom; `F` fits all trees) |
| **Drag theorem caption / conclusion** | Move an entire derivation tree (anchored notes follow) |
| **Drag caption `○` port** | Apply a proven theorem onto an open `sorry` goal |
| **Drag premise sequent** | Detach a subtree onto free space (double-click `◦ ⊢ φ` stub to reattach) |
| **Right-click sequent** | Apply inference rules, extract a standalone theorem, fold premises, or reset to `sorry` |
| **Right-click empty canvas · `T` / `N`** | Create a new theorem (`T`) or note (`N`; `⇧N` attaches to the selected sequent) |
| **`Board` / `Code` (`⌘\`) · Fullscreen (`\`)** | Switch whiteboard-first / code-first view · Toggle fullscreen whiteboard (`E` / `B` toggle side panes) |
| **`\to` + `Space` / `Tab`** | Expand Lean 4 math abbreviations in `Source`, `Inspector`, and dialogs (`?` opens full reference & Quick Tour) |
| **Right-click in `Source`** | Open symbol navigation / rename, whiteboard focus, subgoal extraction / note, and clipboard menu (`⇧ + Right-click` opens browser menu) |
| **`Ctrl + Space` · `F2` · `F12` / `⌘ + Click` (`⇧F12`) in `Source`** | Context-aware completion · Scoped or cross-file rename · Jump to definition / imported file (or list references) |
| **`⌘P` (`⌘⇧P` / `⌘⇧F`) · `⌘F` in `Source`** | Quick Open file / `:line`, workspace symbols, or cross-file text search · In-file find & replace |
| **`⌘/` · `Alt + ↑/↓` · `⌘↵` · `⌘S` in `Source`** | Toggle comment · Previous / next open goal or diagnostic · Elaborate · Save & elaborate |
| **`⌘Z` / `⌘⇧Z`** | Undo / Redo proof steps and layout edits |

## Deployment & Architecture

### Architecture Summary

- **Zero-dependency runtime & embeddable Go package**: Go standard library server (`CGO_ENABLED=0`) serving embedded vanilla ES modules, embeddable in external Go modules via `github.com/mobiusone-org/proof-forest/proofforest` with pluggable `Store` (plus optional `ForestCacheStore` / `GitWorkspaceStore`), read-only `VerificationStore`, VCS `Vault`, and `Authenticator` backends.
- **Sandboxed Lean 4 verification**: Runs in **`proof-only` mode** by default inside a network-isolated, read-only `lean-worker` container (disallowing `#eval`, IO, and metaprogramming while tracking user `axiom` dependencies). For local single-user use requiring full Lean 4 metaprogramming or Mathlib, start with `LEAN_WORKER_TARGET=worker-full PROOF_FOREST_LEAN_MODE=full docker compose up -d --build` or `LEAN_WORKER_TARGET=worker-mathlib PROOF_FOREST_LEAN_MODE=full docker compose up -d --build` (or `-lean-mode full` on the binary). With Mathlib, prefer `import Mathlib.Tactic` (or specific submodules) or place `module` on line 1 before `import Mathlib` for fast, memory-efficient verification; unprefixed `import Mathlib` (e.g. for `#eval` without `meta import`) is also supported, and hosts with ample RAM can set `LEAN_WORKER_MEM_LIMIT=8g` (or `LEAN_MATHLIB_MEM_LIMIT=8g` in `compose.multi.yaml`).
- **High-framerate rendering**: 2D R-Tree spatial culling, multi-resolution Canvas2D mip-tile caching, and virtualized source/minimap rendering sustain 60–120 FPS across thousand-node forests and multi-thousand-line files (inspectable under bottom-left `METRICS`).

### Shared & Reverse-Proxy Deployments (`AUTH_MODE=public` / `proxy`)

For non-loopback deployments behind TLS, set `PROOF_FOREST_ALLOWED_HOSTS` (e.g., `"proof.example.edu"`) with either `AUTH_MODE=public` (stateless playground with zero server disk writes and browser-side draft persistence) or `AUTH_MODE=proxy` + `TRUSTED_PROXY_CIDRS` (authenticated per-user workspaces, 3-tier visibility with `private`, `members` for signed-in Server Portal search & Quick Switcher pinning, and `public` for zero-compute unauthenticated static link viewing, plus 1-click Fork behind an auth proxy; add optional `PROOF_FOREST_AUTH_LOGIN_URL` / `PROOF_FOREST_AUTH_LOGOUT_URL` and `PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND=true` to also let guests run the playground and sign in smoothly without losing drafts).

When running `AUTH_MODE=proxy`, **both** conditions below must hold so clients cannot forge identity headers:

1. **Port `8420` is reachable only through the reverse proxy.** Keep `PROOF_FOREST_BIND_ADDR=127.0.0.1` for a same-host proxy, or use an internal Docker network without publishing `8420` externally. Never add a Docker bridge subnet to `TRUSTED_PROXY_CIDRS` while `0.0.0.0:8420` is published.
2. **The proxy strips and overwrites incoming identity headers.** Discard client-supplied `X-Forwarded-User` (or `PROOF_FOREST_PROXY_USER_HEADER` / `PROOF_FOREST_PROXY_DISPLAY_HEADER`), `X-Forwarded-For`, and `X-Forwarded-Proto` headers on every request, including unauthenticated requests.

To test `AUTH_MODE=proxy` locally with TLS and forward-auth SSO (`Caddy` + `Authelia`, demo users `prof` / `alice` / `bob` with password `proof-forest-lab` — replace secrets before real use), run the example in [`deploy/proxy-auth/`](deploy/proxy-auth/compose.yaml) and open `https://127.0.0.1:8443` (can stay running alongside no-auth `http://127.0.0.1:8080`; `make verify-up` / `make verify-up-multi` / `make verify-status` / `make verify-down` manage both together, where `verify-up-multi` layers [`compose.multi.yaml`](compose.multi.yaml) to expose multiple Lean versions, `proof-only` / `full`, and `Mathlib` workers side-by-side):

```bash
docker compose -f deploy/proxy-auth/compose.yaml up -d --build
```

<details>
<summary>Environment Variables Reference</summary>

| Variable | Default | Purpose |
| :--- | :--- | :--- |
| `AUTH_MODE` | `none` | `none` (local single-user), `public` (stateless playground), or `proxy` (authenticated workspaces + `private`/`members`/`public` sharing + Portal & Pins + Fork) |
| `PROOF_FOREST_BIND_ADDR` / `PROOF_FOREST_PORT` | `127.0.0.1` / `8080` | Host bind IP and published HTTP port in `compose.yaml`; `AUTH_MODE=none` and `full` mode refuse accidental non-loopback exposure |
| `PROOF_FOREST_ALLOWED_HOSTS` | loopback only | Comma-separated allowed `Host` headers or `.domain` suffixes (e.g., `proof.example.edu`) |
| `TRUSTED_PROXY_CIDRS` | `127.0.0.0/8,::1/128` | Proxy peer IP/CIDR allowlist trusted to supply `X-Forwarded-*` headers |
| `PROOF_FOREST_PROXY_USER_HEADER` | `X-Forwarded-User` | Header carrying the authenticated user ID in `proxy` mode |
| `PROOF_FOREST_PROXY_DISPLAY_HEADER` | *(empty)* | Optional header carrying a human-readable display handle (`ownerLabel`) in `proxy` mode (e.g., `X-Forwarded-Preferred-Username`) |
| `PROOF_FOREST_AUTH_LOGIN_URL` / `PROOF_FOREST_AUTH_LOGOUT_URL` | *(empty)* | Optional sign-in / sign-out navigation URLs in `proxy` mode (`/path` or `https://...`, e.g., `/oauth2/sign_in`) |
| `PROOF_FOREST_UI_EXTENSION_URL` | *(empty)* | Optional same-origin UI extension ES module path exposed in `/api/status` (e.g., `/ext/integration.js`, preserving `script-src 'self'`) |
| `PROOF_FOREST_SOURCE_URL` | `https://github.com/mobiusone-org/proof-forest` | Public source repository URL exposed in `/api/status` and UI `Source` links (set this to your own public repository when operating a modified deployment under AGPL-3.0 Section 13) |
| `PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND` | `false` | Allow unauthenticated visitors in `proxy` mode to run trial derivations on built-in samples and internal users' `public` links (`false` still permits zero-compute static viewing of `public` links; does not enable external GitHub fetching) |
| `PROOF_FOREST_ALLOW_PUBLIC_GITHUB` | `false` (`proxy`) / `true` (`public`) | Allow unauthenticated visitors to open arbitrary public GitHub repositories (`?gh=owner/repo`). Orthogonal to `PROOF_FOREST_ALLOW_PUBLIC_PLAYGROUND`: disabled by default in `proxy` mode (restricted to signed-in internal users) |
| `PROOF_FOREST_ALLOW_PUBLIC_LISTING` / `PROOF_FOREST_MAX_PUBLIC_LISTED` | `true` / `100` | Allow Server Portal sharing (`members` and `public` visibility) in shared modes (`false` restricts to `private` for courses/exams) and cap listed portal workspaces |
| `PROOF_FOREST_ALLOW_INSECURE_NONE` / `PROOF_FOREST_ALLOW_INSECURE_HTTP` | `false` | Explicit opt-ins for `AUTH_MODE=none` on non-loopback bindings or plain HTTP on non-loopback `proxy` requests |
| `PROOF_FOREST_WORKSPACES_DIR` | `./workspaces` | Persistent workspace directory (defaults to `250` files / `32 MiB` max per standard workspace) |
| `PROOF_FOREST_MAX_WORKSPACE_FILES` / `PROOF_FOREST_MAX_WORKSPACE_MB` | `250` / `32` | Per-workspace proof file count and byte cap (MiB); set `0` or `unlimited` on self-hosted servers to lift limits |
| `PROOF_FOREST_CACHE_FLUSH_INTERVAL` | `15s` | Periodic write-behind `.forest-cache` flush interval across persisted workspaces (`0s` flushes synchronously; remaining entries flush on `SIGINT` / `SIGTERM` shutdown) |
| `PROOF_FOREST_MAX_WORKSPACES_PER_USER` / `PROOF_FOREST_LEGACY_OWNER` | `64` / *(empty)* | Per-user workspace cap in shared modes / User ID to claim pre-existing unowned workspaces on startup |
| `PROOF_FOREST_LEAN_MODE` | `proof-only` | `proof-only` (disables `#eval`/IO/metaprogramming) or `full` (local single-user loopback only) |
| `PROOF_FOREST_WORKERS` / `PROOF_FOREST_DEFAULT_ENV` | *(uses `LEAN_WORKER_URL` or local)* / *(first env)* | Comma-separated Worker API v1 URLs (auto-grouped by `environment.id` into selectable environments or replica pools) and default environment ID |
| `PROOF_FOREST_ALLOW_UNRESTRICTED_WORKERS` | `false` | Allow isolated `unrestricted` prover workers (e.g., Mathlib, Rocq) in self-hosted `AUTH_MODE=proxy` or loopback `none` |
| `PROOF_FOREST_ENV_ID` / `PROOF_FOREST_ENV_LABEL` | `lean4-<mode>` / *(auto)* | Custom environment ID and base toolchain display name (e.g., `Lean 4.37.1`, without policy/profile suffixes) advertised in `/v1/info` |
| `LEAN_WORKER_URL` / `LEAN_WORKER_PROCS` / `LEAN_WORKER_TIMEOUT` | *(local)* / `2` (`compose`) / `10s` (`25s` full) | Comma-separated `lean-worker` URLs, persistent Lean slots per worker (`1..16`), and per-elaboration timeout |
| `LEAN_SUBPROCESS_MAX_RSS_MB` / `LEAN_SUBPROCESS_RECYCLE_RSS_MB` / `LEAN_SUBPROCESS_MAX_REQS` | `1536` (`2560` in `worker-mathlib`) / `1024` (`1792`) / `250` | Per-subprocess hard RSS limit, post-request soft RSS recycle threshold, and request recycle count |
| `LEAN_ISOLATE_ACTORS` | `true` (`full`) / `false` (`proof-only`) | Recycle `full` (`unrestricted`) worker subprocesses and slot-scoped `TMPDIR` across differing or empty `ActorKey`s while preserving same-actor warm `EnvCache` (process/temp-dir hygiene; pair with per-container isolation or `LEAN_WORKER_PROCS=1` for untrusted multi-tenancy) |
| `PROOF_FOREST_MAX_CONCURRENT_ELAB` / `PROOF_FOREST_MAX_QUEUE_DEPTH` | worker capacity / `32` | Global concurrent elaborations and bounded fair-queue depth |
| `PROOF_FOREST_MAX_PER_ACTOR_INFLIGHT` / `PROOF_FOREST_MAX_PER_ACTOR_QUEUED` | `1` (`2` if `≥ 4` slots) / `6` | Per-actor in-flight and queued elaboration caps |
| `PROOF_FOREST_TIMEOUT_STRIKES` / `PROOF_FOREST_TIMEOUT_WINDOW` / `PROOF_FOREST_TIMEOUT_COOLDOWN` | `2` / `60s` / `15s` | Repeated-timeout strike count, window, and actor cooldown duration |
| `PROOF_FOREST_SECRETS_DIR` / `PROOF_FOREST_SECRET_KEY` | `<workspaces>/.vcs-vault` / *(auto)* | Encrypted Git credentials & deploy-key vault directory and master key (`AES-256-GCM`) |
| `PROOF_FOREST_GIT_RESTRICT_HOSTS` | *(unrestricted)* | Optional comma-separated allowlist of permitted outbound Git hosts or `.domain` suffixes (e.g., `github.com,gitlab.example.edu`) |
| `PROOF_FOREST_GIT_ALLOWED_HOSTS` / `PROOF_FOREST_GIT_SHARED_CONFIG` | *(public hosts)* / *(empty)* | Allowed private/on-prem Git hosts through SSRF guard / Path to server-shared Git credentials JSON |
| `PROOF_FOREST_GIT_AMBIENT` / `PROOF_FOREST_MAX_GIT_WORKSPACE_MB` | `true` (host `none`; `false` in `compose`) / `128` | Host OS Git credential passthrough (`AUTH_MODE=none` only) / Max Git-backed workspace size in MiB (`0` or `unlimited` lifts cap) |
| `PROOF_FOREST_GITHUB_TOKEN` | *(empty)* | Optional GitHub token to raise upstream archive download rate limits for the read-only `?gh=owner/repo` viewer |

</details>

## Contributing

Contributions are welcome! Please read [`CONTRIBUTING.md`](CONTRIBUTING.md) for development setup, test commands, SPDX header rules, and our pull request process, and review [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md). External contributions require signing the Individual Contributor License Agreement ([`CLA.md`](CLA.md)).

To report a security vulnerability privately, please follow [`SECURITY.md`](SECURITY.md).

## License

Proof Forest is licensed under the **GNU Affero General Public License v3.0 or later** (`AGPL-3.0-or-later`); see [`LICENSE`](LICENSE). Built-in Lean 4 sample files under [`examples/`](examples/) are licensed under **Apache-2.0** ([`examples/LICENSE`](examples/LICENSE)).

See [`LICENSING.md`](LICENSING.md) for details on scope, user-authored proofs, Worker API v1 / Go embedding / UI extension boundaries, and licensing inquiries (`licensing@mobiusone.org`).
