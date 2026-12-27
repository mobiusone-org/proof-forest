# Contributing to Proof Forest

Thank you for your interest in contributing to **Proof Forest**! This guide covers our development setup, architectural guardrails, license header rules, Contributor License Agreement (CLA) workflow, and pull request process.

By participating in this project, you agree to abide by our [Code of Conduct](CODE_OF_CONDUCT.md). For security vulnerabilities, please **do not** open a public issue — follow [SECURITY.md](SECURITY.md) instead.

---

## 1. Before Opening a Pull Request

- **Bug fixes, typos, and small test/doc improvements**: Feel free to open a pull request directly.
- **New features, UI changes, or public API additions**: Please open a [Feature Request issue](https://github.com/mobiusone-org/proof-forest/issues/new/choose) first so we can align on scope and compatibility before you invest time in implementation.
- **Zero external runtime dependencies**:
  - The Go server and worker (`go.mod`) use **only the Go standard library** (`CGO_ENABLED=0`) with zero third-party Go modules.
  - The browser frontend (`web/`) uses **vanilla ES modules, HTML, and CSS** with zero npm runtime dependencies, bundlers, or external CDN assets.
  - Do not introduce external Go or JavaScript dependencies without prior discussion and approval in an issue.

---

## 2. Development Setup

### Prerequisites

- **Go**: Version specified in [`go.mod`](go.mod) (`CGO_ENABLED=0` supported across platforms).
- **Git**: Required for `internal/vcs` and workspace Git integration tests.
- **Node.js 22+**: Used strictly by `go test ./web` (`node --test`) to run headless ES module unit tests for the frontend.
- **Lean 4.37.1** *(optional locally, verified in CI)*: Required only if you want to run real Lean 4 kernel integration tests locally without skipping (`PATH` or `~/.elan/bin`). Alternatively, use Docker Compose (`docker compose up -d --build`).

### Running Locally

```bash
# Option A: Docker Compose (web server + isolated Lean 4 worker on http://127.0.0.1:8080)
docker compose up -d --build

# Option B: Standalone binary (uses local `lean` on PATH or ~/.elan/bin)
go build -o proof-forest .
./proof-forest -addr 127.0.0.1:8420
```

See [`Makefile`](Makefile) (`make help`) for multi-worker and reverse-proxy (`Caddy` + `Authelia`) verification targets.

---

## 3. Verification Checklist

Run the following checks from the repository root before submitting a pull request (all of these run in CI):

```bash
# 1. Verify SPDX license headers across all tracked files
./scripts/check-license-headers.sh

# 2. Format Go code and ensure zero unformatted files remain
gofmt -w .
test -z "$(gofmt -l .)"

# 3. Static analysis and compilation
go vet ./...
go build ./...

# 4. Run full Go + frontend ES module (+ local Lean 4, if installed) test suite
go test ./...
```

To run the frontend ES module tests directly with Node.js:

```bash
node --test web/testdata/frontend_unit.test.mjs
node --test web/testdata/ide_and_diff.test.mjs
```

---

## 4. License Headers & Licensing

Proof Forest is licensed under `AGPL-3.0-or-later` ([`LICENSE`](LICENSE)), while built-in sample `.lean` files under `examples/` are licensed under `Apache-2.0` ([`examples/LICENSE`](examples/LICENSE)). See [`LICENSING.md`](LICENSING.md) for architectural boundaries.

Every new source or configuration file must start with the two-line SPDX and copyright header (followed by a blank line):

- **Go (`.go`) and JavaScript (`.js`, `.mjs`)**:
  ```go
  // SPDX-License-Identifier: AGPL-3.0-or-later
  // Copyright (C) 2026 MobiusOne.org and contributors
  ```
- **Internal Lean files (`internal/**/*.lean`)**:
  ```lean
  -- SPDX-License-Identifier: AGPL-3.0-or-later
  -- Copyright (C) 2026 MobiusOne.org and contributors
  ```
- **Sample Lean files under `examples/` (`examples/**/*.lean`)**:
  ```lean
  -- SPDX-License-Identifier: Apache-2.0
  -- Copyright (C) 2026 MobiusOne.org and contributors
  ```
- **YAML, Shell scripts (immediately after `#!/usr/bin/env bash`), `Dockerfile*`, `Makefile`, `Caddyfile`**:
  ```yaml
  # SPDX-License-Identifier: AGPL-3.0-or-later
  # Copyright (C) 2026 MobiusOne.org and contributors
  ```
- **CSS (`.css`)**: `/* SPDX-License-Identifier: AGPL-3.0-or-later */` and `/* Copyright (C) 2026 MobiusOne.org and contributors */`
- **HTML (`.html`)**: Immediately after `<!doctype html>` on line 1 using `<!-- ... -->` comments.

Keep the copyright year at `2026` (year of initial publication) and keep the holder line as `MobiusOne.org and contributors`; under our license-grant CLA, you retain your own copyright and are covered by `and contributors`.

---

## 5. AI-Assisted Contributions

Use of AI coding assistants is permitted, provided that:

1. **Full contributor responsibility**: You have personally read, understood, tested, and verified every line of code, proof, and documentation you submit.
2. **License and IP compliance**: Your submission complies with all representations in Section 5 of [`CLA.md`](CLA.md) and does not copy third-party code under incompatible licenses.
3. **No unreviewed bulk dumps**: Automated or unverified code/issue dumps that you cannot explain or maintain during review will be closed.

---

## 6. Contributor License Agreement (CLA) & Pull Request Flow

1. Create a descriptive topic branch from `main` (e.g., `fix/patcher-indent` or `feat/worker-metrics`).
2. Keep pull requests focused on a single logical change and include unit or integration tests covering new behavior or bug fixes.
3. Open a pull request against `main` following [`.github/PULL_REQUEST_TEMPLATE.md`](.github/PULL_REQUEST_TEMPLATE.md) (`## Summary` and `## Verification`).
4. **Sign the CLA**: On your first pull request, **CLA assistant** will post a status check and comment linking to the signing page. Review [`CLA.md`](CLA.md), enter your **full legal name**, and confirm your agreement. Once signed, future pull requests from the same GitHub account pass the CLA check automatically.
5. All CI checks (`test`, `lean`, `docker`) and the CLA check must pass before a pull request can be squash-merged into `main`.
