# Proof Forest Licensing Guide

This document explains how licenses apply across the Proof Forest repository, its sample proof files, user-authored proofs, and extension/integration boundaries. The authoritative legal terms are the license texts in [`LICENSE`](LICENSE) and [`examples/LICENSE`](examples/LICENSE).

---

## 1. Main License (`AGPL-3.0-or-later`)

Proof Forest is free and open-source software licensed under the **GNU Affero General Public License, version 3 or (at your option) any later version** (`AGPL-3.0-or-later`). See [`LICENSE`](LICENSE) for the complete license text.

Tracked files in this repository that cannot or do not carry inline comment headers — including project Markdown documentation, images under `docs/images/`, JSON test fixtures (`*.json`), `go.mod`, `.gitignore`, `.dockerignore`, and `.mailmap` — are covered by `AGPL-3.0-or-later` unless explicitly stated otherwise below. This excludes the verbatim license texts themselves ([`LICENSE`](LICENSE) and [`examples/LICENSE`](examples/LICENSE)), [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) (adapted from Contributor Covenant v2.1 under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)), and [`CLA.md`](CLA.md) (the legal agreement text governing contributions, adapted from the Apache Individual CLA v2.2).

## 2. Built-in Sample Proofs (`examples/` — `Apache-2.0`)

All Lean 4 sample files under `examples/` (`examples/*.lean` and `examples/TypeSafety/*.lean`) are licensed under the **Apache License, Version 2.0** (`Apache-2.0`). See [`examples/LICENSE`](examples/LICENSE) for the complete license text.

This matches the licensing used across the Lean 4 ecosystem and allows you to freely copy, modify, teach with, and incorporate the sample `.lean` files into your own projects without AGPL obligations. Note that [`examples/embed.go`](examples/embed.go) is part of the Proof Forest Go server itself and remains licensed under `AGPL-3.0-or-later`.

## 3. Copyright Holder & Legal Entity

Copyright notices in this repository identify `MobiusOne.org` (or `MobiusOne.org and contributors`).

**MobiusOne.org** is the trade name (屋号) of **Atsushi Satoh**, an individual sole proprietor in Japan.

## 4. User Content & Proof Artifacts

Everything you create, edit, verify, commit, or export using Proof Forest — including `.lean` source files, `.proof-forest.json` whiteboard layout and note sidecars, embedded `/-! @proof-forest -/` layout comments, Git repository contents, and exported `.zip` archives — belongs to you (or its respective authors). Using Proof Forest does **not** place your proof scripts or workspace artifacts under Proof Forest's license.

## 5. Architectural Boundaries

### Prover Workers (`Worker API v1`)

An external prover worker running as a separate process or container that communicates with Proof Forest solely over HTTP via the documented JSON `Worker API v1` protocol (`/healthz`, `/v1/info`, `/v1/elaborate`, `/v1/mutate`) is treated as a separate program rather than a derivative work of the Proof Forest server.

(The `cmd/lean-worker` binary and `internal/lean/extractor/ProofForestExtractor.lean` implementation distributed in this repository are part of Proof Forest and are licensed under `AGPL-3.0-or-later`.)

### Go Package Embedding (`proofforest`)

Importing `github.com/mobiusone-org/proof-forest/proofforest` compiles and links Proof Forest directly into a combined Go executable. Any resulting combined program is subject to `AGPL-3.0-or-later` unless covered by a separate written license agreement with MobiusOne.org.

### Same-Origin UI Extensions (`PROOF_FOREST_UI_EXTENSION_URL`)

Proof Forest grants **no** additional permissions or exceptions under Section 7 of AGPL-3.0 for client-side UI extension modules loaded into the Proof Forest browser application. A UI extension executing inside the same web application and interacting with Proof Forest's internal extension host API forms part of the combined application when distributed or offered to users over a network, and is therefore expected to comply with `AGPL-3.0-or-later` unless covered by a separate written license agreement with MobiusOne.org.

### Modified Network Deployments (AGPL-3.0 Section 13)

If you modify Proof Forest and offer users remote interaction with your modified version over a computer network, Section 13 of AGPL-3.0 requires you to prominently offer all users of that deployment access to the Corresponding Source of your modified version under `AGPL-3.0-or-later`. Operators running a modified build can set `PROOF_FOREST_SOURCE_URL` (or `-source-url` / `proofforest.WithSourceURL`) so the built-in `Source` link in `/api/status` and the web UI points directly to their published modified source repository.

## 6. Historical Revisions

All prior revisions in this repository's Git commit history are provided under the same licensing terms described above (`AGPL-3.0-or-later` for Proof Forest, and `Apache-2.0` for the Lean 4 sample files under `examples/`).

## 7. Contributions & Inquiries

External contributions to Proof Forest require signing the Proof Forest Contributor License Agreement (detailed in [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`CLA.md`](CLA.md)).

For licensing questions or inquiries regarding alternative licensing arrangements, please contact `licensing@mobiusone.org`.
