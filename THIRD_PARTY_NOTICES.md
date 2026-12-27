# Third-Party Software Notices

Proof Forest's own source code and web assets have **zero third-party Go module or JavaScript/npm runtime dependencies** and are licensed under `AGPL-3.0-or-later` (see [`LICENSE`](LICENSE) and [`LICENSING.md`](LICENSING.md)), with built-in sample `.lean` files under `examples/` licensed under `Apache-2.0` ([`examples/LICENSE`](examples/LICENSE)).

Prebuilt binary archives and container images published by the Proof Forest project incorporate or run atop the following unmodified third-party open-source components under their respective upstream licenses.

---

## 1. Prebuilt Standalone Binaries (`proof-forest`)

- **Go Standard Library & Runtime**
  - Project: <https://go.dev/>
  - Copyright: Copyright (c) 2009 The Go Authors. All rights reserved.
  - License: `BSD-3-Clause` (<https://go.dev/LICENSE>)

---

## 2. Application Container Image (`ghcr.io/mobiusone-org/proof-forest`)

Built from [`Dockerfile`](Dockerfile) on top of **Alpine Linux**:

- **Alpine Linux Base System & Packages** (`musl`, `busybox`, `ca-certificates`, `git`, `openssh-client`, and transitive shared libraries installed via `apk`)
  - Project: <https://alpinelinux.org/>
  - Licenses: Various upstream open-source licenses (`MIT` for `musl`, `GPL-2.0-only` for `busybox` and `git`, `BSD`/`ISC` for `openssh-client`, `MPL-2.0` for Mozilla CA root certificates).
  - Upstream source & package metadata: Available from the official Alpine Linux package repositories (<https://pkgs.alpinelinux.org/>) and installed package database under `/lib/apk/db/` inside the image.

---

## 3. Lean 4 Worker Container Images (`ghcr.io/mobiusone-org/proof-forest-lean-worker`)

Built from [`Dockerfile.lean`](Dockerfile.lean) (`-slim` and `-full` published targets, plus the optional self-built `worker-mathlib` target):

### Lean 4 Toolchain & Standard Library (`Init`, `Std`, `Lean`, `Lake`, `libleanshared`)

- **Lean 4 Theorem Prover**
  - Project: <https://lean-lang.org/> / <https://github.com/leanprover/lean4>
  - Copyright: Copyright (c) 2013 Microsoft Corporation, Lean FRO, LLC, and Lean contributors. All rights reserved.
  - License: **Apache License, Version 2.0** (`Apache-2.0`). A complete copy of the Apache License, Version 2.0 is provided at [`examples/LICENSE`](examples/LICENSE) in this repository and at `/usr/share/licenses/proof-forest/Apache-2.0.txt` inside `proof-forest-lean-worker` container images.
  - Notice: Proof Forest compiles [`internal/lean/extractor/ProofForestExtractor.lean`](internal/lean/extractor/ProofForestExtractor.lean) (`AGPL-3.0-or-later`) against the unmodified upstream Lean 4 release toolchain (`libleanshared` and `.olean`/`.ir` modules) obtained from <https://releases.lean-lang.org/>.

### Runtime Libraries Bundled in Official Lean 4 Binary Releases

Official Lean 4 Linux release archives bundle unmodified runtime shared libraries under `/opt/lean/lib`, including:

- **GNU Multiple Precision Arithmetic Library (`libgmp`)** — `LGPL-3.0-or-later` / `GPL-2.0-or-later` (<https://gmplib.org/>)
- **LLVM `libc++`, `libc++abi`, `libunwind`** — `Apache-2.0 WITH LLVM-exception` (<https://llvm.org/>)
- **`libuv`** — `MIT` (<https://libuv.org/>)

### Debian GNU/Linux Base Image (`debian:bookworm-slim`)

- **Debian GNU/Linux 12 ("bookworm") Runtime Libraries** (`glibc`, `libgcc-s1`, `libstdc++6`, and base system packages)
  - Project: <https://www.debian.org/>
  - Licenses: Various upstream free/open-source licenses (`LGPL-2.1-or-later`, `GPL-3.0-or-later WITH GCC-exception-3.1`, `BSD`, `MIT`, etc.).
  - Per-package copyright and license files are preserved inside every `proof-forest-lean-worker` image under `/usr/share/doc/<package>/copyright`, and unmodified upstream source packages are available from <https://deb.debian.org/debian/> and <https://snapshot.debian.org/>.

### Optional Self-Built Target: `worker-mathlib`

When building the optional `worker-mathlib` target locally (`Dockerfile.lean --target worker-mathlib`), the image additionally includes precompiled `.olean`/`.ir` artifacts from:

- **Mathlib4** and its Lake dependencies (`Batteries`, `Aesop`, `Qq`, `ProofWidgets4`, `Plausible`, `ImportGraph`, `LeanSearchClient`, `Cli`)
  - Project: <https://github.com/leanprover-community/mathlib4>
  - Copyright: Copyright (c) The mathlib4 Community and respective authors.
  - License: **Apache License, Version 2.0** (`Apache-2.0`).
