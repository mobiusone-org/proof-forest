# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2026 MobiusOne.org and contributors

# Container 2: Isolated Lean 4 InfoTree Kernel Worker (`lean-worker`)
# Multi-stage build with three runtime targets:
#   - `worker-slim`    (default): Precompiled extractor + `Init`/`Std` only (~0.9 GB, proof-only locked)
#   - `worker-full`    (opt-in):  Adds `bin/lean` + `Lean` namespace + `.ir*` (~2.2 GB, isolated full mode)
#   - `worker-mathlib` (opt-in):  Adds precompiled Mathlib4 + dependencies via `lake exe cache get` (isolated full mode)
# Multi-arch (`linux/arm64` & `linux/amd64`), non-root, zero runtime curl/compiler bloat, read-only rootfs ready.

FROM --platform=$BUILDPLATFORM golang:alpine AS go-builder
ARG TARGETOS
ARG TARGETARCH
ARG VERSION=dev
ARG REVISION=""

WORKDIR /src
COPY go.mod ./
COPY internal/ ./internal/
COPY cmd/lean-worker/ ./cmd/lean-worker/

RUN CGO_ENABLED=0 GOOS=${TARGETOS:-linux} GOARCH=${TARGETARCH} go build \
    -ldflags="-s -w -X github.com/mobiusone-org/proof-forest/internal/buildinfo.Version=${VERSION} -X github.com/mobiusone-org/proof-forest/internal/buildinfo.Revision=${REVISION}" \
    -o /out/lean-worker ./cmd/lean-worker

# ─── Shared Toolchain Stage (cached solely by LEAN_VERSION + TARGETARCH) ───
FROM debian:bookworm-slim AS lean-toolchain

ARG LEAN_VERSION=4.37.1
ARG TARGETARCH

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl tar zstd binutils findutils \
    && rm -rf /var/lib/apt/lists/*

RUN set -eux; \
    case "${TARGETARCH}" in \
      arm64|aarch64) LEAN_ARCH="linux_aarch64" ;; \
      amd64|x86_64|"") LEAN_ARCH="linux" ;; \
      *) echo "Unsupported TARGETARCH: ${TARGETARCH}" >&2; exit 1 ;; \
    esac; \
    mkdir -p /opt/lean; \
    curl -fsSL "https://releases.lean-lang.org/lean4/v${LEAN_VERSION}/lean-${LEAN_VERSION}-${LEAN_ARCH}.tar.zst" \
      | tar --zstd -xf - -C /opt/lean --strip-components=1; \
    /opt/lean/bin/lean --version

# ─── Extractor & Standard Library Staging ───
FROM lean-toolchain AS lean-builder

WORKDIR /src
COPY internal/lean/extractor/ProofForestExtractor.lean ./internal/lean/extractor/ProofForestExtractor.lean

# Precompile ProofForestExtractor.lean to a native executable linked against libleanshared.
#   - `/stage-slim`: `Init` + `Std` `.olean*` only (proof-only injects `noncomputable`, so `.ir`/`.ilean` are stripped)
#   - `/stage-full`: additive delta (`bin/lean`, `Lean` namespace, and `Init`/`Std`/`Lean` `.ir*` for bytecode metaprogramming)
RUN set -eux; \
    mkdir -p /stage-slim/opt/lean/bin /stage-slim/opt/lean/lib/lean /stage-full/opt/lean/bin /stage-full/opt/lean/lib/lean; \
    /opt/lean/bin/lean --root=/src --c=/tmp/extractor.c /src/internal/lean/extractor/ProofForestExtractor.lean; \
    /opt/lean/bin/leanc -O3 -o /stage-slim/opt/lean/bin/proof-forest-extractor /tmp/extractor.c \
      -L/opt/lean/lib/lean -lleanshared -Wl,-rpath,/opt/lean/lib/lean -Wl,-rpath,/opt/lean/lib; \
    strip --strip-unneeded /stage-slim/opt/lean/bin/proof-forest-extractor || true; \
    find /opt/lean/lib -maxdepth 1 \( -name '*.so' -o -name '*.so.*' \) \
      ! -name 'libLLVM*' ! -name 'libclang*' ! -name 'libRemarks*' ! -name 'libLTO*' \
      -exec cp -a {} /stage-slim/opt/lean/lib/ \; ; \
    find /opt/lean/lib/lean -maxdepth 1 \( -name '*shared*.so*' \) \
      ! -name 'libLake*' \
      -exec cp -a {} /stage-slim/opt/lean/lib/lean/ \; ; \
    cp -a /opt/lean/lib/lean/Init /opt/lean/lib/lean/Init.olean* \
          /opt/lean/lib/lean/Std /opt/lean/lib/lean/Std.olean* \
          /stage-slim/opt/lean/lib/lean/; \
    find /stage-slim/opt/lean/lib/lean \( -name '*.ilean' -o -name '*.ir' -o -name '*.sig' \) -delete; \
    cp -a /opt/lean/bin/lean /stage-full/opt/lean/bin/lean; \
    find /opt/lean/lib/lean -maxdepth 1 \( -name 'libLake*shared*.so*' \) \
      -exec cp -a {} /stage-full/opt/lean/lib/lean/ \; ; \
    (cd /opt/lean/lib/lean && find Init Std \( -name '*.ir' -o -name '*.ir.sig' \) \
      -exec cp --parents -a {} /stage-full/opt/lean/lib/lean/ \;); \
    for f in /opt/lean/lib/lean/Init.ir* /opt/lean/lib/lean/Std.ir* \
             /opt/lean/lib/lean/Lean.olean* /opt/lean/lib/lean/Lean.ir* \
             /opt/lean/lib/lean/Lake.olean* /opt/lean/lib/lean/Lake.ir*; do \
      if [ -e "${f}" ]; then cp -a "${f}" /stage-full/opt/lean/lib/lean/; fi; \
    done; \
    cp -a /opt/lean/lib/lean/Lean /opt/lean/lib/lean/Lake /stage-full/opt/lean/lib/lean/; \
    find /stage-full/opt/lean/lib/lean -name '*.ilean' -delete; \
    chmod -R a+rX /stage-slim/opt/lean /stage-full/opt/lean

# ─── Optional Mathlib4 Cache Staging (only executed when building `target: worker-mathlib`) ───
# Runs natively on `$BUILDPLATFORM` (`BUILDARCH`) so cross-building `linux/amd64` on Apple Silicon avoids
# QEMU multithreaded `lake exe cache get` futex hangs; Lean 4 `.olean`/`.ir` artifacts are portable across 64-bit LE.
# Copies zero Proof Forest source files so Go/JS/Lean edits never invalidate the Mathlib `.olean` cache layer.
FROM --platform=$BUILDPLATFORM debian:bookworm-slim AS mathlib-builder

ARG LEAN_VERSION=4.37.1
ARG BUILDARCH

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl git tar zstd findutils \
    && rm -rf /var/lib/apt/lists/*

RUN set -eux; \
    arch="${BUILDARCH:-$(uname -m)}"; \
    case "${arch}" in \
      arm64|aarch64) LEAN_ARCH="linux_aarch64" ;; \
      amd64|x86_64) LEAN_ARCH="linux" ;; \
      *) echo "Unsupported BUILDARCH: ${arch}" >&2; exit 1 ;; \
    esac; \
    mkdir -p /opt/lean; \
    curl -fsSL "https://releases.lean-lang.org/lean4/v${LEAN_VERSION}/lean-${LEAN_VERSION}-${LEAN_ARCH}.tar.zst" \
      | tar --zstd -xf - -C /opt/lean --strip-components=1

ENV LEAN_SYSROOT="/opt/lean" \
    PATH="/opt/lean/bin:${PATH}"

ARG MATHLIB_VERSION=""
RUN set -eux; \
    tag="${MATHLIB_VERSION:-v${LEAN_VERSION}}"; \
    git clone --branch "${tag}" --depth 1 https://github.com/leanprover-community/mathlib4.git /src/mathlib4; \
    cd /src/mathlib4; \
    /opt/lean/bin/lake exe cache get; \
    mkdir -p /stage-mathlib/opt/mathlib/lib/lean; \
    raw_path="$(/opt/lean/bin/lake env printenv LEAN_PATH)"; \
    rev_dirs=""; \
    OLD_IFS="${IFS}"; IFS=':'; \
    for d in ${raw_path}; do \
      case "${d}" in \
        ""|/opt/lean*) ;; \
        *) if [ -d "${d}" ]; then rev_dirs="${d} ${rev_dirs}"; fi ;; \
      esac; \
    done; \
    IFS="${OLD_IFS}"; \
    for d in ${rev_dirs}; do \
      (cd "${d}" && find . \( -name '*.olean' -o -name '*.olean.*' -o -name '*.ir' -o -name '*.ir.sig' \) \
        -exec cp --parents -a {} /stage-mathlib/opt/mathlib/lib/lean/ \;); \
    done; \
    chmod -R a+rX /stage-mathlib/opt/mathlib; \
    rm -rf /root/.cache /src/mathlib4 /opt/lean

# ─── Optional Target: `worker-full` (includes `Lean` namespace & `bin/lean` for isolated full mode) ───
FROM debian:bookworm-slim AS worker-full
ARG VERSION=dev
ARG REVISION=""

LABEL org.opencontainers.image.title="Proof Forest Lean 4 Worker (Full)" \
      org.opencontainers.image.source="https://github.com/mobiusone-org/proof-forest" \
      org.opencontainers.image.licenses="AGPL-3.0-or-later" \
      org.opencontainers.image.version="${VERSION}" \
      org.opencontainers.image.revision="${REVISION}"

ARG LEAN_VERSION=4.37.1
RUN useradd -m -u 10001 -s /sbin/nologin leanuser

ENV LEAN_VERSION="${LEAN_VERSION}" \
    LEAN_SYSROOT="/opt/lean" \
    PROOF_FOREST_EXTRACTOR_BIN="/opt/lean/bin/proof-forest-extractor" \
    PROOF_FOREST_LEAN_MODE="full" \
    LEAN_WORKER_PROCS="2" \
    PATH="/opt/lean/bin:${PATH}"

COPY LICENSE /usr/share/licenses/proof-forest/LICENSE
COPY examples/LICENSE /usr/share/licenses/proof-forest/Apache-2.0.txt
COPY THIRD_PARTY_NOTICES.md /usr/share/licenses/proof-forest/THIRD_PARTY_NOTICES.md
COPY --from=lean-builder /stage-slim/opt/lean /opt/lean
COPY --from=lean-builder /stage-full/opt/lean /opt/lean
COPY --from=go-builder /out/lean-worker /usr/local/bin/lean-worker

USER leanuser
WORKDIR /tmp
RUN printf '' | /opt/lean/bin/proof-forest-extractor --mode=proof-only | grep -q '"ready":true'

EXPOSE 8421

ENTRYPOINT ["/usr/local/bin/lean-worker"]
CMD ["-addr", "0.0.0.0:8421"]

# ─── Optional Target: `worker-mathlib` (bundles precompiled Mathlib4 + dependencies in isolated full mode) ───
FROM debian:bookworm-slim AS worker-mathlib
ARG VERSION=dev
ARG REVISION=""

LABEL org.opencontainers.image.title="Proof Forest Lean 4 Worker (Mathlib)" \
      org.opencontainers.image.source="https://github.com/mobiusone-org/proof-forest" \
      org.opencontainers.image.licenses="AGPL-3.0-or-later" \
      org.opencontainers.image.version="${VERSION}" \
      org.opencontainers.image.revision="${REVISION}"

ARG LEAN_VERSION=4.37.1
RUN useradd -m -u 10001 -s /sbin/nologin leanuser

# Memory-saving default (`2560 MiB` limit, fits a `4g` container); raise container memory (e.g. `8g`)
# if you want unprefixed `import Mathlib` private/IR caches kept fully resident without eviction.
ENV LEAN_VERSION="${LEAN_VERSION}" \
    LEAN_SYSROOT="/opt/lean" \
    LEAN_PATH="/opt/mathlib/lib/lean" \
    PROOF_FOREST_EXTRACTOR_BIN="/opt/lean/bin/proof-forest-extractor" \
    PROOF_FOREST_LEAN_MODE="full" \
    PROOF_FOREST_ENV_ID="lean4-${LEAN_VERSION}-mathlib" \
    PROOF_FOREST_ENV_LABEL="Lean ${LEAN_VERSION}" \
    LEAN_WORKER_PROCS="1" \
    LEAN_WORKER_TIMEOUT="55s" \
    LEAN_SUBPROCESS_MAX_RSS_MB="2560" \
    LEAN_SUBPROCESS_RECYCLE_RSS_MB="1792" \
    PATH="/opt/lean/bin:${PATH}"

COPY LICENSE /usr/share/licenses/proof-forest/LICENSE
COPY examples/LICENSE /usr/share/licenses/proof-forest/Apache-2.0.txt
COPY THIRD_PARTY_NOTICES.md /usr/share/licenses/proof-forest/THIRD_PARTY_NOTICES.md
COPY --from=mathlib-builder /stage-mathlib/opt/mathlib /opt/mathlib
COPY --from=lean-builder /stage-slim/opt/lean /opt/lean
COPY --from=lean-builder /stage-full/opt/lean /opt/lean
COPY --from=go-builder /out/lean-worker /usr/local/bin/lean-worker

USER leanuser
WORKDIR /tmp

# Build-time smoke test as non-root `leanuser`: verify permissions, `import Mathlib.Tactic.Ring`, `lemma`, and `ring`
# (`LEAN_NUM_THREADS=1` prevents QEMU user-mode multithreaded futex deadlocks during cross-arch smoke checks)
RUN set -eu; \
    out="$(printf '{"id":1,"module":"Smoke","filename":"Smoke.lean","source":"import Mathlib.Tactic.Ring\\nlemma smoke_ring (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by\\n  ring\\n","stdlibImports":[],"deps":[]}\n' \
      | LEAN_NUM_THREADS=1 /opt/lean/bin/proof-forest-extractor --mode=full)"; \
    printf '%s\n' "${out}" | grep -q '"verdict":"verified"' || { printf '%s\n' "${out}" >&2; exit 1; }

EXPOSE 8421

ENTRYPOINT ["/usr/local/bin/lean-worker"]
CMD ["-addr", "0.0.0.0:8421"]

# ─── Default Target: `worker-slim` (lightweight `Init`+`Std` proof-only worker, full mode disabled) ───
FROM debian:bookworm-slim AS worker-slim
ARG VERSION=dev
ARG REVISION=""

LABEL org.opencontainers.image.title="Proof Forest Lean 4 Worker (Slim)" \
      org.opencontainers.image.source="https://github.com/mobiusone-org/proof-forest" \
      org.opencontainers.image.licenses="AGPL-3.0-or-later" \
      org.opencontainers.image.version="${VERSION}" \
      org.opencontainers.image.revision="${REVISION}"

ARG LEAN_VERSION=4.37.1
RUN useradd -m -u 10001 -s /sbin/nologin leanuser

ENV LEAN_VERSION="${LEAN_VERSION}" \
    LEAN_SYSROOT="/opt/lean" \
    PROOF_FOREST_EXTRACTOR_BIN="/opt/lean/bin/proof-forest-extractor" \
    PROOF_FOREST_WORKER_SLIM="1" \
    PROOF_FOREST_LEAN_MODE="proof-only" \
    LEAN_WORKER_PROCS="2" \
    PATH="/opt/lean/bin:${PATH}"

COPY LICENSE /usr/share/licenses/proof-forest/LICENSE
COPY examples/LICENSE /usr/share/licenses/proof-forest/Apache-2.0.txt
COPY THIRD_PARTY_NOTICES.md /usr/share/licenses/proof-forest/THIRD_PARTY_NOTICES.md
COPY --from=lean-builder /stage-slim/opt/lean /opt/lean
COPY --from=go-builder /out/lean-worker /usr/local/bin/lean-worker

USER leanuser
WORKDIR /tmp
RUN printf '' | /opt/lean/bin/proof-forest-extractor --mode=proof-only | grep -q '"ready":true'

EXPOSE 8421

ENTRYPOINT ["/usr/local/bin/lean-worker"]
CMD ["-addr", "0.0.0.0:8421"]
