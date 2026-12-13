# Container 2: Isolated Lean 4 InfoTree Kernel Worker (`lean-worker`)
# Multi-stage build with two runtime targets:
#   - `worker-slim` (default): Precompiled extractor + `Init`/`Std` only (~0.9 GB, proof-only locked)
#   - `worker-full` (opt-in):  Adds `bin/lean` + `Lean` namespace (~2.1 GB, local single-user full mode)
# Multi-arch (`linux/arm64` & `linux/amd64`), non-root, zero runtime curl/compiler bloat, read-only rootfs ready.

FROM --platform=$BUILDPLATFORM golang:alpine AS go-builder
ARG TARGETOS
ARG TARGETARCH

WORKDIR /src
COPY go.mod ./
COPY internal/ ./internal/
COPY cmd/lean-worker/ ./cmd/lean-worker/

RUN CGO_ENABLED=0 GOOS=${TARGETOS:-linux} GOARCH=${TARGETARCH} go build -ldflags="-s -w" -o /out/lean-worker ./cmd/lean-worker

FROM debian:bookworm-slim AS lean-builder

ARG LEAN_VERSION=4.36.0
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

WORKDIR /src
COPY internal/lean/extractor/ProofForestExtractor.lean ./internal/lean/extractor/ProofForestExtractor.lean

# Precompile ProofForestExtractor.lean to a native executable linked against libleanshared
# and stage clean slim (`Init` + `Std`) and full (`+ Lean`) runtime trees without .ilean/.ir/.a/LLVM bloat.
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
    cp -a /opt/lean/lib/lean/Lean /opt/lean/lib/lean/Lean.olean* /stage-full/opt/lean/lib/lean/; \
    find /stage-full/opt/lean/lib/lean \( -name '*.ilean' -o -name '*.ir' -o -name '*.sig' \) -delete

# ─── Optional Target: `worker-full` (includes `Lean` namespace & `bin/lean` for single-user full mode) ───
FROM debian:bookworm-slim AS worker-full

ARG LEAN_VERSION=4.36.0
RUN useradd -m -u 10001 -s /sbin/nologin leanuser

ENV LEAN_VERSION="${LEAN_VERSION}" \
    LEAN_SYSROOT="/opt/lean" \
    PROOF_FOREST_EXTRACTOR_BIN="/opt/lean/bin/proof-forest-extractor" \
    PATH="/opt/lean/bin:${PATH}"

COPY --from=lean-builder /stage-slim/opt/lean /opt/lean
COPY --from=lean-builder /stage-full/opt/lean /opt/lean
COPY --from=go-builder /out/lean-worker /usr/local/bin/lean-worker

RUN printf '' | /opt/lean/bin/proof-forest-extractor --mode=proof-only | grep -q '"ready":true'

USER leanuser
WORKDIR /tmp
EXPOSE 8421

ENTRYPOINT ["/usr/local/bin/lean-worker"]
CMD ["-addr", "0.0.0.0:8421"]

# ─── Default Target: `worker-slim` (lightweight `Init`+`Std` proof-only worker, full mode disabled) ───
FROM debian:bookworm-slim AS worker-slim

ARG LEAN_VERSION=4.36.0
RUN useradd -m -u 10001 -s /sbin/nologin leanuser

ENV LEAN_VERSION="${LEAN_VERSION}" \
    LEAN_SYSROOT="/opt/lean" \
    PROOF_FOREST_EXTRACTOR_BIN="/opt/lean/bin/proof-forest-extractor" \
    PROOF_FOREST_WORKER_SLIM="1" \
    PROOF_FOREST_LEAN_MODE="proof-only" \
    PATH="/opt/lean/bin:${PATH}"

COPY --from=lean-builder /stage-slim/opt/lean /opt/lean
COPY --from=go-builder /out/lean-worker /usr/local/bin/lean-worker

RUN printf '' | /opt/lean/bin/proof-forest-extractor --mode=proof-only | grep -q '"ready":true'

USER leanuser
WORKDIR /tmp
EXPOSE 8421

ENTRYPOINT ["/usr/local/bin/lean-worker"]
CMD ["-addr", "0.0.0.0:8421"]
