# Container 2: Isolated Lean 4 InfoTree Kernel Worker (`lean-worker`)
# Multi-arch support (`linux/arm64` & `linux/amd64`), non-root, read-only rootfs ready.

FROM golang:alpine AS go-builder

WORKDIR /src
COPY go.mod ./
COPY internal/ ./internal/
COPY cmd/lean-worker/ ./cmd/lean-worker/

RUN CGO_ENABLED=0 go build -ldflags="-s -w" -o /out/lean-worker ./cmd/lean-worker

FROM debian:bookworm-slim

ARG LEAN_VERSION=4.36.0
ARG TARGETARCH

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl tar zstd \
    && rm -rf /var/lib/apt/lists/*

# Download official prebuilt Lean 4 release directly into /opt/lean (zero mutable ~/.elan needed)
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

RUN useradd -m -u 10001 -s /sbin/nologin leanuser

ENV PATH="/opt/lean/bin:${PATH}"
COPY --from=go-builder /out/lean-worker /usr/local/bin/lean-worker

USER leanuser
WORKDIR /tmp
EXPOSE 8421

ENTRYPOINT ["/usr/local/bin/lean-worker"]
CMD ["-addr", "0.0.0.0:8421"]
