# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2026 MobiusOne.org and contributors

# Container 1: Lightweight Proof Forest Web & API Server (zero Lean toolchain inside)
FROM --platform=$BUILDPLATFORM golang:alpine AS builder
ARG TARGETOS
ARG TARGETARCH
ARG VERSION=dev
ARG REVISION=""
ARG SOURCE_URL=""

WORKDIR /src
COPY go.mod ./
COPY main.go ./
COPY internal/ ./internal/
COPY web/ ./web/
COPY examples/ ./examples/

RUN CGO_ENABLED=0 GOOS=${TARGETOS:-linux} GOARCH=${TARGETARCH} go build \
    -ldflags="-s -w -X github.com/mobiusone-org/proof-forest/internal/buildinfo.Version=${VERSION} -X github.com/mobiusone-org/proof-forest/internal/buildinfo.Revision=${REVISION} -X github.com/mobiusone-org/proof-forest/internal/buildinfo.SourceURL=${SOURCE_URL}" \
    -o /out/proof-forest .

FROM alpine:3.25
ARG VERSION=dev
ARG REVISION=""

LABEL org.opencontainers.image.title="Proof Forest" \
      org.opencontainers.image.description="Interactive formal derivation whiteboard & API server for Lean 4" \
      org.opencontainers.image.source="https://github.com/mobiusone-org/proof-forest" \
      org.opencontainers.image.licenses="AGPL-3.0-or-later" \
      org.opencontainers.image.version="${VERSION}" \
      org.opencontainers.image.revision="${REVISION}"

RUN apk add --no-cache git openssh-client ca-certificates \
    && adduser -D -u 10001 proofforest \
    && mkdir -p /app/workspaces \
    && chown -R proofforest:proofforest /app

WORKDIR /app
ENV PROOF_FOREST_WORKSPACES_DIR=/app/workspaces
COPY LICENSE /usr/share/licenses/proof-forest/LICENSE
COPY THIRD_PARTY_NOTICES.md /usr/share/licenses/proof-forest/THIRD_PARTY_NOTICES.md
COPY --from=builder /out/proof-forest /usr/local/bin/proof-forest

USER proofforest
EXPOSE 8420

ENTRYPOINT ["/usr/local/bin/proof-forest"]
CMD ["-addr", "0.0.0.0:8420"]
