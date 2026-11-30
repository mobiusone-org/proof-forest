# Container 1: Lightweight PRFRST Web & API Server (zero Lean toolchain inside)
FROM golang:alpine AS builder

WORKDIR /src
COPY go.mod ./
COPY main.go ./
COPY cmd/ ./cmd/
COPY internal/ ./internal/
COPY web/ ./web/
COPY examples/ ./examples/

RUN CGO_ENABLED=0 go build -ldflags="-s -w" -o /out/prfrst .

FROM alpine:3.21

RUN adduser -D -u 10001 prfrst \
    && mkdir -p /app/examples /app/workspaces \
    && chown -R prfrst:prfrst /app

WORKDIR /app
ENV PRFRST_WORKSPACES_DIR=/app/workspaces
COPY --from=builder /out/prfrst /usr/local/bin/prfrst
COPY --chown=prfrst:prfrst examples/ /app/examples/

USER prfrst
EXPOSE 8420

ENTRYPOINT ["/usr/local/bin/prfrst"]
CMD ["-addr", "0.0.0.0:8420"]
