# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2026 MobiusOne.org and contributors

# Local verification & development shortcuts for Proof Forest
# - 8080 (HTTP,  AUTH_MODE=none)  -> http://127.0.0.1:8080
# - 8443 (HTTPS, AUTH_MODE=proxy) -> https://127.0.0.1:8443 (demo users: prof / alice / bob, password: proof-forest-lab)

PROXY_COMPOSE := deploy/proxy-auth/compose.yaml
MULTI_COMPOSE := compose.multi.yaml
PROXY_MULTI_COMPOSE := deploy/proxy-auth/compose.multi.yaml

VERSION ?= $(shell git describe --tags --exact-match 2>/dev/null || echo dev)
REVISION ?= $(shell git rev-parse HEAD 2>/dev/null || echo "")
ifneq ($(strip $(REVISION)),)
ifneq ($(strip $(shell git status --porcelain 2>/dev/null)),)
REVISION := $(REVISION)-dirty
endif
endif
SOURCE_URL ?=
BUILD_LDFLAGS := -s -w -X github.com/mobiusone-org/proof-forest/internal/buildinfo.Version=$(VERSION) -X github.com/mobiusone-org/proof-forest/internal/buildinfo.Revision=$(REVISION)
ifneq ($(strip $(SOURCE_URL)),)
BUILD_LDFLAGS += -X github.com/mobiusone-org/proof-forest/internal/buildinfo.SourceURL=$(SOURCE_URL)
endif

.PHONY: help build verify-up verify-up-multi verify-down verify-status up up-multi down up-auth up-auth-multi down-auth test

help:
	@echo "Proof Forest local verification targets:"
	@echo "  make build            Build standalone ./proof-forest binary with embedded version & revision"
	@echo "  make verify-up        Build & start BOTH local stacks (http://127.0.0.1:8080 + https://127.0.0.1:8443)"
	@echo "  make verify-up-multi  Build & start BOTH stacks with multi-version, full & Mathlib workers (4.37.1 + 4.36.0 + 4.37.1-full + Mathlib)"
	@echo "  make verify-status    Show container status & /api/status health for 8080 and 8443"
	@echo "  make verify-down      Stop both 8080 (no-auth) and 8443 (proxy-auth) stacks"
	@echo "  make up               Build & start no-auth HTTP stack only (http://127.0.0.1:8080)"
	@echo "  make up-multi         Build & start no-auth HTTP stack with multi-worker catalog"
	@echo "  make up-auth          Build & start Caddy + Authelia HTTPS stack only (https://127.0.0.1:8443)"
	@echo "  make up-auth-multi    Build & start Caddy + Authelia HTTPS stack with multi-worker catalog"
	@echo "  make down             Stop no-auth HTTP stack (8080)"
	@echo "  make down-auth        Stop proxy-auth HTTPS stack (8443)"
	@echo "  make test             Run Go test suite"

verify-up:
	docker compose up -d --build --remove-orphans
	docker compose -f $(PROXY_COMPOSE) up -d --build --force-recreate --remove-orphans
	@echo ""
	@echo "Ready:"
	@echo "  [No-Auth HTTP ] http://127.0.0.1:8080"
	@echo "  [Auth    HTTPS] https://127.0.0.1:8443  (users: prof / alice / bob, password: proof-forest-lab)"

verify-up-multi:
	docker compose -f compose.yaml -f $(MULTI_COMPOSE) up -d --build --remove-orphans
	docker compose -f $(PROXY_COMPOSE) -f $(PROXY_MULTI_COMPOSE) up -d --build --force-recreate --remove-orphans
	@echo ""
	@echo "Ready (Multi-Worker: Lean 4.37.1 Proof-Only + Lean 4.36.0 Proof-Only + Lean 4.37.1 Full + Lean 4.37.1 Mathlib):"
	@echo "  [No-Auth HTTP ] http://127.0.0.1:8080"
	@echo "  [Auth    HTTPS] https://127.0.0.1:8443  (users: prof / alice / bob, password: proof-forest-lab)"

verify-down:
	docker compose down --remove-orphans
	docker compose -f $(PROXY_COMPOSE) down --remove-orphans

verify-status:
	@echo "=== [8080] No-Auth HTTP (compose.yaml) ==="
	@docker compose ps
	@printf "API: " && (curl -fsS http://127.0.0.1:8080/api/status && echo "") || echo "unreachable"
	@echo ""
	@echo "=== [8443] Auth HTTPS ($(PROXY_COMPOSE)) ==="
	@docker compose -f $(PROXY_COMPOSE) ps
	@printf "API: " && (curl -fkSs https://127.0.0.1:8443/api/status && echo "") || echo "unreachable"

up:
	docker compose up -d --build --remove-orphans

up-multi:
	docker compose -f compose.yaml -f $(MULTI_COMPOSE) up -d --build --remove-orphans

down:
	docker compose down --remove-orphans

up-auth:
	docker compose -f $(PROXY_COMPOSE) up -d --build --remove-orphans

up-auth-multi:
	docker compose -f $(PROXY_COMPOSE) -f $(PROXY_MULTI_COMPOSE) up -d --build --remove-orphans

down-auth:
	docker compose -f $(PROXY_COMPOSE) down --remove-orphans

test:
	go test ./...

build:
	CGO_ENABLED=0 go build -ldflags="$(BUILD_LDFLAGS)" -o proof-forest .
