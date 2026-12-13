# Local verification & development shortcuts for Proof Forest
# - 8080 (HTTP,  AUTH_MODE=none)  -> http://127.0.0.1:8080
# - 8443 (HTTPS, AUTH_MODE=proxy) -> https://127.0.0.1:8443 (demo users: prof / alice / bob, password: proof-forest-lab)

PROXY_COMPOSE := deploy/proxy-auth/compose.yaml

.PHONY: help verify-up verify-down verify-status up down up-auth down-auth test

help:
	@echo "Proof Forest local verification targets:"
	@echo "  make verify-up      Build & start BOTH local stacks (http://127.0.0.1:8080 + https://127.0.0.1:8443)"
	@echo "  make verify-status  Show container status & /api/status health for 8080 and 8443"
	@echo "  make verify-down    Stop both 8080 (no-auth) and 8443 (proxy-auth) stacks"
	@echo "  make up             Build & start no-auth HTTP stack only (http://127.0.0.1:8080)"
	@echo "  make up-auth        Build & start Caddy + Authelia HTTPS stack only (https://127.0.0.1:8443)"
	@echo "  make down           Stop no-auth HTTP stack (8080)"
	@echo "  make down-auth      Stop proxy-auth HTTPS stack (8443)"
	@echo "  make test           Run Go test suite"

verify-up:
	docker compose up -d --build
	docker compose -f $(PROXY_COMPOSE) up -d --build
	@echo ""
	@echo "Ready:"
	@echo "  [No-Auth HTTP ] http://127.0.0.1:8080"
	@echo "  [Auth    HTTPS] https://127.0.0.1:8443  (users: prof / alice / bob, password: proof-forest-lab)"

verify-down:
	docker compose down
	docker compose -f $(PROXY_COMPOSE) down

verify-status:
	@echo "=== [8080] No-Auth HTTP (compose.yaml) ==="
	@docker compose ps
	@printf "API: " && (curl -fsS http://127.0.0.1:8080/api/status && echo "") || echo "unreachable"
	@echo ""
	@echo "=== [8443] Auth HTTPS ($(PROXY_COMPOSE)) ==="
	@docker compose -f $(PROXY_COMPOSE) ps
	@printf "API: " && (curl -fkSs https://127.0.0.1:8443/api/status && echo "") || echo "unreachable"

up:
	docker compose up -d --build

down:
	docker compose down

up-auth:
	docker compose -f $(PROXY_COMPOSE) up -d --build

down-auth:
	docker compose -f $(PROXY_COMPOSE) down

test:
	go test ./...
