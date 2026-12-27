# Security Policy

## Supported Versions

Proof Forest is currently in `v0.x` active development. Security fixes are released on `main` and in the **latest tagged release** only; older pre-1.0 tags do not receive backported patches.

| Version | Supported |
| :--- | :--- |
| Latest release (`v0.x.y`) & `main` | Yes |
| Older `v0.x` releases | No |

---

## Reporting a Vulnerability

**Please do not report security vulnerabilities through public GitHub issues, pull requests, or discussions.**

### Preferred Channel: GitHub Private Vulnerability Reporting

Submit a private report directly through GitHub Security Advisories:

- **Report URL**: `https://github.com/mobiusone-org/proof-forest/security/advisories/new` (or open the repository's **Security** tab and click **Report a vulnerability**).

### Fallback Channel: Email

If you are unable to use GitHub Private Vulnerability Reporting, email **`security@mobiusone.org`** with details of the finding.

---

## What to Include

To help us reproduce and assess the issue quickly, please include:

1. Affected version or commit SHA, deployment topology (Docker Compose, standalone binary, or `proofforest` Go package embedding), and active configuration (`AUTH_MODE`, `PROOF_FOREST_LEAN_MODE`, `PROOF_FOREST_WORKERS`, reverse-proxy setup).
2. Step-by-step reproduction instructions or a minimal proof-of-concept request/payload.
3. Expected security boundary vs. observed behavior and potential impact.

---

## Response Process & Deployment Assumptions

- We aim to acknowledge receipt of vulnerability reports within **5 business days** and coordinate a fix and disclosure timeline with you through the private advisory thread.
- Once a patch is released, we publish a GitHub Security Advisory crediting the reporter (unless you prefer to remain anonymous).

### Documented Security Boundaries

When evaluating potential issues, please note the documented deployment boundaries in [`README.md`](README.md):

- **`AUTH_MODE=none` and `PROOF_FOREST_LEAN_MODE=full` (`PolicyUnrestricted`)** are designed exclusively for trusted local single-user use (or strictly isolated per-actor/authenticated environments behind `PROOF_FOREST_ALLOW_UNRESTRICTED_WORKERS` / `WithEnvironmentPolicy`). Arbitrary Lean 4 metaprogramming or `#eval` execution when explicitly running `full` mode as intended is not a vulnerability.
- **`AUTH_MODE=proxy`** requires that the upstream reverse proxy is the sole network path to port `8420` and strips/overwrites client-supplied identity headers (`X-Forwarded-User`, `X-Forwarded-For`, `X-Forwarded-Proto`), as documented in [`README.md`](README.md).
