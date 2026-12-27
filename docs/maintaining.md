# Maintaining Proof Forest

This guide documents operational procedures for maintainers of `mobiusone-org/proof-forest`, covering branch governance, public compatibility commitments, release tagging, and Contributor License Agreement (CLA) administration.

---

## 1. Branch Governance & Merge Policy

- **Default branch**: `main` is protected by layered GitHub Rulesets:
  1. **Organization ruleset** (`mobiusone-org`): Enforces pull-request merges and blocks branch deletion and force-pushes across protected branches.
  2. **Repository ruleset** (`proof-forest`): Requires CI status checks (`test`, `lean`, `docker`) and, once public, the `license/cla` (CLA assistant) status check to pass before merging.
- **Topic branches**: Use descriptive category prefixes (`feat/...`, `fix/...`, `ci/...`, `docs/...`, `chore/...`). Avoid internal scratch names because branch names and PR metadata are permanently visible in public PR history.
- **Merge strategy**: Pull requests are **squash-merged** into `main` with the pull request title (`Title (#PR)`) and automatic head-branch deletion enabled.
- **Author canonicalization**: [`.mailmap`](../.mailmap) maps GitHub web noreply merge/squash commits to `Atsushi Satoh <mobius@mobiusone.org>` for `git log` and `git shortlog`.

---

## 2. Public Compatibility Commitments

Proof Forest follows [Semantic Versioning](https://semver.org/). While in `v0.x`, minor releases (`v0.Y.0`) may refine public APIs when documented in release notes; patch releases (`v0.Y.Z`) must remain backward-compatible. From `v1.0.0` onward, breaking changes to any of the following surfaces require a major version bump:

1. **Public Go embedding package**: Exported types, interfaces, functions, and options in [`github.com/mobiusone-org/proof-forest/proofforest`](../proofforest/proofforest.go) (`Store`, `ForestCacheStore`, `GitWorkspaceStore`, `Vault`, `Authenticator`, `EnvironmentPolicyFunc`, `StatusDecoratorFunc`, etc.). Packages under `internal/` are private implementation details.
2. **Prover Worker HTTP protocol (`Worker API v1`)**: Request/response schemas and semantics for `GET /healthz`, `GET /v1/info`, `POST /v1/elaborate`, and `POST /v1/mutate` ([`internal/prover/protocol.go`](../internal/prover/protocol.go)).
3. **Workspace layout persistence**: `.proof-forest.json` sidecar files and single-file `/-! @proof-forest ... -/` embedded layout blocks.
4. **CLI flags & environment variables**: Documented flags on `proof-forest` / `lean-worker` and environment variables listed in [`README.md`](../README.md).
5. **UI extension host contract**: Same-origin extension slots (`EXTENSION_SLOTS`), events (`EXTENSION_EVENTS`), and host API in [`web/js/extension.js`](../web/js/extension.js).

---

## 3. Release Procedure

### Immutable Tag Rule

**Never delete, force-push, or move a published `vX.Y.Z` tag.** Once the repository is public, Go's module mirror (`proxy.golang.org`) and checksum database (`sum.golang.org`) permanently record the cryptographic hash of each tagged tree; mutating a tag breaks downstream `go get` builds permanently. Always cut a new version (e.g., `v0.1.1`) to fix an issue in a release.

### Cutting a Release

1. Ensure `main` is clean and all CI jobs (`test`, `lean`, `docker`) are green on the target commit.
2. Review `THIRD_PARTY_NOTICES.md` (added with the release automation workflow) whenever `LEAN_VERSION` or container base images in [`Dockerfile`](../Dockerfile) / [`Dockerfile.lean`](../Dockerfile.lean) have changed.
3. *(Recommended before major workflow changes or initial `v0.1.0`)* Test the release pipeline with an annotated pre-release tag first (e.g., `v0.1.0-rc.1`):
   ```bash
   git checkout main
   git pull --ff-only origin main
   git tag -a v0.1.0-rc.1 -m "Proof Forest v0.1.0-rc.1"
   git push origin v0.1.0-rc.1
   ```
4. Create and push the annotated release tag:
   ```bash
   git checkout main
   git pull --ff-only origin main
   git tag -a v0.1.0 -m "Proof Forest v0.1.0"
   git push origin v0.1.0
   ```
5. Verify the release workflow completes:
   - GitHub Release page created with release notes, multi-platform `proof-forest` binaries, and SHA-256 checksums.
   - Container images pushed to `ghcr.io/mobiusone-org/proof-forest` and `ghcr.io/mobiusone-org/proof-forest-lean-worker`.
   - On the very first push to GitHub Container Registry (GHCR), open **Package settings** for both packages under `mobiusone-org` and confirm **Package visibility** is set to **`Public`**.

---

## 4. CLA Administration (`cla-assistant.io`)

[`CLA.md`](../CLA.md) in the repository root is the canonical source of truth for the Individual CLA.

### Synchronizing `CLA.md` with CLA assistant

1. CLA assistant reads the agreement text from a dedicated GitHub Gist owned by the maintainer account, containing two files:
   - `Proof-Forest-ICLA.md`: Exact copy of [`CLA.md`](../CLA.md).
   - `metadata`: JSON field specification requiring the contributor's full legal name and explicit agreement checkbox:
     ```json
     {
       "name": {
         "title": "Full legal name",
         "type": "string",
         "githubKey": "name",
         "required": true
       },
       "agreement": {
         "title": "I have read and agree to the Proof Forest Individual CLA",
         "type": "boolean",
         "required": true
       }
     }
     ```
2. Add the maintainer account (`118thMobius`) and automated bots (`dependabot[bot]`) to CLA assistant's allowlist/exemption list so maintenance and dependency PRs are not blocked.

### Periodic Signature Backups

When `cla-assistant.io` is first configured, perform a test signature and export the `.csv` file from `https://cla-assistant.io/` to verify the exact columns recorded (confirming that custom metadata such as full legal name, GitHub account, Gist revision, and timestamp are captured as expected). Before every minor/major release (and at least quarterly), export the signed contributor `.csv` list and archive it in private off-repository storage alongside business legal records.

### Updating the CLA Version

- **Important (`cla-assistant.io` re-signing behavior)**: `cla-assistant.io` tracks the exact revision of the linked Gist — **any edit to the linked Gist (even fixing a single typo or changing a contact address) automatically requires all previous signatories to re-sign the CLA on their next pull request**.
- **Keep [`CLA.md`](../CLA.md) and the Gist strictly identical**: Never edit [`CLA.md`](../CLA.md) without updating the linked Gist (or vice versa). Accumulate non-urgent wording or typographical cleanups until a deliberate version bump rather than making ad-hoc edits.
- **Substantive revisions** (e.g., `Version 1.1` or `Version 2.0`): Consult legal counsel, export and archive the current `.csv` signature records beforehand, update [`CLA.md`](../CLA.md) on `main`, and update (or switch to a new versioned) Gist in `cla-assistant.io` so contributors sign the new version.

### Emergency Procedure During `cla-assistant.io` Outages

Because `cla-assistant.io` is an external hosted service, temporary outages can leave the CLA status check pending on pull requests:

1. Check whether the PR author is an exempted maintainer/bot, has already signed the current CLA version (verify against the latest exported CSV backup), or — for an urgent first-time external fix — ask the author to post a comment on the PR stating:
   > `I have read and agree to CLA.md (Version 1.0). Full legal name: <Full Legal Name>`
2. Temporarily remove the CLA assistant status check from the repository's `Require CI status checks` Ruleset (keeping `test`, `lean`, and `docker` active), merge the verified PR, and record the manual acknowledgment in private CLA records.
3. Once `cla-assistant.io` recovers, re-enable the CLA status check in the repository Ruleset (and ask any manually acknowledged new contributor to complete the electronic form before their next PR).
