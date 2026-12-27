#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2026 MobiusOne.org and contributors

set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${repo_root}"

COPYRIGHT_TEXT="Copyright (C) 2026 MobiusOne.org and contributors"
AGPL_SPDX="SPDX-License-Identifier: AGPL-3.0-or-later"
APACHE_SPDX="SPDX-License-Identifier: Apache-2.0"

failures=0
checked=0

check_lines() {
  local file="$1"
  local line_a="$2"
  local line_b="$3"
  local head_content
  head_content="$(head -n 5 "${file}")"
  if [[ "${head_content}" != *"${line_a}"* ]] || [[ "${head_content}" != *"${line_b}"* ]]; then
    echo "MISSING OR INVALID HEADER: ${file}" >&2
    echo "  Expected:" >&2
    echo "    ${line_a}" >&2
    echo "    ${line_b}" >&2
    failures=$((failures + 1))
  fi
  checked=$((checked + 1))
}

while IFS= read -r file; do
  [[ -z "${file}" ]] && continue

  case "${file}" in
    LICENSE|examples/LICENSE|go.mod|go.sum|.gitignore|.dockerignore|.mailmap)
      continue
      ;;
    *.md|*.png|*.jpg|*.jpeg|*.gif|*.webp|*.ico|*.svg|*.json)
      continue
      ;;
    *.yml|*.yaml|*.sh|Dockerfile|Dockerfile.*|Makefile|*/Caddyfile|Caddyfile)
      check_lines "${file}" "# ${AGPL_SPDX}" "# ${COPYRIGHT_TEXT}"
      ;;
    examples/*.lean)
      check_lines "${file}" "-- ${APACHE_SPDX}" "-- ${COPYRIGHT_TEXT}"
      ;;
    *.lean)
      check_lines "${file}" "-- ${AGPL_SPDX}" "-- ${COPYRIGHT_TEXT}"
      ;;
    *.go|*.js|*.mjs)
      check_lines "${file}" "// ${AGPL_SPDX}" "// ${COPYRIGHT_TEXT}"
      ;;
    *.css)
      check_lines "${file}" "/* ${AGPL_SPDX} */" "/* ${COPYRIGHT_TEXT} */"
      ;;
    *.html)
      if [[ "$(head -n 1 "${file}" | tr '[:upper:]' '[:lower:]')" != "<!doctype html>"* ]]; then
        echo "HTML MISSING DOCTYPE ON LINE 1: ${file}" >&2
        failures=$((failures + 1))
      fi
      check_lines "${file}" "<!-- ${AGPL_SPDX} -->" "<!-- ${COPYRIGHT_TEXT} -->"
      ;;
    *)
      echo "UNCLASSIFIED TRACKED FILE (update scripts/check-license-headers.sh): ${file}" >&2
      failures=$((failures + 1))
      ;;
  esac
done < <(git ls-files --cached --others --exclude-standard)

if (( failures > 0 )); then
  echo "License header check failed (${failures} problem(s))." >&2
  exit 1
fi

echo "License header check passed (${checked} files verified)."
