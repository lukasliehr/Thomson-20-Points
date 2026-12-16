#!/usr/bin/env bash
# End-to-end replay. Independent sets of implications may be checked concurrently.
set -euo pipefail
cd "$(dirname "$0")/.."
logs=$(mktemp -d)
trap 'rm -rf -- "$logs"' EXIT
(time bash cap/front.sh) > "$logs/first" 2>&1 & first=$!
(time bash cap/tail.sh) > "$logs/last" 2>&1 & last=$!
ok=1
if ! wait "$first"; then ok=0; fi
if ! wait "$last"; then ok=0; fi
cat "$logs/first" "$logs/last"
[[ "$ok" == 1 ]]
python3 -B ../Verification/audit.py .
echo 'PASS Thomson 20 case coverage, local uniqueness and all alternative hulls'
