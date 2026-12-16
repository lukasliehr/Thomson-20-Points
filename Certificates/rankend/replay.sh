#!/usr/bin/env bash
# Exact replay, no numerical search.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
(cd "$here" && sha256sum --quiet -c SHA256SUMS)
python3 -B "$here/generate.py"
"${CXX:-g++}" -std=c++20 -O3 -march=native -shared -fPIC checker.cpp -o rankcheck.so
python3 -B "$here/../slopes/tables.py" polar128 128
python3 -B "$here/verify.py" 48705 "$here/certs/second5.bin" "$here/certs/base5.tree"
python3 -B "$here/verify.py" 48704 "$here/certs/second4.bin" "$here/certs/main4.part" --paired "$here/certs/extra4.tree"
