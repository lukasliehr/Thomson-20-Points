#!/usr/bin/env bash
# Requires the rankend-style cuts on the earlier caps, and force/core.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
python3 -B "$here/../rankend/generate.py"
"${CXX:-g++}" -std=c++20 -O3 -march=native -shared -fPIC checker.cpp -o rankcheck.so
python3 -B "$here/../slopes/tables.py" polar64 64
for j in 34744 47496;do
   python3 -B "$here/../rankend/verify.py" "$j" "$here/../edge3/w$j.bin"
done
python3 -B "$here/tables.py" polar64 64
for j in 34744 47496;do
   python3 -B "$here/cuts.py" "$j" "$here/iter$j.bin"
done
