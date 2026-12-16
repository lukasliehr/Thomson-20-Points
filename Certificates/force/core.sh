#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
tmp=$(mktemp -d "$PWD/.tmp-XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-g++}" -std=c++20 -O3 -march=native -DBERN_DEGREE=32 ref/bern.cpp -o "$tmp/bern32"
"${CXX:-g++}" -std=c++20 -O3 -march=native gap/verify.cpp -o "$tmp/regular"
"${CXX:-g++}" -std=c++20 -O3 -march=native gap/marked.cpp -o "$tmp/pinned"
python3 -B cap_proof.py cap805.json "$tmp/bern32" 700
(cd gap && python3 -B run.py "$tmp/regular" "$tmp/pinned")
python3 -B geometry.py
