#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
tmp=$(mktemp -d "$PWD/.tmp-XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-g++}" -std=c++20 -O3 -march=native -DBERN_DEGREE=32 ref/bern.cpp -o "$tmp/bern32"
python3 -B verify_hull.py V16.json "$tmp/bern32" 380 5
python3 -B queue.py
