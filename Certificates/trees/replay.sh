#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
"${CXX:-g++}" -std=c++20 -O3 -march=native -shared -fPIC verify.cpp -o "$w/vcheck.so"
if [ "$#" -eq 0 ]; then
    python3 -B ../slopes/tables.py "$w/table" 64
    table="$w/table"
else
    table=$(realpath "$1")
    shift
fi
VLIB="$w/vcheck.so" python3 -B ledger.py "$table" certified "${WORKERS:-8}" "$@"
