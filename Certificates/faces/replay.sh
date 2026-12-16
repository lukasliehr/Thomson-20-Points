#!/usr/bin/env bash
# Both global passes read the same initial list and the second consumes the first's complement.
set -euo pipefail
cd "$(dirname "$0")"
if [[ ${N20_ROUTE:-direct} == compact ]]; then
    exec bash ../minimal/rebuild.sh
fi
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
n=${WORKERS:-8}
cxx=${CXX:-g++}
python3 -B ../stars7/queue.py "$w/first.g6"
cmp V5.g6 "$w/first.g6"
"$cxx" -std=c++20 -O3 -march=native -fopenmp reader.cpp -o "$w/plain"
"$cxx" -std=c++20 -O3 -march=native -fopenmp -DPRICED reader.cpp -o "$w/priced"
python3 -B tables.py "$w/base" 64
xz -dc ../../Witnesses/faces.bin.xz > "$w/A.bin"
"$w/plain" "$w/base" "$w/first.g6" "$w/A.bin" "$w/a.g6" "$n"
cmp "$w/a.g6" V5open.g6
python3 -B ../slopes/tables.py "$w/polar" 64
xz -dc ../../Witnesses/slopes.bin.xz > "$w/B.bin"
"$w/priced" "$w/polar" "$w/a.g6" "$w/B.bin" "$w/b.g6" "$n"
cmp "$w/b.g6" ../slopes/V5open.g6
