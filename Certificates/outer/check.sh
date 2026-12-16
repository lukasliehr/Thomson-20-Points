#!/usr/bin/env bash
# Exact replay of the N20 outer reduction.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
tmpdir=$(mktemp -d "$PWD/.tmp-outer-XXXXXXXX")
trap 'rm -rf -- "$tmpdir"' EXIT
exe="$tmpdir/bern"
"${CXX:-g++}" -std=c++20 -O3 -march=native counts/ref/bern.cpp -o "$exe"
python3 -B geometry.py
(cd separation && python3 -B check.py 20)
python3 -B valence/check_degree.py "$exe" valence/d3_425.json valence/d8_415.json valence/d7_465.json
"${CXX:-g++}" -std=c++20 -DBERN_DEGREE=28 -O3 -march=native counts/ref/bern.cpp -o "${exe}28"
python3 -B cross/verify.py cross/C425.json "${exe}28"
(cd counts && python3 -B check_face.py "$exe")
printf '%s\n' 'PASS outer N20 arithmetic'
