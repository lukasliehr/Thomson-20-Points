#!/usr/bin/env bash
# Produce the missing bulk witnesses and pass them to a separate program without solver code.
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
n=${WORKERS:-6}
cd "$base"
python3 -B stars7/queue.py "$tmp/first.g6"
cmp "$tmp/first.g6" faces/V5.g6
for stage in faces slopes;do
    mkdir "$tmp/$stage"
    cp "$stage"/*.cpp "$stage"/campaign.sh "$tmp/$stage/"
done
for stage in faces slopes; do
    cd "$tmp/$stage"
    bash campaign.sh
    if [[ $stage == faces ]];then
        g="$base/faces/V5.g6"
        "${CXX:-g++}" -std=c++20 -O3 -march=native -fopenmp "$base/faces/reader.cpp" -o reader
    else
        g="$base/faces/V5open.g6"
        "${CXX:-g++}" -std=c++20 -O3 -march=native -fopenmp -DPRICED "$base/faces/reader.cpp" -o reader
    fi
    python3 -B "$base/$stage/tables.py" table 64
    python3 -B "$base/minimal/rebuild.py" "$stage" prep
    ./cascade table active.g6 trial.bin extra.g6 "$n" 0 64 1
    python3 -B "$base/minimal/rebuild.py" "$stage" "${1:-load}"
    ./reader table "$g" rebuilt.bin open.g6 "$n"
    cmp open.g6 "$base/$stage/V5open.g6"
    cd "$base"
done
