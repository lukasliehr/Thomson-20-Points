#!/usr/bin/env bash
# The partition assigns each input to one proof. Check the small trees and
# the individual Legendre inequalities, leaving the face groups to their reader.
set -euo pipefail
cd "$(dirname "$0")/.."
base=$PWD
w=$(mktemp -d)
trap 'rm -rf -- "$w"' EXIT
mkdir "$w/trees"
python3 -B cap/split.py "$w"
cp sieve/{pilot.py,table.py,branches.py,verify_trees.py,open*.g6} "$w/"
cxx=${CXX:-g++}
"$cxx" -std=c++20 -O3 -fPIC -shared sieve/legendre.cpp -o "$w/refine.so"
python3 -B sieve/geometry.py
(cd "$w" && python3 -B verify_trees.py)
n=${WORKERS:-8}
case "${N20_ROUTE:-direct}" in
  direct) xz -dc "$base/../Witnesses/individual.bin.xz" > "$w/individual.bin" ;;
  compact)
    "$cxx" -std=c++20 -march=native -O3 -fopenmp -fPIC -shared -DPROPOSE sieve/individual.cpp -o "$w/proposal.so"
    python3 -B sieve/individual.py propose "$w" "$n" ;;
  *) exit 2 ;;
esac
"$cxx" -std=c++20 -O3 -fopenmp -fPIC -shared sieve/individual.cpp -o "$w/individual.so"
python3 -B sieve/individual.py check "$w" "$n"
