#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -std=c++20 -O3 ../reductions/ref/bern.cpp -o "$tmp/bern"
"${CXX:-g++}" -std=c++20 -O3 angle.cpp -o "$tmp/angle"
python3 -B verify.py "$tmp/bern" "$tmp/angle" nine.json
python3 -B verify.py "$tmp/bern" "$tmp/angle" eight.json
