#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"${CXX:-g++}" -std=c++20 -O3 ref/bern.cpp -o "$work/bern"
"${PYTHON:-python3}" -B verify.py "$work/bern" five.json two.json
"${PYTHON:-python3}" -B geometry.py
