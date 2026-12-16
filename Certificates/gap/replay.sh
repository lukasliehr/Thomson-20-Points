#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -std=c++20 -O3 verify.cpp -o "$tmp/verify"
"${CXX:-g++}" -std=c++20 -O3 marked.cpp -o "$tmp/marked"
python3 -B replay.py "$tmp/verify" "$tmp/marked"
