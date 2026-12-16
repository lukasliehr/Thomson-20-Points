#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d)
trap 'rm -rf -- "$w"' EXIT
cd "$w"
xz -dc "$here/accepted.bin.xz" > input.bin
echo '7de70c78847f95a39d465cba49e3164a26481cad885ec4c63c1204318b195f2e  input.bin' | sha256sum -c
"${CXX:-g++}" -std=c++20 -O3 -march=native "$here/tri.cpp" -o tri
"${CXX:-g++}" -std=c++20 -O3 -march=native "$here/match.cpp" -o match
./tri
./match input.bin tri20.bin
