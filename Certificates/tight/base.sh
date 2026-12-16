#!/usr/bin/env bash
# The only earlier hull certificates used in the shorter proof are W25, W21 and R8c.
set -euo pipefail
cd "$(dirname "$0")/../hullbridge"
python3 -B cover.py
python3 -B check.py R8c.xz 200
python3 -B cardinal.py
