#!/usr/bin/env bash
# Requires the W25 and W21 order statistics and R8c from tight/base.sh.
set -euo pipefail
cd "$(dirname "$0")"
python3 -B closure.py
