#!/usr/bin/env bash
# Contact and hull bounds, followed by the nominal hull identification.
set -euo pipefail
cd "$(dirname "$0")/.."
(cd local && python3 -B check.py)
bash outer/check.sh
bash gap/replay.sh
bash reductions/replay.sh
bash valence/replay.sh
python3 -B census/candidate.py
echo 'PASS reference, local comparison, contact and hull bounds'
