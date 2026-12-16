#!/usr/bin/env bash
# These comparisons require the global reductions checked in front.sh. Every check below must succeed.
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
pids=()
names=()
function launch_theorem {
    local group=$1
    shift
    names+=("$group")
    (time "$@") > "$work/$group" 2>&1 &
    pids+=("$!")
}
launch_theorem rank bash rankend/replay.sh
launch_theorem octa python3 -B fan/check.py 48736 octa/Ashort.xz
launch_theorem caps bash force/core.sh
launch_theorem cuts bash move/replay.sh
launch_theorem double python3 -B chamber/checked.py 47496 chamber/h10s.xz
launch_theorem single python3 -B chamber/checked.py 34744 chamber/final.xz base
ok=1
for i in "${!pids[@]}"; do
    if ! wait "${pids[$i]}"; then ok=0; fi
    echo "---- ${names[$i]} ----"
    cat "$work/${names[$i]}"
done
[[ "$ok" == 1 ]]
python3 -B cap/keys.py
echo 'PASS five further hull comparisons'
