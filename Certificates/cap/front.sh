#!/usr/bin/env bash
# Independent checks can run concurrently. Accept only if every job succeeds.
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
export WORKERS=${WORKERS:-6} MARK_WORKERS=${MARK_WORKERS:-3}
test "$(python3 -B -c 'import sys;print(sys.byteorder, __debug__)')" = 'little True'
cmp local/reference.txt hullbridge/reference.txt
w=$(mktemp -d)
trap 'rm -rf -- "$w"' EXIT
pids=()
names=()
function launch_check {
    local group=$1
    shift
    names+=("$group")
    (time "$@") > "$w/$group" 2>&1 &
    pids+=("$!")
}
function first_checks {
    bash stars7/count.sh && bash polar/replay.sh
}
function catalog_checks {
    bash leaner/census.sh && bash cap/early.sh
}
function face_checks {
    bash faces/replay.sh && bash trees/replay.sh
}
function nominal_checks {
    bash tight/base.sh && bash tight/replay.sh
}
launch_check universal bash cap/geometry.sh
launch_check degree first_checks
launch_check census catalog_checks
launch_check labels face_checks
launch_check nominal nominal_checks
ok=1
for i in "${!pids[@]}"; do
    if ! wait "${pids[$i]}"; then ok=0; fi
    echo "---- ${names[$i]} ----"
    cat "$w/${names[$i]}"
done
[[ "$ok" == 1 ]]
echo 'PASS first stage. Candidate hull settled, five alternative hulls for comparison.'
