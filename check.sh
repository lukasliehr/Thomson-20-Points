#!/usr/bin/env bash
# The top-level entry point always verifies the relevant file hashes.
set -euo pipefail
cd "$(dirname "$0")"
usage() {
    echo 'Usage: bash check.sh [--direct | --compact | --local | --audit]'
}
if (( $# > 1 )); then usage >&2; exit 2; fi
case "${1:---direct}" in
    --direct)  export N20_ROUTE=direct ;;
    --compact) export N20_ROUTE=compact ;;
    --local)   export N20_ROUTE=local ;;
    --audit)   export N20_ROUTE=audit ;;
    -h|--help) usage; exit 0 ;;
    *) usage >&2; exit 2 ;;
esac
export WORKERS=${WORKERS:-8} MARK_WORKERS=${MARK_WORKERS:-3}
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B - <<'PY'
import os,sys
if not __debug__ or sys.byteorder!='little':
    raise SystemExit('Use little-endian Python with assertions enabled.')
for name,limit in [('WORKERS',64), ('MARK_WORKERS',12)]:
    if not 1<=int(os.environ[name])<=limit:
        raise SystemExit(f'Set {name} between 1 and {limit}.')
PY
sha256sum --quiet -c Certificates/SHA256SUMS
echo 'PASS certificate checksums'
case "$N20_ROUTE" in
    local) (cd Certificates/local && python3 -B check.py); exit 0 ;;
    audit) python3 -B Verification/audit.py Certificates; exit 0 ;;
    direct) sha256sum --quiet -c Witnesses/SHA256SUMS; echo 'PASS stored witness checksums' ;;
esac
echo "Checking all N=20 proof obligations ($N20_ROUTE). Output is grouped by stage."
bash Certificates/cap/combined.sh
echo 'PASS all N=20 finite proof obligations. See AnalyticArguments/PROOF.md.'
