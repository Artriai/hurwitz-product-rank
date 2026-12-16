#!/usr/bin/env bash
# Requires mathlib/ and its dependencies; see bootstrap.sh.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p run
lake build 2>&1 | tee run/build.log
lake env lean Audit.lean 2>&1 | tee run/audit.log
lake env lean Expanded.lean > run/expanded.log
python3 check_audit.py run/audit.log | tee run/checks.log
python3 tests/rank_check.py | tee run/verification.log
cmp run/verification.log tests/verification.log
printf '%s\n' 'All checks passed.'
