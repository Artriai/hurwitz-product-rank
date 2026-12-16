#!/usr/bin/env bash
# Run from a fresh unpacking. Requires Bash, git, elan/Lake, Python 3.10+.
# No admin access; writes only the project and standard dependency/tool caches.
set -euo pipefail
cd -- "$(dirname -- "$0")"
pin=d13f23b723b8a846827a245b89c10fc7d3f11612
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version | grep -F '4.34.1'
if [[ ! -e mathlib ]]; then
  git init -q mathlib
  git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
  git -C mathlib fetch --depth 1 origin "$pin"
  git -C mathlib checkout --detach "$pin"
fi
[[ "$(git -C mathlib rev-parse HEAD)" == "$pin" ]] || {
  echo 'Wrong mathlib revision. Use a fresh directory.' >&2; exit 1;
}
git -C mathlib diff --quiet HEAD -- || {
  echo 'Tracked mathlib changes; use a fresh directory.' >&2; exit 1;
}
cmp lean-toolchain mathlib/lean-toolchain
mkdir -p .lake mathlib/.lake/packages
if [[ ! -e .lake/packages && ! -L .lake/packages ]]; then
  ln -s ../mathlib/.lake/packages .lake/packages
fi
[[ .lake/packages -ef mathlib/.lake/packages ]] || {
  echo 'Existing .lake/packages does not point to the locked dependencies.' >&2; exit 1;
}
if [[ "${NO_CACHE:-0}" != 1 ]]; then
  (cd mathlib && lake exe cache get)
fi
bash verify.sh
