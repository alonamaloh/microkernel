# To be sourced by every script that runs Verus, from any directory. It makes Verus use
# our own Z3 instead of the one that it comes with, which has a bug that can make it
# accept wrong proofs (see solver-bug/). It also gives every function a solver process of
# its own, so that a result does not depend on what was checked before.
#
# Three of the 2059 proofs in Verus's own library do not pass with Z3 5.5.0. They do, like
# all others and our own, with a 4.16.0 in which only that bug is fixed (checked on
# 2026-12-26, for vstd 0.0.0-2026-12-20-0236). So our scripts do not verify it again.
# After changing the version of Verus, that has to be checked anew.
VERUS_Z3_PATH="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/z3/z3"
case "$("$VERUS_Z3_PATH" --version 2>/dev/null)" in
    "Z3 version 5.5.0 "*) ;;
    *) echo "tools/z3 is missing or has another version: run tools/get-z3.sh" >&2; exit 1 ;;
esac
export VERUS_Z3_PATH
export solver="-V no-solver-version-check -V spinoff-all"
