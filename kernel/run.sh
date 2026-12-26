#!/bin/bash
# Verify, build and boot the kernel. Takes the same arguments as boot.sh.
set -e
cd "$(dirname "$0")"
source ../tools/solver.sh
../user/build.sh
# "focus": verify our code, but not Verus's library again. See ../tools/solver.sh.
PATH="$PWD/../tools/verus:$PATH" cargo verus focus -- $solver
PATH="$(rustup run 1.100.1 rustc --print sysroot)/bin:$PATH" cargo build
exec ./boot.sh "$@"
