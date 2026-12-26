#!/bin/bash
# Verify, build and boot the kernel. Takes the same arguments as boot.sh.
set -e
cd "$(dirname "$0")"
../user/build.sh
PATH="$PWD/../tools/verus:$PATH" cargo verus build
exec ./boot.sh "$@"
