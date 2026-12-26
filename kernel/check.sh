#!/bin/bash
# Quick check while editing: verify the kernel's own proofs, and run the
# page-table test on this Mac. Takes a few seconds.
# ./run.sh does the full build, which also re-verifies Verus's library.
cd "$(dirname "$0")"
verus=../tools/verus/verus
mkdir -p target
pids=()
{ $verus --crate-type=lib src/lib.rs --no-cheating --num-threads 4 "$@"; } &
pids+=($!)
{ $verus tests/paging_host.rs --no-verify --compile -o target/paging_host >target/paging_host.log 2>&1 \
    && target/paging_host || { cat target/paging_host.log; exit 1; }; } &
pids+=($!)
status=0
for p in "${pids[@]}"; do wait "$p" || status=1; done
exit $status
