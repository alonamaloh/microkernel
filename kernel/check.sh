#!/bin/bash
# Quick check while editing: verify our own proofs, and test the page tables and
# the queue on this Mac. Takes about 20 seconds.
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
{ $verus tests/space_host.rs --no-verify --compile -O -o target/space_host >target/space_host.log 2>&1 \
    && target/space_host || { cat target/space_host.log; exit 1; }; } &
pids+=($!)
{ $verus --crate-type=lib ../queue/src/lib.rs --no-cheating; } &
pids+=($!)
{ (cd ../queue && PATH="$(rustup run 1.100.1 rustc --print sysroot)/bin:$PATH" \
    cargo test -q --release) >target/queue_test.log 2>&1 \
    && echo "queue test with real threads: passed" \
    || { cat target/queue_test.log; exit 1; }; } &
pids+=($!)
status=0
for p in "${pids[@]}"; do wait "$p" || status=1; done
exit $status
