#!/bin/bash
# Quick check while editing: verify our own proofs, and test the page tables and
# the queue on this Mac. Takes about a minute.
#
# Always use "-V spinoff-all": it gives every function a solver process of its
# own. Without it, Verus sends many to the same one, and we have seen that call a
# wrong version of `Queue::remove` proved, because of what it had seen before
# (Verus 0.2026.12.20.7c69201 with Z3 4.16.0).
# ./run.sh does the full build, which also re-verifies Verus's library.
cd "$(dirname "$0")"
verus=../tools/verus/verus
mkdir -p target
pids=()
{ $verus --crate-type=lib src/lib.rs --no-cheating --num-threads 4 -V spinoff-all "$@"; } &
pids+=($!)
{ $verus tests/space_host.rs --no-verify --compile -O -o target/space_host >target/space_host.log 2>&1 \
    && target/space_host || { cat target/space_host.log; exit 1; }; } &
pids+=($!)
{ $verus --crate-type=lib ../queue/src/lib.rs --no-cheating -V spinoff-all; } &
pids+=($!)
{ (cd ../queue && PATH="$(rustup run 1.100.1 rustc --print sysroot)/bin:$PATH" \
    cargo test -q --release) >target/queue_test.log 2>&1 \
    && echo "queue test with real threads: passed" \
    || { cat target/queue_test.log; exit 1; }; } &
pids+=($!)
status=0
for p in "${pids[@]}"; do wait "$p" || status=1; done
exit $status
