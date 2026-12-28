#!/bin/bash
# Quick check while editing: verify our own proofs, and test the page tables and
# the queue on this Mac. Takes about a minute.
# ./run.sh also builds the kernel, and boots it.
cd "$(dirname "$0")"
source ../tools/solver.sh
verus=../tools/verus/verus
mkdir -p target
pids=()
{ $verus --crate-type=lib src/lib.rs --no-cheating --num-threads 6 $solver "$@"; } &
pids+=($!)
{ $verus tests/space_host.rs --no-verify --compile -O -o target/space_host >target/space_host.log 2>&1 \
    && target/space_host || { cat target/space_host.log; exit 1; }; } &
pids+=($!)
{ $verus --crate-type=lib ../queue/src/lib.rs --no-cheating $solver; } &
pids+=($!)
{ (cd ../queue && PATH="$(rustup run 1.100.1 rustc --print sysroot)/bin:$PATH" \
    cargo test -q --release) >target/queue_test.log 2>&1 \
    && echo "queue test with real threads: passed" \
    || { cat target/queue_test.log; exit 1; }; } &
pids+=($!)
{ $verus --crate-type=lib ../handles/src/lib.rs --no-cheating $solver; } &
pids+=($!)
{ $verus --crate-type=lib ../files/src/lib.rs --no-cheating --triggers-mode silent $solver; } &
pids+=($!)
{ $verus --crate-type=lib ../random/src/lib.rs --no-cheating $solver; } &
pids+=($!)
{ ./whole.sh "--no-cheating"; } &
pids+=($!)
{ $verus --crate-type=lib ../gate/src/lib.rs --no-cheating --triggers-mode silent $solver; } &
pids+=($!)
{ (cd ../gate && PATH="$(rustup run 1.100.1 rustc --print sysroot)/bin:$PATH" \
    cargo test -q --release) >target/gate_test.log 2>&1 \
    && echo "network rules with real connections and damaged packets: passed" \
    || { cat target/gate_test.log; exit 1; }; } &
pids+=($!)
{ (cd ../random && PATH="$(rustup run 1.100.1 rustc --print sysroot)/bin:$PATH" \
    cargo test -q --release) >target/random_test.log 2>&1 \
    && echo "ChaCha20 test with the examples of RFC 8439: passed" \
    || { cat target/random_test.log; exit 1; }; } &
pids+=($!)
{ (cd ../tls && PATH="$(rustup run 1.100.1 rustc --print sysroot)/bin:$PATH" \
    cargo test -q --release) >target/tls_test.log 2>&1 \
    && echo "encryption test with OpenSSL and attacks: passed" \
    || { cat target/tls_test.log; exit 1; }; } &
pids+=($!)
{ (cd ../files && PATH="$(rustup run 1.100.1 rustc --print sysroot)/bin:$PATH" \
    cargo test -q --release) >target/files_test.log 2>&1 \
    && echo "file system on a simulated disk, with 2100 power failures: passed" \
    || { cat target/files_test.log; exit 1; }; } &
pids+=($!)
{ (cd ../fat && PATH="$(rustup run 1.100.1 rustc --print sysroot)/bin:$PATH" \
    cargo test -q --release) >target/fat_test.log 2>&1 \
    && echo "FAT32 test with a disk from macOS: passed" \
    || { cat target/fat_test.log; exit 1; }; } &
pids+=($!)
{ (cd ../tests/programs && cargo test -q --release) >target/programs_test.log 2>&1 \
    && echo "typing in a line, on a simulated screen: passed" \
    || { cat target/programs_test.log; exit 1; }; } &
pids+=($!)
status=0
for p in "${pids[@]}"; do wait "$p" || status=1; done
exit $status
