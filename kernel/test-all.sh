#!/bin/bash
# Run everything there is: proofs, builds and all tests, with several numbers of cores. This
# works on a copy of the project, so one can go on editing. It takes some minutes, or
# longer with solver seeds. Look for "FAILED" and for "exit" other than 0.
#   ./test-all.sh [SEEDS]     also check the proofs under so many random seeds
#   COPY=folder ./test-all.sh where to put the copy. It stays there, for the next time
cd "$(dirname "$0")/.." || exit 1
copy="${COPY:-${TMPDIR:-/tmp}/microkernel-copy}"
mkdir -p "$copy" &&
    rsync -a --delete --exclude=.git --exclude=kernel/target --exclude=user/target ./ "$copy/" || exit 1
cd "$copy/kernel" || exit 1
mkdir -p target
# (QEMU's own messages go elsewhere: they can come in the middle of a line that we look for.)
./run.sh </dev/null >target/run.log 2>target/run.err &
pid=$!
# Nobody types anything, so the system has to be stopped once the shell is there.
for ((i = 0; i < 900; i++)); do
    grep -aq 'Ctrl-D ends' target/run.log && break
    grep -aq '^error\|could not compile' target/run.log target/run.err && break
    kill -0 $pid 2>/dev/null || break
    sleep 1
done
sleep 1; pkill -P $pid; kill $pid 2>/dev/null; wait $pid 2>/dev/null
grep -aq 'Ctrl-D ends' target/run.log ||
    { cat target/run.log target/run.err | grep -a -A6 '^error' | head -40; echo "FAILED: build or boot"; exit 1; }
echo 'built and booted'
last() { # the last line, with this before it
    line=$(tail -1)
    echo "$1: ${line:-FAILED: no answer}"
}
one() { # accelerator, cores
    CORES=$2 ./attack.sh "$1" >"target/attack_$1_$2.log" 2>&1
    echo "hostile tests, $1, $2 cores: exit $?, $(grep -c '^ok' "target/attack_$1_$2.log") ok"
    CORES=$2 ./type.sh "$1" | last "$1, $2 cores"
}
# Build everything first, so that nothing changes while the tests run. Those with emulated
# cores can run next to those with real ones: the Mac has enough cores for both.
bin=$(rustup run 1.100.1 rustc --print sysroot)/bin
../user/build.sh && ./make-disk.sh || { echo "FAILED: build"; exit 1; }
for feature in demo hostile; do
    PATH="$bin:$PATH" cargo build -q --features $feature --target-dir target/$feature ||
        { echo "FAILED: build of $feature"; exit 1; }
done
PATH="$bin:$PATH" cargo build -q --target-dir target/normal || { echo "FAILED: build"; exit 1; }
{ one tcg 4; ./net.sh tcg 2>/dev/null | last tcg; ./random.sh tcg | last tcg; } &
one hvf 4; one hvf 1; one hvf 8
./net.sh hvf 2>/dev/null | last hvf
./random.sh hvf | last hvf
./crash.sh 2>/dev/null | last hvf
wait
# These need a lot of memory, or cores.
MEMORY=4G ./type.sh | last '4 GB'
CORES=20 ./type.sh tcg | last '20 cores'
./fail.sh 2>/dev/null | last hvf
./fail.sh tcg 2>/dev/null | last tcg
./check.sh 2>&1 | grep 'passed\|results\|^error\|FAILED'
[ -z "$1" ] || ./stability.sh "$1" | sort
