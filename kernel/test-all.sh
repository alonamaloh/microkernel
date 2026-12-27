#!/bin/bash
# Run everything there is: proofs, builds and all tests, with several numbers of cores. This
# works on a copy of the project, so one can go on editing. It takes about 10 minutes, or
# longer with solver seeds. Look for "FAILED" and for "exit" other than 0.
#   ./test-all.sh [SEEDS]     also check the proofs under so many random seeds
#   COPY=folder ./test-all.sh where to put the copy. It stays there, for the next time
cd "$(dirname "$0")/.." || exit 1
copy="${COPY:-${TMPDIR:-/tmp}/microkernel-copy}"
mkdir -p "$copy" &&
    rsync -a --delete --exclude=.git --exclude=kernel/target --exclude=user/target ./ "$copy/" || exit 1
cd "$copy/kernel" || exit 1
mkdir -p target
./run.sh </dev/null >target/run.log 2>&1 &
pid=$!
# Nobody types anything, so the system has to be stopped once the shell is there.
for ((i = 0; i < 900; i++)); do
    grep -aq 'Ctrl-D ends\|^error\|could not compile' target/run.log && break
    kill -0 $pid 2>/dev/null || break
    sleep 1
done
sleep 1; pkill -P $pid; kill $pid 2>/dev/null; wait $pid 2>/dev/null
grep -aq 'Ctrl-D ends' target/run.log ||
    { grep -a -A6 '^error' target/run.log | head -40; echo "FAILED: build or boot"; exit 1; }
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
one hvf 4; one hvf 1; one hvf 8; one tcg 4
MEMORY=4G ./type.sh | last '4 GB'
CORES=20 ./type.sh tcg | last '20 cores'
for accel in hvf tcg; do ./net.sh $accel 2>/dev/null | last $accel; done
./check.sh 2>&1 | grep 'passed\|results\|^error\|FAILED'
[ -z "$1" ] || ./stability.sh "$1" | sort
