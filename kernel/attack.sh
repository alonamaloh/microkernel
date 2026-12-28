#!/bin/bash
# Boot the kernel once per hostile program in ../user/src/hostile.s, and check that
# attacks are stopped and promises kept. Takes about 15 seconds.
#   ./attack.sh        on the Mac's own cores (hvf)
#   ./attack.sh tcg    emulated
#   ./attack.sh hvf 20 run every test 20 times: concurrency bugs are rare
#   CORES=8 ./attack.sh    with 8 cores, not 4
# This tests the unverified parts, so it skips the proofs: use ./check.sh too.
cd "$(dirname "$0")"
../user/build.sh || exit 1
bin=$(rustup run 1.100.1 rustc --print sysroot)/bin
PATH="$bin:$PATH" cargo build -q --features hostile --target-dir target/hostile || exit 1

export accel="${1:-hvf}" times="${2:-1}" kernel=target/hostile/aarch64-unknown-none-softfloat/debug/kernel
run() {
    for ((i = 0; i < times; i++)); do run_once "$@" || return; done
    echo "ok      $1 $2: $3"
}
run_once() {
    kind=$1 number=$2 name=$3
    output=$(tests/limit 30 ./boot.sh "$accel" "$kernel" \
        -device loader,addr=0x49000000,data="$number",data-len=8 <<<$'\004' 2>&1)
    ok=no
    # Two threads must have been stopped: the hostile one and the busy one. The
    # two tests about lending also give a page to the victim. It must lose that in test 30.
    stopped=2
    case $number in 30 | 31) stopped=3 ;; esac
    [ "$number" = 30 ] && ! grep -q 'illegal access to 0x40000000' <<<"$output" && stopped=never
    # Test 33 starts a thread that has nothing to execute, and stops it. If that thread is
    # faster, then the kernel has to stop it for what it does.
    [ "$number" = 33 ] && grep -q 'illegal access to 0x40000000 (at 0x40000000,' <<<"$output" && stopped=3
    if [ "$(grep -c 'stops its thread' <<<"$output")" = $stopped ] && grep -q 'powering off' <<<"$output"; then
        case $kind in
            attack) grep -q 'test:' <<<"$output" || ok=yes ;;
            promise) grep -q 'test: passed' <<<"$output" && ok=yes ;;
        esac
        # The 20000 calls involve two programs, so at least two cores should be busy.
        if [ "$number" = 18 ] && [ "${CORES:-4}" != 1 ] &&
            ! grep -qE 'so many times:.* [0-9]{4,}.* [0-9]{4,}' <<<"$output"
        then ok=no; fi
    fi
    [ $ok = yes ] || { printf 'FAILED  %s %s: %s\n%s\n' "$kind" "$number" "$name" "$output"; return 1; }
}
export -f run run_once
xargs -P 3 -L 1 bash -c 'run "$@" || exit 1' _ <<'TESTS' && echo "all hostile tests passed"
attack 1 "read kernel memory"
attack 2 "write its own code"
attack 3 "use the serial port directly"
attack 4 "jump into the kernel"
attack 5 "replace the exception table"
attack 6 "turn off the MMU"
attack 7 "call the firmware"
attack 9 "use a physical address"
attack 10 "return to user mode as the kernel"
attack 11 "disable the timer"
attack 12 "mask interrupts"
attack 13 "read the clock"
attack 21 "execute its own data"
attack 22 "write its own constants"
attack 23 "overflow its stack"
attack 26 "write to a page shared only for reading"
attack 27 "execute a page it mapped"
attack 28 "use a page it did not map"
promise 8 "floating-point registers survive system calls"
promise 24 "floating-point registers survive interrupts"
promise 14 "registers survive system calls"
promise 15 "registers survive interrupts"
promise 16 "result codes are right"
promise 17 "yield works"
promise 18 "20000 calls get the right reply, using several cores"
promise 19 "calls need both capabilities"
promise 25 "passing a capability needs permission"
promise 29 "mapping pages works, and needs permission"
promise 30 "taking back a page works at once, on all cores"
promise 31 "a page that was moved is gone"
promise 32 "signals are remembered"
promise 33 "controlling a thread needs permission"
promise 34 "dividing memory works"
promise 35 "nobody can fill the slot where a server gets the right to answer"
promise 20 "acknowledging a device needs a capability"
TESTS
