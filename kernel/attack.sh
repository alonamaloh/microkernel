#!/bin/bash
# Boot the kernel once per hostile program in tests/hostile.s, and check that
# attacks are stopped and promises kept. Takes about 15 seconds.
#   ./attack.sh        on the Mac's own cores (hvf)
#   ./attack.sh tcg    emulated
# This tests the unverified parts, so it skips the proofs: use ./check.sh too.
cd "$(dirname "$0")"
bin=$(rustup run 1.100.1 rustc --print sysroot)/bin
PATH="$bin:$PATH" cargo build -q --features hostile --target-dir target/hostile || exit 1

export accel="${1:-hvf}" kernel=target/hostile/aarch64-unknown-none-softfloat/debug/kernel
run() {
    kind=$1 number=$2 name=$3
    output=$(perl -e 'alarm 40; exec @ARGV' ./boot.sh "$accel" "$kernel" \
        -device loader,addr=0x49000000,data="$number",data-len=8 </dev/null 2>&1)
    ok=no
    if grep -q 'stopping thread 0' <<<"$output" && grep -q 'powering off' <<<"$output"; then
        case $kind in
            attack) grep -q 'test:' <<<"$output" || ok=yes ;;
            promise) grep -q 'test: passed' <<<"$output" && ok=yes ;;
        esac
    fi
    if [ $ok = yes ]; then echo "ok      $kind $number: $name"
    else printf 'FAILED  %s %s: %s\n%s\n' "$kind" "$number" "$name" "$output"; exit 1; fi
}
export -f run
xargs -P 3 -L 1 bash -c 'run "$@"' _ <<'TESTS' && echo "all hostile tests passed"
attack 1 "read kernel memory"
attack 2 "write its own code"
attack 3 "use the serial port directly"
attack 4 "jump into the kernel"
attack 5 "replace the exception table"
attack 6 "turn off the MMU"
attack 7 "call the firmware"
attack 8 "use floating point"
attack 9 "use a physical address"
attack 10 "return to user mode as the kernel"
attack 11 "disable the timer"
attack 12 "mask interrupts"
attack 13 "read the clock"
promise 14 "registers survive system calls"
promise 15 "registers survive interrupts"
promise 16 "result codes are right"
promise 17 "yield works"
promise 18 "20000 calls get the right reply"
promise 19 "calls need both capabilities"
TESTS
