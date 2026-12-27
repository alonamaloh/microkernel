#!/bin/bash
# Are random numbers different each time that the machine starts? And does the system refuse
# to make any if it has no seed? Boots the normal system a few times, at once.
#   ./random.sh [hvf|tcg]
cd "$(dirname "$0")"
../user/build.sh && ./make-disk.sh || exit 1
bin=$(rustup run 1.100.1 rustc --print sysroot)/bin
PATH="$bin:$PATH" cargo build -q --target-dir target/normal || exit 1
kernel=target/normal/aarch64-unknown-none-softfloat/debug/kernel
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
wait_for() { # until this is in the file, but not for ever
    for ((i = 0; i < 300; i++)); do
        grep -q "$1" "$2" 2>/dev/null && return
        sleep 0.1
    done
}
boot() { # accelerator, number, then options for QEMU
    log=$work/$2
    { wait_for 'Ctrl-D ends' "$log"; printf 'password 40\rpassword 40\rhello\r'
      wait_for 'was loaded from the disk' "$log"; printf '\004'
    } | CORES=2 tests/limit 40 ./boot.sh "$1" "$kernel" "${@:3}" >"$log" 2>&1
}
boot "${1:-hvf}" 1 & boot "${1:-hvf}" 2 & boot "${1:-hvf}" 3 &
boot "${1:-hvf}" none -machine dtb-randomness=off &
wait
bad=""
different=$(cat "$work"/[123] | tr -d '\r' | grep -E '^[2-9a-zA-Z]{40}$' | sort -u | wc -l)
[ "$different" -eq 6 ] || bad="$different different passwords instead of 6"
[ "$(grep -c 'this machine has no source of random numbers' "$work/none")" = 2 ] ||
    bad="$bad it does not refuse without a seed"
if [ -z "$bad" ]; then echo "random numbers test: passed"
else tail -12 "$work/1" "$work/none" | cut -c1-150; echo "random numbers test: FAILED ($bad)"; exit 1; fi
