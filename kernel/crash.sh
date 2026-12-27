#!/bin/bash
# Stop the machine at random moments while programs write files, and then read the disk with our
# program for the Mac. (This is not quite a power failure: the Mac still has what QEMU has written. The
# tests in ../files simulate real ones, thousands of them.)
#   ./crash.sh [times, normally 12]
cd "$(dirname "$0")"
../user/build.sh && ./make-disk.sh || exit 1
bin=$(rustup run 1.100.1 rustc --print sysroot)/bin
PATH="$bin:$PATH" cargo build -q --target-dir target/normal || exit 1
kernel=target/normal/aarch64-unknown-none-softfloat/debug/kernel
tool=../tools/disk/target/release/disk
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp target/disk.img "$work/disk.img"
export DISK=$work/disk.img KEEP=1
wait_for() { for ((k = 0; k < 200; k++)); do grep -q "$1" "$work/log" 2>/dev/null && return; sleep 0.05; done; }
good=0 times=${1:-12}
for ((i = 0; i < times; i++)); do
    : >"$work/log"
    { wait_for 'Ctrl-D ends'; printf 'filebench\rcheck\rfilebench\rcheck\rfilebench\r'; sleep 2
    } | tests/limit 20 ./boot.sh hvf "$kernel" >"$work/log" 2>&1 &
    wait_for 'Ctrl-D ends'
    sleep 0.$((RANDOM % 9))$((RANDOM % 10))
    pkill -9 -f "file=$work/disk.img"
    wait 2>/dev/null
    rm -rf "$work/all"
    if $tool get "$work/disk.img" "" "$work/all" && cmp -s "$work/all/programs/fetch" ../user/target/images/fetch &&
        # A file is there completely, or not at all.
        for f in "$work"/all/data/filebench/*; do case $(stat -f %z "$f") in 5 | 1048576) ;; *) false; break ;; esac; done
    then good=$((good + 1)); fi
done 2>/dev/null
if [ "$good" = "$times" ]; then echo "stopping the machine at random moments: passed"
else echo "stopping the machine at random moments: FAILED ($good of $times)"; exit 1; fi
