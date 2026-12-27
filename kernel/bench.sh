#!/bin/bash
# Measure system calls while there are few or many other programs. Close other programs
# on the Mac first, and look at how the columns grow, not at single numbers.
#   ./bench.sh        up to 1000 programs
#   MEMORY=4G ./bench.sh    up to 8000
cd "$(dirname "$0")"
../user/build.sh || exit 1
bin=$(rustup run 1.100.1 rustc --print sysroot)/bin
PATH="$bin:$PATH" cargo build -q --features bench --target-dir target/bench || exit 1
printf '\004' | tests/limit 100 ./boot.sh hvf \
    target/bench/aarch64-unknown-none-softfloat/debug/kernel 2>&1 |
    sed -n 's/^\[4\] //p; /kernel: [^crMs]/p; /panicked/p'
