#!/bin/bash
# Measure how much several cores get done together, while their programs have nothing to do
# with each other. With perfect scaling, the numbers grow like the number of programs.
#   ./scale.sh        with 4 cores
#   CORES=8 ./scale.sh   on Macs with cores of two kinds, some are then slow ones
cd "$(dirname "$0")"
../user/build.sh || exit 1
bin=$(rustup run 1.100.1 rustc --print sysroot)/bin
PATH="$bin:$PATH" cargo build -q --features scale --target-dir target/scale || exit 1
printf '\004' | tests/limit 100 ./boot.sh hvf \
    target/scale/aarch64-unknown-none-softfloat/debug/kernel 2>&1 |
    sed -n 's/^\[4\] //p; /kernel: [^crMs]/p; /panicked/p'
