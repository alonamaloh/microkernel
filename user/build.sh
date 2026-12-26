#!/bin/bash
# Build the user programs, and turn each into the plain image that the kernel
# includes: target/images/<program>. The kernel's scripts call this.
set -e
cd "$(dirname "$0")"
root=$(rustup run 1.100.1 rustc --print sysroot)
PATH="$root/bin:$PATH" cargo build -q --release
mkdir -p target/images
for source in src/bin/*.rs; do
    name=$(basename "$source" .rs)
    DYLD_LIBRARY_PATH="$root/lib" \
        "$root/lib/rustlib/aarch64-apple-darwin/bin/rust-objcopy" -O binary \
        "target/aarch64-unknown-none-softfloat/release/$name" "target/images/$name.new"
    # Leave an unchanged image alone, so that the kernel is not rebuilt.
    if cmp -s "target/images/$name.new" "target/images/$name"
    then rm "target/images/$name.new"
    else mv "target/images/$name.new" "target/images/$name"; fi
done
