#!/bin/bash
# Build the user programs, and turn each into the plain image that the kernel
# includes: target/images/<program>. The kernel's scripts call this, perhaps several at once.
set -e
cd "$(dirname "$0")"
root=$(rustup run 1.100.1 rustc --print sysroot)
PATH="$root/bin:$PATH"
mkdir -p target/images
# For the parts of the library `ring` that are not in Rust: see there. The Mac's own `ar` silently
# leaves out everything that is for other systems.
export AR_aarch64_unknown_none="$root/lib/rustlib/aarch64-apple-darwin/bin/llvm-ar"
export DYLD_LIBRARY_PATH="$root/lib"
[ -x "$AR_aarch64_unknown_none" ] || rustup component add llvm-tools --toolchain 1.100.1
export CFLAGS_aarch64_unknown_none="-ffreestanding -I$PWD/../tls/include"
make_image() { # from this folder, the program with this name
    "$root/lib/rustlib/aarch64-apple-darwin/bin/rust-objcopy" -O binary \
        "$1/aarch64-unknown-none/release/$2" "target/images/$2.new.$$"
    # Leave an unchanged image alone, so that the kernel is not rebuilt.
    if cmp -s "target/images/$2.new.$$" "target/images/$2"
    then rm "target/images/$2.new.$$"
    else mv "target/images/$2.new.$$" "target/images/$2"; fi
}
# Programs that others start go first: their parents include them.
children="child sieve giant echo load hello primes guess check fetch serve password date filebench greedy edit save find fill stack"
for name in $children; do
    RUSTFLAGS="-C link-arg=-Tchild.ld" \
        cargo build -q --release --bin "$name" --target-dir target/children
    make_image target/children "$name"
done
cargo build -q --release
for source in src/bin/*.rs; do
    name=$(basename "$source" .rs)
    [[ " $children " = *" $name "* ]] || make_image target "$name"
done
