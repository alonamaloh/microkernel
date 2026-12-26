#!/bin/bash
# Boot the last kernel built, without verifying or rebuilding anything.
#   ./boot.sh        on the Mac's own cores (hvf)
#   ./boot.sh tcg    emulated: slower, better for debugging
cd "$(dirname "$0")"
kernel=target/aarch64-unknown-none-softfloat/debug/kernel
accel="${1:-hvf}"
case "$accel" in
    hvf) cpu=host ;;
    tcg) cpu=cortex-a76 ;;
    *) echo "usage: $0 [hvf|tcg]" >&2; exit 2 ;;
esac
[ -f "$kernel" ] || { echo "no kernel built yet: use ./run.sh" >&2; exit 1; }
if [ -n "$(find src kernel.ld Cargo.toml .cargo -newer "$kernel" -type f)" ]; then
    echo "note: sources have changed since this kernel was built" >&2
fi
exec qemu-system-aarch64 -machine virt,gic-version=3 -accel "$accel" -cpu "$cpu" -smp 2 -m 512M \
    -nographic -kernel "$kernel"
