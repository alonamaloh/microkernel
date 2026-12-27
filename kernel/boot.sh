#!/bin/bash
# Boot the last kernel built, without verifying or rebuilding anything.
#   ./boot.sh        on the Mac's own cores (hvf)
#   ./boot.sh tcg    emulated: slower, better for debugging
#   MEMORY=4G ./boot.sh  with another amount of memory
#   DISK=file ./boot.sh with another disk image, which stays unchanged
#   CORES=8 ./boot.sh    with another number of cores, normally 4
# Optional further arguments: another kernel file, then extra QEMU options.
cd "$(dirname "$0")"
accel="${1:-hvf}"
default=target/aarch64-unknown-none-softfloat/debug/kernel
kernel="${2:-$default}"
shift $(( $# < 2 ? $# : 2 ))
case "$accel" in
    hvf) cpu=host ;;
    tcg) cpu=cortex-a76 ;;
    *) echo "usage: $0 [hvf|tcg]" >&2; exit 2 ;;
esac
[ -f "$kernel" ] || { echo "no kernel built yet: use ./run.sh" >&2; exit 1; }
if [ "$kernel" = "$default" ] &&
    [ -n "$(find src kernel.ld Cargo.toml .cargo ../user/src ../user/user.ld ../queue/src -newer "$kernel" -type f)" ]; then
    echo "note: sources have changed since this kernel was built" >&2
fi
# A small disk, behind an IOMMU. Its first line says that it is ours.
disk="${DISK:-target/disk.img}"
[ -f "$disk" ] || { mkdir -p target; echo "Hello from the disk!" >"$disk.new"
    dd if=/dev/zero of="$disk.new" bs=1 count=1 seek=$((64 * 1024 * 1024 - 1)) conv=notrunc 2>/dev/null
    mv "$disk.new" "$disk"; }
exec qemu-system-aarch64 -machine virt,gic-version=3,iommu=smmuv3 -accel "$accel" -cpu "$cpu" \
    -smp "${CORES:-4}" -m "${MEMORY:-512M}" -nographic -kernel "$kernel" -nic none \
    -drive if=none,id=disk,format=raw,file="$disk",snapshot=on \
    -device virtio-blk-pci,drive=disk,disable-legacy=on,iommu_platform=on "$@"
