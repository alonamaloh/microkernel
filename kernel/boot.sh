#!/bin/bash
# Boot the last kernel built, without verifying or rebuilding anything.
#   ./boot.sh        on the Mac's own cores (hvf)
#   ./boot.sh tcg    emulated: slower, better for debugging
#   MEMORY=4G ./boot.sh  with another amount of memory
#   DISK=file ./boot.sh  with another disk image than the one from ../disk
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
# A disk, behind an IOMMU. What is written to it is lost at the end.
disk="${DISK:-target/disk.img}"
[ -n "$DISK" ] || ./make-disk.sh || exit 1
exec qemu-system-aarch64 -machine virt,gic-version=3,iommu=smmuv3 -accel "$accel" -cpu "$cpu" \
    -smp "${CORES:-4}" -m "${MEMORY:-512M}" -nographic -kernel "$kernel" -nic none \
    -drive if=none,id=disk,format=raw,file="$disk",snapshot=on \
    -device virtio-blk-pci,drive=disk,disable-legacy=on,iommu_platform=on "$@"
