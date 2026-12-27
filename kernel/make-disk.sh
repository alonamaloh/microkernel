#!/bin/bash
# Make the disk image for boot.sh from the folder ../disk and the programs in $programs, if
# anything has changed. macOS does the work: it is an ordinary FAT32 disk.
cd "$(dirname "$0")"
programs="hello primes guess check fetch serve password date"
image=target/disk.img
images=(); for p in $programs; do images+=("../user/target/images/$p"); done
if [ -f "$image" ] && [ -z "$(find ../disk "${images[@]}" make-disk.sh -newer "$image" 2>/dev/null)" ]; then
    exit 0
fi
mkdir -p target
work=$(mktemp -d target/disk.XXXXXX) || exit 1
trap 'rm -rf "$work"' EXIT
mkdir "$work/files" && cp -R ../disk/. "$work/files/" && mkdir -p "$work/files/programs" &&
    cp "${images[@]}" "$work/files/programs/" || exit 1
rm -f "$work/files/.DS_Store"
hdiutil create -quiet -size 64m -fs FAT32 -layout NONE -volname KERNEL \
    -srcfolder "$work/files" -format UDTO "$work/image" || { echo "cannot make the disk" >&2; exit 1; }
mv "$work/image.cdr" "$image" # at once, in case somebody else needs it now
