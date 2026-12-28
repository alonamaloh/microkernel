#!/bin/bash
# Make the disk images for boot.sh, if anything has changed. The first one has our own file system,
# with what is in the folder ../disk, and the programs in $programs. The second one is for exchanging
# files with other computers: macOS makes it, with what is in ../exchange, as a FAT32 disk.
cd "$(dirname "$0")"
programs="hello primes guess check fetch serve password date filebench greedy edit save find fill"
image=target/disk.img exchange=target/exchange.img
images=(); for p in $programs; do images+=("../user/target/images/$p"); done
mkdir -p target
is_new() { # is this image newer than everything else?
    [ -f "$1" ] && [ -z "$(find "${@:2}" make-disk.sh -newer "$1" -type f 2>/dev/null)" ]
}
work=$(mktemp -d target/disk.XXXXXX) || exit 1
trap 'rm -rf "$work"' EXIT
if ! is_new $image ../disk "${images[@]}" ../files/src ../tools/disk/src; then
    (cd ../tools/disk && PATH="$(rustup run 1.100.1 rustc --print sysroot)/bin:$PATH" cargo build -q --release) &&
        mkdir "$work/files" && cp -R ../disk/. "$work/files/" && mkdir -p "$work/files/programs" &&
        cp "${images[@]}" "$work/files/programs/" &&
        ../tools/disk/target/release/disk make "$work/disk.img" 64 "$work/files" ||
        { echo "cannot make the disk" >&2; exit 1; }
    mv "$work/disk.img" $image # at once, in case somebody else needs it now
fi
if ! is_new $exchange ../exchange; then
    mkdir "$work/exchange" && cp -R ../exchange/. "$work/exchange/" && rm -f "$work/exchange/.DS_Store" &&
        hdiutil create -quiet -size 64m -fs FAT32 -layout NONE -volname EXCHANGE \
            -srcfolder "$work/exchange" -format UDTO "$work/image" || { echo "cannot make the second disk" >&2; exit 1; }
    mv "$work/image.cdr" $exchange
fi
