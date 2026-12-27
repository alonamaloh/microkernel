#!/bin/bash
# Boot the kernel with the demo, which tests many things by itself, type at its shell, and
# check the answers. This skips the proofs: use ./check.sh too.
#   ./type.sh [hvf|tcg] [kernel file]
cd "$(dirname "$0")"
kernel="$2"
if [ -z "$kernel" ]; then
    ../user/build.sh || exit 1
    bin=$(rustup run 1.100.1 rustc --print sysroot)/bin
    PATH="$bin:$PATH" cargo build -q --features demo --target-dir target/demo || exit 1
    kernel=target/demo/aarch64-unknown-none-softfloat/debug/kernel
fi

# More than 200 lines. A lost interrupt or character would make an answer wrong,
# or make us wait until the time limit. Most of it is typed much faster than a
# person could, so that characters pile up.
typed=$'12\r7\1778\r\r999999999\r1234567890\r0\r'
expected=$'961\n1764\n144\n64\n999999998000000001\n15241578750190521\n0\n'
for ((i = 1; i <= 200; i++)); do
    typed+="$((i * 37))"$'\r'
    expected+="$((i * 37 * i * 37))"$'\n'
done

log=$(mktemp)
# Is the program that the shell has copied the same, if macOS reads it?
mount_and_compare() {
    folder=$(mktemp -d)
    hdiutil attach -quiet -readonly -nobrowse -mountpoint "$folder" "$disk" &&
        cmp -s "$folder/new/A long name.program" ../user/target/images/hello && echo same
    hdiutil detach -quiet "$folder"
    rmdir "$folder"
}
wait_for() { # until this has been printed, but not for ever
    for ((i = 0; i < 300; i++)); do
        grep -q "$1" "$log" && return
        sleep 0.1
    done
}
trap 'rm -f "$log" "$disk"' EXIT
# The system may change this one, and we look at it afterwards.
./make-disk.sh || exit 1
disk=$log.img
cp target/disk.img "$disk"
{
    # Wait for the shell, so that the other programs are done printing.
    wait_for 'Ctrl-D ends'
    # First slowly, like a person: every key needs its own interrupt.
    for key in 3 1 $'\r' 4 2 $'\r'; do
        printf '%s' "$key"
        sleep 0.1
    done
    printf '%s' "$typed"
    # Then files and programs. While one runs, the shell only understands Ctrl-C.
    wait_for 'square is 54760000$'
    printf 'show welcome.txt\rshow programs/none\rrun welcome.txt\rrun programs/hello\r'
    wait_for 'was loaded from the disk'
    sleep 0.3
    printf 'folder new\rwrite new/note.txt this is a note\rshow new/note.txt\r'
    printf 'write new/note.txt it has changed\rshow new/note.txt\r'
    printf 'copy programs/hello new/A long name.program\rremove new\rremove new/note.txt\rlist new\r'
    wait_for 'A long name.program$'
    # This one has arguments, and tests what programs can do.
    printf 'check welcome.txt +new/check.txt nothing\r'
    wait_for 'everything works'
    # Without names, it still has its own folder, with what it has left there.
    printf 'show new/check.txt\rlist data/check\rcheck welcome.txt\rcheck\r'
    wait_for 'my arguments are ""'
    sleep 1
    # A program that reads what we type.
    printf 'guess\r'
    low=1 high=100
    while [ $low -le $high ] && ! grep -q 'is right, after' "$log"; do
        guess=$(((low + high) / 2))
        printf '%s\r' $guess
        wait_for "^\[3\] $guess is \(too\|right\)"
        if grep -q "^\[3\] $guess is too small" "$log"; then low=$((guess + 1)); else high=$((guess - 1)); fi
    done
    # Several programs at once, in the background, in front, and in the background again.
    printf 'primes &\rprimes 100000 3\rprimes &\rprograms\r'
    wait_for 'prime number 1000 is 7919'
    printf 'stop 0\rfront\r'
    sleep 0.5
    printf '\032programs\rstop\rprograms\r'
    printf 'hello &\r'
    wait_for 'hello has ended'
    printf 'primes\r'
    sleep 0.5
    # Ctrl-C stops it. What comes after that is for the shell again.
    printf '\003list programs\rrun hello\r\004'
} | DISK="$disk" KEEP=1 tests/limit 60 ./boot.sh "${1:-hvf}" "$kernel" >"$log" 2>&1
output=$(<"$log")
answers=$(sed -n 's/.*its square is \([0-9]*\).*/\1/p' <<<"$output")
[ "$(grep -cE 'destroyed 1000 programs|crashed, and I noticed|stopped 100 programs|found 3001134 primes|answered 100 times|only access what I lend it|a team of 8 threads .* found 33860 primes' \
    <<<"$output")" = 7 ] || answers="no children"
# The sender prints twice using a page that the console server lends to it.
grep -q 'numbers came through the queue, all in order' <<<"$output" || answers="no queue"
missing=
for line in 'Welcome! This text is a file on the disk.' 'there is no such file' \
    'this is not a program' 'hello from a program that was loaded from the disk' 'stopped' \
    'my arguments are "welcome.txt new/check.txt nothing"' 'all alarms came' 'check was here' \
    'there is no way out of my own folder' 'I can lend a part of it, and take that back' \
    'I can read the file that you have named' 'I can change the file with a + before its name' ' *4  a note' 'my arguments are ""' \
    'I can borrow memory' 'I can get random numbers' '4 helpers worked in my memory' '4 threads shared a heap' 'everything works' \
    '9592 prime numbers below 100000, found by 3 threads in [0-9]* ms' \
    '\[1\] primes  *[0-9]* KB  *1 threads' '\[1\] primes continues in the background' \
    '[0-9]* is right, after [0-9]* tries!' 'goodbye' 'this is a note' 'it has changed' \
    'this is not the right kind of file' ' *[0-9]*  A long name.program' \
    ' *[0-9]*  hello'; do
    grep -q "^\[3\] $line\$" <<<"$output" || missing="$missing no line: $line."
done
[ -z "$missing" ] || answers="$missing"
# All it may say: that we did not count how much is free.
/sbin/fsck_msdos -n "$disk" 2>&1 | grep -v 'Free space in FSInfo block is unset\|KiB free' |
    grep -q 'Warning\|Error\|BAD' && answers="$missing macOS finds errors on the disk"
[ "$(mount_and_compare)" = same ] || answers="$missing macOS reads something else on the disk"
[ "$MEMORY" != 4G ] || grep -q 'a program used 3074 MB' <<<"$output" || answers="no 3 GB program"
pages=$(grep -c '^\[1\] .* page' <<<"$output")
if [ "$answers" = "${expected%$'\n'}" ] && [ "$pages" = 2 ] && grep -q 'powering off' <<<"$output"
then echo "typing test: passed"
else tail -30 <<<"$output"; echo "typing test: FAILED (pages: $pages, $(head -c 200 <<<"$answers"))"; exit 1
fi
