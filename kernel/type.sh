#!/bin/bash
# Boot the last kernel built, type at its shell, and check the answers. This
# exercises device interrupts, which nothing else does.
#   ./type.sh [hvf|tcg] [kernel file]
cd "$(dirname "$0")"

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
    printf 'run programs/sleeper\r'
    wait_for 'but not change them'
    sleep 0.3
    printf 'run programs/primes\r'
    wait_for 'prime number 1000 is 7919'
    printf '\003list programs\rrun programs/hello\r\004'
} | DISK="$disk" KEEP=1 tests/limit 60 ./boot.sh "$@" >"$log" 2>&1
output=$(<"$log")
answers=$(sed -n 's/.*its square is \([0-9]*\).*/\1/p' <<<"$output")
[ "$(grep -cE 'destroyed 1000 programs|crashed, and I noticed|stopped 100 programs|found 3001134 primes|answered 100 times|only access what I lend it|a team of 8 threads .* found 33860 primes' \
    <<<"$output")" = 7 ] || answers="no children"
# The sender prints twice using a page that the console server lends to it.
grep -q 'numbers came through the queue, all in order' <<<"$output" || answers="no queue"
for line in 'Welcome! This text is a file on the disk.' 'there is no such file' \
    'this is not a program' 'hello from a program that was loaded from the disk' 'stopped' \
    'all alarms came' 'I can read files, but not change them' 'goodbye' 'this is a note' 'it has changed' \
    'this is not the right kind of file' ' *[0-9]*  A long name.program' \
    ' *[0-9]*  hello'; do
    grep -q "^\[3\] $line\$" <<<"$output" || answers="no line: $line"
done
# All it may say: that we did not count how much is free.
/sbin/fsck_msdos -n "$disk" 2>&1 | grep -v 'Free space in FSInfo block is unset\|KiB free' |
    grep -q 'Warning\|Error\|BAD' && answers="macOS finds errors on the disk"
[ "$(mount_and_compare)" = same ] || answers="macOS reads something else on the disk"
pages=$(grep -c '^\[1\] .* page' <<<"$output")
if [ "$answers" = "${expected%$'\n'}" ] && [ "$pages" = 2 ] && grep -q 'powering off' <<<"$output"
then echo "typing test: passed"
else tail -30 <<<"$output"; echo "typing test: FAILED (pages: $pages, $(head -c 200 <<<"$answers"))"; exit 1
fi
