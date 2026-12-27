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
trap 'rm -f "$log"' EXIT
{
    # Wait for the shell, so that the other programs are done printing.
    for ((i = 0; i < 200; i++)); do
        grep -q 'Ctrl-D ends' "$log" && break
        sleep 0.1
    done
    # First slowly, like a person: every key needs its own interrupt.
    for key in 3 1 $'\r' 4 2 $'\r'; do
        printf '%s' "$key"
        sleep 0.1
    done
    printf '%s\004' "$typed"
} | tests/limit 60 ./boot.sh "$@" >"$log" 2>&1
output=$(<"$log")
answers=$(sed -n 's/.*its square is \([0-9]*\).*/\1/p' <<<"$output")
[ "$(grep -cE 'destroyed 1000 programs|crashed, and I noticed|stopped 100 programs|found 3001134 primes|answered 100 times|only access what I lend it' \
    <<<"$output")" = 6 ] || answers="no children"
# The sender prints twice using a page that the console server lends to it.
grep -q 'numbers came through the queue, all in order' <<<"$output" || answers="no queue"
pages=$(grep -c '^\[1\] .* page' <<<"$output")
if [ "$answers" = "${expected%$'\n'}" ] && [ "$pages" = 2 ] && grep -q 'powering off' <<<"$output"
then echo "typing test: passed"
else echo "typing test: FAILED"; tail -20 <<<"$output"; exit 1
fi
