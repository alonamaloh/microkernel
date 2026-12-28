#!/bin/bash
# Servers that fail all the time, on purpose: each at every so many-th message, in the middle of what it is doing. See
# user/src/restart.rs. They have to start again, and the system has to go on. Each command comes several times, and
# has to work at least once.
#   ./fail.sh [hvf|tcg] [times, normally 1]
cd "$(dirname "$0")"
export FRAGILE='file server:307,file server for the second disk:11,disk driver:4001,clock:211,square server:3,server for random numbers:5,keyboard driver:23,gate:151,server for names:83,console:1009'
../user/build.sh && ./make-disk.sh || exit 1
bin=$(rustup run 1.100.1 rustc --print sysroot)/bin
PATH="$bin:$PATH" cargo build -q --target-dir target/normal || exit 1
cp target/normal/aarch64-unknown-none-softfloat/debug/kernel target/fragile || exit 1
work=$(mktemp -d)
port=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
echo 'this came through the network' >"$work/text"
python3 -m http.server "$port" --bind 127.0.0.1 --directory "$work" >/dev/null 2>&1 &
server=$!
disown
trap 'kill $server 2>/dev/null; rm -rf "$work"' EXIT
log=target/fail.log failed=0
wait_for() { for ((k = 0; k < 300; k++)); do grep -aq "$1" "$log" 2>/dev/null && return; sleep 0.1; done; }
once() { # accelerator
    : >"$log"
    {
        wait_for 'Ctrl-D ends'
        for ((i = 1; i <= 12; i++)); do
            printf '%s\r' "$((1000 + i))" "copy welcome.txt fat:n$i" "show fat:n$i" 'list programs' "write a$i this is a text of my own" \
                "show a$i" "fetch http://10.0.2.2:$port/text" hello date 'password 40' "fetch http://10.0.2.2:$port/text"
            # Until now, it has been answered: there can only be so many keys that nobody has read yet.
            printf 'show nothing%s\r' "$i"
            printf '%s\r' "$((2000 + i))"
            wait_for "> $((2000 + i))"
        done
        printf '\004'
    } | tests/limit 100 ./boot.sh "$1" target/fragile >"$log" 2>&1
    bad=""
    # (The others cannot print.)
    for who in 'file server' 'file server for the second disk' 'disk driver' 'server for names'; do
        grep -aq "the $who is starting again" "$log" || bad+="$who never failed, "
    done
    grep -aq 'the console had to start again' "$log" || bad+="the console never failed, "
    for line in '^its square is 10[0-9]*' 'the square server did not answer' '^   *[0-9]*  hello' '^this is a text of my own' 'loaded from the disk' '^20[0-9-]* .*UTC' \
        '^[2-9a-zA-Z]\{40\}' '^this came through the network' '^kernel: goodbye'; do
        tr -d '\r' <"$log" | grep -aq "$line" || bad+="no '$line', "
    done
    # A wrong answer would be worse than none. (The console can lose the end of the line when it fails.)
    tr -d '\r' <"$log" | grep -a '^its square is' | grep -avq '^its square is [14]0[0-9]\{5\}' && bad+="a wrong square, "
    if [ -z "$bad" ]; then echo "servers that fail: passed ($(grep -ac 'starting again\|had to start again$' "$log") times)"
    else failed=$((failed + 1)); cp "$log" "target/fail.$failed.log"; echo "servers that fail: FAILED (${bad%, }), see target/fail.$failed.log"; fi
}
for ((round = 0; round < ${2:-1}; round++)); do once "${1:-hvf}"; done
[ "$failed" = 0 ]
