#!/bin/bash
# Boot the normal system, and test its network: it fetches something from this Mac, and this
# Mac fetches things from it. Everything stays on this Mac. Skips the proofs.
#   ./net.sh [hvf|tcg]
cd "$(dirname "$0")"
../user/build.sh || exit 1
bin=$(rustup run 1.100.1 rustc --print sysroot)/bin
PATH="$bin:$PATH" cargo build -q --target-dir target/normal || exit 1
kernel=target/normal/aarch64-unknown-none-softfloat/debug/kernel
images=../user/target/images

work=$(mktemp -d)
free_port() { python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])'; }
port=$(free_port) ours=$(free_port)
for ((i = 0; i < 20000; i++)); do echo "line $i of a longer text"; done >"$work/long.txt"
python3 -m http.server "$ours" --bind 127.0.0.1 --directory "$work" >/dev/null 2>&1 &
server=$!
trap 'kill $server 2>/dev/null; rm -rf "$work"' EXIT
log=$work/log
wait_for() { # until this has been printed, but not for ever
    for ((i = 0; i < 300; i++)); do
        grep -q "$1" "$log" 2>/dev/null && return
        sleep 0.1
    done
}
{
    wait_for 'Ctrl-D ends'
    # The Mac is 10.0.2.2 for the system.
    printf 'fetch http://10.0.2.2:%s/long.txt\r' "$ours"
    wait_for 'bytes from 10.0.2.2'
    printf 'check welcome.txt +new.txt nothing 10.0.2.2:%s\r' "$ours"
    wait_for 'everything works'
    printf 'fetch http://10.0.2.2:1/\rserve /\rserve / :80\r'
    for ((i = 0; i < 600; i++)); do [ -f "$work/done" ] && break; sleep 0.1; done
    # Once the server has ended, its port is free for the next one.
    printf '\003serve programs :80 &\r'
    sleep 1
    printf 'stop\r\004'
} | PORT=$port tests/limit 90 ./boot.sh "${1:-hvf}" "$kernel" >"$log" 2>&1 &
system=$!

wait_for 'waiting for browsers'
get() { curl -s -m 20 "http://127.0.0.1:$port/$1"; }
bad=""
get "" | grep -q 'welcome.txt</a>' || bad="the list of files"
get welcome.txt | cmp -s - ../disk/welcome.txt || bad="a text"
get nothing | grep -q 'there is no such file' || bad="a missing file"
# Several at the same time, and enough of them to use every connection more than once.
export port images; export -f get
same=$(seq 1 100 | xargs -P 4 -I{} bash -c 'get programs/check | cmp -s - "$images/check" && echo same' | wc -l)
[ "$same" -eq 100 ] || bad="a program: $same of 100 were right"
touch "$work/done"
wait $system
fetched=$(grep -c '^line [0-9]* of a longer text' "$log")
[ "$fetched" = 20000 ] || bad="what the system fetched: $fetched lines of 20000"
for line in 'I can only connect to where you said' 'everything works'; do
    grep -q "$line" "$log" || bad="what a program may do: $line"
done
grep -q 'which folder may others see' "$log" || bad="serving without permission"
grep -q 'does not accept this connection' "$log" || bad="a port where nobody listens"
[ "$(grep -c 'waiting for browsers' "$log")" = 2 ] || bad="a second server"
grep -q '^kernel: goodbye' "$log" || bad="the end"
if [ -z "$bad" ]; then echo "network test: passed"
else tail -20 "$log" | cut -c1-150; echo "network test: FAILED ($bad)"; exit 1; fi
