#!/bin/bash
# Boot the normal system, and test its network: it fetches something from this Mac, and this
# Mac fetches things from it. Everything stays on this Mac. Skips the proofs. This needs OpenSSL.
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
trap 'kill $server $secure 2>/dev/null; rm -rf "$work"' EXIT
# The same with encryption, by OpenSSL. Our own certificate authority vouches for it, and its
# certificate is on a copy of the disk.
./make-disk.sh && cp target/disk.img "$work/disk.img" || exit 1
key="-newkey ec -pkeyopt ec_paramgen_curve:prime256v1 -nodes"
(cd "$work" && openssl req -x509 $key -keyout ca.key -out ca.pem -days 30 -subj "/CN=test authority" &&
    openssl req -x509 $key -keyout server.key -out server.pem -days 10 -subj /CN=server -CA ca.pem -CAkey ca.key \
        -addext subjectAltName=IP:10.0.2.2 -addext basicConstraints=critical,CA:FALSE) 2>"$work/openssl.log" &&
    ../tools/disk/target/release/disk put "$work/disk.img" "$work/ca.pem" ca.pem ||
    { cat "$work/openssl.log"; echo "network test: FAILED (cannot make certificates)"; exit 1; }
export DISK=$work/disk.img
secret=$(free_port)
(cd "$work" && exec openssl s_server -quiet -WWW -accept "127.0.0.1:$secret" -cert server.pem -key server.key) \
    </dev/null >/dev/null 2>&1 &
secure=$!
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
    printf 'fetch https://10.0.2.2:%s/long.txt ca.pem\r' "$secret"
    wait_for 'bytes from 10.0.2.2, encrypted'
    printf 'fetch https://10.0.2.2:%s/long.txt\r' "$secret"
    printf 'check welcome.txt +new.txt nothing 10.0.2.2:%s\r' "$ours"
    wait_for 'everything works'
    printf 'fetch http://10.0.2.2:1/\rserve /\rserve / :80\r'
    for ((i = 0; i < 600; i++)); do [ -f "$work/done" ] && break; sleep 0.1; done
    # Once the server has ended, its port is free for the next one.
    printf '\003serve programs :80 &\r'
    sleep 1
    printf 'stop\r\004'
} | PORT=$port tests/limit 120 ./boot.sh "${1:-hvf}" "$kernel" >"$log" 2>&1 &
system=$!

wait_for 'waiting for browsers'
get() { curl -s -m 20 "http://127.0.0.1:$port/$1"; }
bad=""
get "" | grep -q 'welcome.txt</a>' || bad="the list of files"
get welcome.txt | cmp -s - ../disk/welcome.txt || bad="a text"
get nothing | grep -q 'there is no such file' || bad="a missing file"
# Several at the same time, and enough of them to use every connection more than once.
export port images; export -f get
# (Once, connections stopped working after 200 or more, when both sides had closed them at the same time.)
many=400; [ "${1:-hvf}" = tcg ] && many=100
same=$(seq 1 $many | xargs -P 4 -I{} bash -c 'get programs/check | cmp -s - "$images/check" && echo same' | wc -l)
[ "$same" -eq $many ] || bad="a program: $same of $many were right"
touch "$work/done"
wait $system
fetched=$(grep -c '^line [0-9]* of a longer text' "$log")
[ "$fetched" = 40000 ] || bad="what the system fetched: $fetched lines of 40000"
grep -q 'nobody whom we trust vouches for this computer' "$log" || bad="an unknown authority"
for line in 'I can only connect to where you said' 'everything works'; do
    grep -q "$line" "$log" || bad="what a program may do: $line"
done
grep -q 'which folder may others see' "$log" || bad="serving without permission"
grep -q 'does not accept this connection' "$log" || bad="a port where nobody listens"
[ "$(grep -c 'waiting for browsers' "$log")" = 2 ] || bad="a second server"
grep -q '^kernel: goodbye' "$log" || bad="the end"
# Machines that believe it is 2040, or 2020, or that have no random numbers, must refuse.
refuse() { # name, options for QEMU
    {
        for ((i = 0; i < 300; i++)); do grep -q 'Ctrl-D ends' "$work/$1" 2>/dev/null && break; sleep 0.1; done
        printf 'fetch https://10.0.2.2:%s/long.txt ca.pem\rhello\r' "$secret"
        for ((i = 0; i < 300; i++)); do grep -q 'loaded from the disk' "$work/$1" && break; sleep 0.1; done
        printf '\004'
    } | CORES=2 tests/limit 60 ./boot.sh "$accel" "$kernel" "${@:2}" >"$work/$1" 2>&1
}
accel="${1:-hvf}"
refuse 2040 -rtc base=2040-01-01 & a=$!
refuse 2020 -rtc base=2020-01-01 & b=$!
refuse seedless -machine dtb-randomness=off & c=$!
wait $a $b $c
grep -q 'its certificate has expired' "$work/2040" || bad="an old certificate"
grep -q 'its certificate is not valid yet' "$work/2020" || bad="a certificate from the future"
grep -q 'no encrypted connection: failed to get random bytes' "$work/seedless" || bad="no random numbers"
grep -q 'of a longer text' "$work/2040" "$work/2020" "$work/seedless" && bad="a page that nobody should get"
if [ -z "$bad" ]; then echo "network test: passed"
else grep -hv "^line [0-9]* of" "$log" "$work/seedless" | cut -c1-150; echo "network test: FAILED ($bad)"; exit 1; fi
