#!/bin/bash
# Install the exact Verus release this project uses into tools/verus.
# Written for Apple silicon Macs; other systems need another archive and hash.
set -e
cd "$(dirname "$0")"
version=0.2026.12.20.7c69201
sha256=2b4d17369c8e8e19d20455cda8ac057685c0f0735483ea964f99f4c7ba56627c
[ -e verus ] && { echo "tools/verus already exists" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
curl -fsSL -o "$tmp/verus.zip" \
    "https://github.com/verus-lang/verus/releases/download/release/$version/verus-$version-arm64-macos.zip"
echo "$sha256  $tmp/verus.zip" | shasum -a 256 -c -
unzip -q "$tmp/verus.zip" -d "$tmp"
mv "$tmp/verus-arm64-macos" verus
rustup toolchain install 1.100.1-aarch64-apple-darwin --profile minimal --no-self-update
rustup target add aarch64-unknown-none aarch64-unknown-none-softfloat \
    --toolchain 1.100.1-aarch64-apple-darwin
rustup component add llvm-tools --toolchain 1.100.1-aarch64-apple-darwin
verus/verus --version
