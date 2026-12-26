#!/bin/bash
# Install the Z3 that we check proofs with into tools/z3. The one that comes with
# Verus (4.16.0) has a bug that can make it accept wrong proofs: see solver-bug/.
# Written for Apple silicon Macs; other systems need another archive and hash.
set -e
cd "$(dirname "$0")"
version=5.5.0
sha256=ee0afc8a316653cf3b81a6aeb715d69fe910b761465d2e9f0d8d42de2e6bc44b
[ -e z3 ] && { echo "tools/z3 already exists" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
name=z3-$version-arm64-osx-13.3
curl -fsSL -o "$tmp/z3.zip" \
    "https://github.com/Z3Prover/z3/releases/download/z3-$version/$name.zip"
echo "$sha256  $tmp/z3.zip" | shasum -a 256 -c -
unzip -q "$tmp/z3.zip" -d "$tmp"
mkdir z3
cp "$tmp/$name/bin/z3" "$tmp/$name/LICENSE.txt" z3/
z3/z3 --version
