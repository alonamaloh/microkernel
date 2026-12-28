#!/bin/bash
# Verify ../whole: proofs that use several of our libraries at once. First this exports what the libraries
# say (without proving that again: check.sh does so), and then it verifies what follows from all of it.
#   ./whole.sh [options for Verus]
cd "$(dirname "$0")"
source ../tools/solver.sh
verus=../tools/verus/verus
to=target/whole
mkdir -p $to
export_library() { # name
    $verus --crate-type=lib --crate-name "$1" "$2" --no-verify --compile --triggers-mode silent \
        --export "$to/$1.vir" -o "$to/lib$1.rlib" >"$to/$1.log" 2>&1 || { cat "$to/$1.log"; exit 1; }
}
export_library kernel src/lib.rs & a=$!
export_library files ../files/src/lib.rs & b=$!
wait $a && wait $b || exit 1
$verus --crate-type=lib ../whole/src/lib.rs --triggers-mode silent $solver -L dependency=$to \
    --extern kernel=$to/libkernel.rlib --import kernel=$to/kernel.vir \
    --extern files=$to/libfiles.rlib --import files=$to/files.vir "$@"
