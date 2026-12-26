#!/bin/bash
# Check our proofs under several random solver seeds. A proof that passes only
# with some of them is brittle: likely to break after an unrelated change.
#   ./stability.sh [number of seeds, normally 6]
cd "$(dirname "$0")"
source ../tools/solver.sh
try() {
    if out=$(../tools/verus/verus --crate-type=lib src/lib.rs --num-threads 1 $solver \
        --smt-option smt.random_seed="$1" --smt-option sat.random_seed="$1" 2>&1)
    then echo "seed $1: ok"
    else echo "seed $1: FAILED"; grep -A1 '^error' <<<"$out" | grep -e '-->'; exit 1
    fi
}
export -f try
seq 1 "${1:-6}" | xargs -P 4 -n 1 bash -c 'try "$1"' _
