#!/bin/bash
# Check our proofs under several random solver seeds. A proof that passes only
# with some of them is brittle: likely to break after an unrelated change.
#   ./stability.sh [number of seeds, normally 6]
cd "$(dirname "$0")"
source ../tools/solver.sh
try() {
    if out=$(../tools/verus/verus --crate-type=lib "$2" --num-threads 1 $solver \
        --smt-option smt.random_seed="$1" --smt-option sat.random_seed="$1" 2>&1)
    then echo "seed $1: ok, $2"
    else echo "seed $1: FAILED, $2"; grep -A1 '^error' <<<"$out" | grep -e '-->'; exit 1
    fi
}
export -f try
for ((i = 1; i <= ${1:-6}; i++)); do
    for library in src ../queue/src ../handles/src ../random/src ../gate/src ../files/src; do echo "$i $library/lib.rs"; done
done | xargs -P 4 -n 2 bash -c 'try "$@"' _
