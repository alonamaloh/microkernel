#!/bin/bash
# Check our proofs under several random solver seeds. A proof that passes only
# with some of them is brittle: likely to break after an unrelated change.
cd "$(dirname "$0")"
seq 1 6 | xargs -P 4 -I{} bash -c '
    out=$(../tools/verus/verus --crate-type=lib src/lib.rs --num-threads 1 \
        --smt-option smt.random_seed={} --smt-option sat.random_seed={} 2>&1) \
        && echo "seed {}: ok" || { echo "seed {}: $out"; exit 1; }'
