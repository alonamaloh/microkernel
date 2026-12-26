> **Do not send this to Z3.** It is their issue 11649, fixed by pull request 11658 in
> 5.4.2: with only that line changed, 4.16.0 no longer gives any of these wrong answers.
> `VERUS-REPORT.md` is a draft for Verus. This file has the details of the example.

# Wrong `unsat` for a satisfiable second query in incremental mode (4.15.3 to 5.4.1)

`repro.smt2` has some quantified assertions and two queries, each in its own
`(push)`/`(pop)`. Z3 answers `unsat` to the second one, but its assertions are
satisfiable.

    $ z3 repro.smt2
    unknown
    unsat          <- wrong: must not be unsat

**Why it is wrong.** `model.smt2` replaces every symbol of the second query by a
definition, and then makes the same assertions (with `let`s expanded, and without
patterns). Z3 answers `sat`, in every version below. The negation of each single
assertion is `unsat` under these definitions, so each of them holds.

**It depends on the first query.** Without it, the answer to the second is `unknown`.
It is
also `unknown` in 4.16.0 if only the first `(check-sat)` is removed, or everything in the
first query but its `(check-sat)`.

| Version | `repro.smt2`, second query | without the first query | `model.smt2` |
|---|---|---|---|
| 4.15.3, 4.15.4, 4.15.8, 4.16.0 | **unsat** | unknown | sat |
| 5.0.0, 5.1.0, 5.3.0, 5.4.0, 5.4.1 | **unsat** | unknown | sat |
| 5.4.2, 5.5.0 | unknown | unknown | sat |

These are the `z3` programs from the `z3-solver` packages on PyPI, on macOS (arm64).
`repro-short.smt2` is half as long, but fails only in 4.15.8 and 4.16.0.

**Options.** The file sets nine options. Without `auto_config`, `smt.arith.nl` or
`pi.enabled` it still fails. Without any one of `smt.case_split`,
`smt.qi.eager_threshold`, `smt.delay_units`, `smt.arith.solver` or
`rewriter.sort_disjunctions`, the answer is `unknown`; without `smt.mbqi`, a timeout.
That may only be because the search then goes another way.

**Where it comes from.** Verus 0.2026.12.20.7c69201, which comes with Z3 4.16.0,
reported a function with a deliberate mistake as verified. With one Z3 process for
each function (`-V spinoff-all`) it rejects that function. The files are reduced from
its queries.
