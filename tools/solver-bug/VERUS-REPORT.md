# Soundness: Verus ships a Z3 with a wrong-`unsat` bug that is fixed in 5.4.2, and it accepted a wrong function

Verus uses Z3 4.16.0, which has the bug Z3Prover/z3#11649: Z3 can learn an invalid
clause, and then answer `unsat` for a satisfiable query. Z3Prover/z3#11658 fixed it,
and 5.4.2 is the first release with the fix. It made Verus 0.2026.12.20.7c69201
accept a wrong function in our project:

- In our crate, a function with a deliberate mistake (a linked list whose `remove`
  does not update one back link) gives `404 verified, 0 errors`.
- With `-V spinoff-all`, or with two other solver seeds, Verus rejects the function.
- With Z3 4.16.0 built from source, Verus accepts it too. With the one-line fix from
  #11658 applied to that source, and nothing else changed, Verus rejects it.

**Smaller example.** `repro.smt2` is reduced from the queries that Verus sent.

    $ z3 repro.smt2          # 4.16.0
    unknown
    unsat                    <- wrong

`model.smt2` shows that the second query is satisfiable: it defines every symbol, and
Z3 answers `sat` for the same assertions. With the fix, the wrong answer is `unknown`.

**Suggestions.** Upgrade Z3, or apply the fix to 4.16.0, which might disturb fewer
proofs. For comparison, with Z3 5.5.0 and `-V spinoff-all`, 404 of our 405 checks
passed unchanged, and one needed a more explicit proof.

`-V spinoff-all` avoided the wrong answer here, but we do not think that it rules the
bug out: the example in Z3Prover/z3#11649 needs only one query.
