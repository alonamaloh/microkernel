# A wrong "proved" from the solver

Verus 0.2026.12.20.7c69201 comes with Z3 4.16.0. Both files here end with the same
query, between `TARGET-BEGIN` and `TARGET-END`. It asks about a version of
`Queue::remove` with a deliberate mistake, so the answer must not be `unsat`, which
means "proved".

- `fresh.smt2.gz`: the query in a new solver process. The answer is `unknown`.
- `after.smt2.gz`: the same after the 90 queries that Verus sent to the same process
  before it. The answer is `unsat`.

To try: `gunzip -c after.smt2.gz > /tmp/a.smt2 && ../verus/z3 /tmp/a.smt2 | sed -n '/TARGET-BEGIN/,/TARGET-END/p' | grep -w 'unsat\|unknown'`

This is why all our scripts use `-V spinoff-all`: every function gets a new process.

This is a known bug in Z3 (issue 11649), fixed in 5.4.2. It is not a contradiction in
our assumptions. `REPORT.md` has a much smaller example, and `VERUS-REPORT.md` is a
draft for Verus, which still ships 4.16.0. We decided not to send it. Our scripts use
Z3 5.5.0 instead: see `../solver.sh`.
