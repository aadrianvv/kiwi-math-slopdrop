# Regular signed staircase base m = 8 (degree 36)

`KiwiLean.S0047.BaseCert.verified_regular_8 : Cut.CyclicRegularLevel 8` passes the Lean kernel with just `propext`, `Classical.choice`, and `Quot.sound`. This is a true signed representation-theoretic conclusion: all 17,956 regular target shapes, both flip sectors, of the actual staircase square. It is not just the finite cover geometry. The label-by-label producers are untrusted; preimages, natural inequalities and signed predecessors are checked in Lean. Output files not listed verbatim here are reproducible by the branch's `emit-signed-replay.py` from its committed compact certificate.

Native audit: **233 of 233** modules, exact source/object and dependency receipts; manifest SHA-256 `2484da45fbea7b28398e6a052d06dee2d18eff8d099c264fe466d1eebce782b5`. See [the receipts](base8-signed-actual-exact.tsv).

This is one of the two regular staircase induction bases, **not** the exceptional width-eight hook, the full finite prefix of arbitrary degrees 10–64, or the full ranked theorem.
