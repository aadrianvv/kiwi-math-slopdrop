# The small rim-hook computation only sees the labelled skew-cell graph

This supplements [the sign-free small-block estimate](NEAR-COLUMN-SKEW-TRACE.md).
It supplies a second finite implementation of its small rim-hook coefficients.
It is an exact integer audit, not a Lean theorem, independent peer review, or
an announcement that 897 new problems have been solved.

Fix an inner Young diagram β contained in an outer diagram λ.  In D=λ∖β,
keep the directed horizontal and vertical adjacency edges; labels distinguish
the directions.  An intermediate shape between β and λ is represented by
the mask of skew cells still present.  Valid masks are ideals: retaining a
cell forces its left and upper neighbours whenever they are also in D. These
conditions suffice because β already contains every omitted predecessor
outside the skew cells. Thus the original coordinates and diagram size need
not be consulted again.

A removal of r cells from one such ideal to a smaller one is a legal rim hook
if and only if the removed cells are connected and contain no 2-by-2 square.
These are tests on the labelled graph. A nonempty ribbon has height equal to
the number of its vertical adjacency edges: its rows are consecutive by
connectivity, two adjacent occupied rows overlap in at least one column, and
two overlaps would contain a 2-by-2 square because each row is an interval.
Consequently the sign is determined by the graph as well. Summing over the
smaller ideals gives **the same signed removal recursion** as the original
large-diagram Murnaghan–Nakayama calculation.  No vanishing entries or
Frobenius–Schur indicator signs are presumed.

In the 39 prescribed sources of degrees 26–64 and with ≤6 cells removed:
- 52,136 skew-shape instances reduce to 256 labelled graph signatures.
- The independent mask recursion and full-diagram strip recursion agree in
  every one of the 425,951 individually tested small cycle-type columns.
  There are just 2,303 distinct signature/column pairs.
- Recording a signature together with that for the transposed inner diagram
  also gave just 256 ordered pairs in this census. Only 22 signatures occur
  when the inner diagram is self-conjugate. These last two counts are census
  facts about these prescribed sources, not general classification theorems.

To reproduce from the repository root, set
`D=formalization/optional/s0047-finite-work` and run

    python3 "$D/near-column-mask-traces.py" formalization /tmp/near-column-mask-traces.json

The implementation compares every coefficient using ordinary integer arithmetic
and the actual source-table diagrams. It is not a replacement for the separate
native finite character and signed-multiplicity checks.
