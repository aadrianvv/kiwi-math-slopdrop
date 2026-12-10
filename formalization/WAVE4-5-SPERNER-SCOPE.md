# Wave 4.5: the sharp weighted Sperner diameter bound from a facet ledger

Replay: `bash formalization/replays/check-wave4-5-sperner-diameter.sh`.

For dimension d and r = j−1, Lean proves the exact inequality
`orientedDet(outer simplex) / D^r ≤ ∑ diam(cell)^(d-r)` over cells
using at least r+1 labels, from the signed facet cancellation ledger of
the subdivision. The oriented determinant of a positively oriented outer
simplex is d! times its Euclidean volume. The uniform mesh-bound corollary
is also verified. Each orientation coefficient has absolute value at
most one, so one may use canonical vertex ordering with signed coefficients.

- `oriented_ledger_from_local_incidence` builds a step of the ledger
  from the local incidence classification: interior facets have two
  incidences with opposite heights and a surviving outer facet has
  one incidence with positive inward apex height. The determinant
  sign calculation and its cancellation are proved. The linear height
  functional vanishes on the facet and evaluates to the cone determinant.
- `affine_ledger_conservation` proves signed-volume conservation from
  the ledger by Laplace expansion and face preservation. It does not
  postulate a volume conservation or topological degree theorem.
- `mixed_vanishes_of_few_colors` proves that every relevant mixed term
  vanishes when the number of labels is too small, by a zero or repeated
  column. `volumeForm_bound` checks the sharp Hadamard bound via the
  Gram–Schmidt determinant and Cauchy–Schwarz. The binomial coefficient
  cancels exactly, giving the constant claimed in the prose theorem.

**Remaining geometry:** This patch does not construct the ledger for
every geometric triangulation in the prose theorem, nor establish the
specific regular-grid mesh estimate. In ordinary triangulations the
local classification comes from the two cells on opposite sides of an
interior facet, or the sole inward cell on a boundary facet. Deriving
that classification recursively from the standard geometric
triangulation axioms is not formalized here. This is a relative
verification, not an unconditional Lean proof of the original question.
No badge, ranking, or prose-proof changes.
