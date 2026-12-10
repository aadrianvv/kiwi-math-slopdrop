# Wave 50.8: uniform cycle asymptotics over all nontrivial descent sets

The sharp lower family already has an independent Lean proof in
`KiwiLean.Wave50_8Lower`. The new entry `KiwiLean.Wave50_8Upper` checks the
full upper-bound reduction and asymptotic conclusion on actual uniform
permutation counts, **relative to explicit character-theory inputs**.
This is not a full Lean formalization of the representation-theory inputs
and does not change the recorded badge or ranking.

Replay: `bash formalization/replays/check-wave50-8-upper.sh` after installing
the pinned Lean and mathlib revision.

## Checked in Lean

- Literal exact descent count, exact full-cycle descent count and relative
  error. A finite maximum over nonempty proper cut sets tends to zero.
  For all sufficiently large n it lies between 1/(n−1) and 1/n + 10/n²;
  for all sufficiently large odd n it equals 1/(n−1). The singleton first
  cut uses the existing checked lower bound.
- Möbius mass for both untwisted and transpose-twisted rows. In even
  order, divisors with even quotient are exactly those of n/2. This
  derives the twist cancellation without a squarefree case split.
- Low-degree character error arithmetic from the three exact character
  values and degrees. The cubic-degree case uses checked Stirling
  inequalities and exact cancellation of the factorial ratio.
- A simpler off-list proof: bound d=2 and d=3 individually by a constant
  times n^(−5/4), and all d≥4 by n^(−7/4). Pairing divisors across sqrt(n)
  gives an elementary 2 sqrt(n) count. The full remainder is therefore
  bounded by 48 e n^(−5/4), with no subpolynomial divisor estimate.
- Ribbon cut pruning, scaling and exact-descent inclusion–exclusion from
  the raw fixed-partition counts. The typed interface also checks how the
  pointwise decomposition of the ribbon values yields the error's
  nonnegative weighted sum of irreducible corrections.

## External character theory

The final theorem accepts `PublishedCharacterInputs`. It does not construct
symmetric-group irreducibles, their character table, or a decomposition of
the actual ribbon. The external data are the Elizalde–Troyka cycle-count
identity ([Theorem 3.1(c)](https://arxiv.org/abs/1710.05103)), the positive
ribbon Schur expansion and its trace interpretation (the supplied pointwise
equal-cycle values), and the character shape estimates: the exact three
small-degree evaluations, [Rasala's low-degree classification](https://doi.org/10.1016/0021-8693(77)90366-0),
and the [Fomin–Lulov rim-hook bound](https://www.mathnet.ru/eng/znsl4388) used
with Murnaghan–Nakayama. The available Lean interface checks how these
inputs imply the theorem; it does not count them as kernel-proved claims.
