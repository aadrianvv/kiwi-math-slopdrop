# Wave 5.6: pole locations for consecutive-pattern avoidance

The already checked negative answer to Elizalde–Noy Question 7.2 is
unchanged. This patch verifies the further pole-location assertions,
relative to the published meromorphic continuation of the avoidance
EGF. Nothing changes the ranking or badge.

Replay: `bash formalization/replays/check-wave5-6-poles.sh`.
Entry: `KiwiLean.Wave5_6PoleLocation`.

## Checked

- The Pringsheim boundary argument for a positive finite scalar radius.
  A nonnegative binomial translation identity (valid even for infinite
  sums) implies that re-centering inside the disc cannot increase the
  available radius in the positive direction. A hypothesized analytic
  extension from the left at the positive boundary would increase it,
  a contradiction. A meromorphic germ agreeing on the left therefore
  has negative meromorphic order, rather than a removable defect.
- The actual rotated reciprocal Taylor series agrees with a
  nonnegative cluster series after an affine correction and nonzero
  scalar factor. The cluster radius equals the reciprocal radius.
  The meromorphic identity theorem transfers agreement of germs at zero
  to agreement across the Taylor disc in normal form. Pole order is
  preserved by rotation and the analytic affine correction.
- In the literal 254163 case the reciprocal has a pole at −R for
  0 < R ≤ 8, conditional only on the continuation input. For every
  even length from six a pattern has a pole on that negative real
  ray. For the density-one family outside the two sparse classes, the
  pole is on the appropriate exp(iπ/d) ray. The combinatorial overlap
  and growth inputs for these families are already checked in
  `KiwiLean.Wave5_6FullFamily`.

## External input

[Ehrenborg, Theorem 1.1 (2014)](https://www.ms.uky.edu/~jrge/papers/Ehrenborg_On_the_generating_function_for_consecutively_weighted_permutations.pdf)
supplies a global meromorphic continuation of the pure avoidance EGF
agreeing with its germ at zero. This existence theorem is not
formalized here. Inversion, normalization, and the pole deduction
from that continuation are kernel-checked. The check does not assert
a full Lean proof of the published continuation theorem.
