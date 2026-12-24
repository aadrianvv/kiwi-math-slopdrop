# R404: from a four-arm bound to microscopic normalization

[The optional endpoint](KiwiLean/R404/SharpFourPower.lean) uses [sharp critical normalization](README.md) to prove both centered and relocated forms of [(4)](../../../results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/PROOF.md). For an arbitrary family of near-critical paths with a common limiting parameter, the one remaining estimate for this step is [`MultipointFourPower`](../../KiwiLean/R404/TriangularMultipointFourPower.lean).

The input is an upper bound `K k^(-5/4)` for the [literal four-arm box test](../../KiwiLean/R404/TriangularPivotalArmEvents.lean): two white and two black disjoint paths. It does **not** prescribe a cyclic order. It is required at all lattice centers, at integer scales `1 ≤ k ≤ 2 b R`, for parameters strictly between one half and the destination, eventually at each fixed sufficiently small `b > 0`. We do not prove this bound or identify it with a bound for alternating arms.

## Closing the local estimates

* A max-coordinate arm to radius `t` forces Euclidean reach to `t/4`. Through scale `2r`, only the point estimate through `r/2` is needed. For a test across an annulus from `s` to `t > 20s`, attach a point arm through `20s+1` and an open circuit around the origin. [Gluing at the larger of the two Bernoulli parameters](../../KiwiLean/R404/TriangularArmGluing.lean) uses only critical lower bounds. At shorter annular ratios use the trivial bound.
* [Harris separates one white path from the paired black paths](../../KiwiLean/R404/TriangularPivotalThreeCost.lean); [BK](../../KiwiLean/R404/TriangularCylinderBK.lean) on the reflected law controls the disjoint black witnesses. The product gives exponent `3 × 5/48 = 5/16`. Combining it with `5/4` at a pivot gives the cutoff-depth weight `depth^(-15/16)`, leaving a positive dyadic margin of `1/16` in [the circular shell sum](../../KiwiLean/R404/TriangularPivotalShellSum.lean).
* [The simultaneous induction](../../KiwiLean/R404/TriangularFourInduction.lean) controls both reflected parameter intervals. At radius `x` first use the induction hypothesis through `x/2` to bound every three-arm test, then apply [the finite Russo bootstrap](../../KiwiLean/R404/TriangularArmBootstrap.lean). The annular coefficient `H` depends only on the critical envelope and initial four-arm constant. The perturbation radius is chosen **after** replacing that constant by `H³`; no unknown bound at scale `x` enters its own estimate.

## The ordinary trial ratio

[The disjoint split](../../KiwiLean/R404/TriangularOrdinarySplit.lean) gives a small-box arm and an independent annular test from a single source arm. [The lower bound](../../KiwiLean/R404/TriangularOrdinaryDiskLower.lean) for a disk of radius `a` reaching radius `b` costs a constant times `(a/b)^(5/48)`. It uses a point estimate at the fixed physical radius `10 b`; it does not evaluate a nonuniform convergence statement at a moving radius. This proves positivity at fixed annuli for all sufficiently small outer scales.

[The upper estimate](../../KiwiLean/R404/TriangularOrdinaryTrialRatio.lean) controls the enlarged starting box of lattice radius `8 H + 2` at the same cost for `a = H/(4 R)`, where `H` now denotes the history scale. [The history-scale calculation](../../KiwiLean/R404/TriangularOrdinaryArmRatio.lean) verifies the needed range simultaneously at every trial, so the quotient supplies exactly the arm-ratio input to the inside-out coupling.

`microscopicArm_from_four` and `annulusLower_from_four` use the four-arm input alone. `multipoint_eq6_of_four_circuit` still takes the ordinary circuit estimate and macroscopic joint-test limit in addition to the four-arm input. These are not proofs of the full cluster profile.

## Pinned optional replay

After [the critical replay](README.md) in a fresh checkout, keep `TAU_STAGE` set and run this from `formalization/`:

```bash
lake env python3 optional/r404/check-bootstrap.py
```

[The delta manifest](bootstrap-manifest.json) pins the critical manifest and 40 more modules (609 Kiwi modules in total). [The audit](audit-bootstrap.lean) prints the remaining inputs, endpoint types and axioms. The default build and toolchain are unchanged.
