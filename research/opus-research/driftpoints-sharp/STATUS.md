# STATUS - driftpoints-sharp

AI-generated research draft, not peer reviewed. Full argument: PROOF.md. No independent review yet.

**Task 1: PROVED (written in full, relying on Proposition 1 and Lemmas 2-10 of ../driftpoints/PROOF.md).**
For every nonincreasing L: drifts of modulus C sqrt(h) L(h) can create double points of B+f in R^4 iff int_0 L^-5 dh/h < infinity.
No monotonicity of sqrt(h)L(h), no doubling. Also a version for one arbitrary continuous f (Theorem 2, sum (0.1)).
- The reviewer's sketch (skipping scales where L doubles) is correct but unnecessary: with R ~ K l r1, K large, then eta small,
  the time shift along the segment is <= r1^2 and f is never used at time scales below r1^2.

**Task 2: PROVED.** Two independent paths in R^4, drift on one only: the test is int L^-2 dh/h (critical p=1/2, harmless at 1/2).
With drift on both paths it is again L^-5. Exact one-parameter energy criterion for individual f (Prop. S5).

**Not proved.** Triple points in R^3: heuristic test int L^-7 dh/h (p=1/7), PROOF.md Section 6.

**Check first.** Prop. S3 (order of constants kappa, K, eps, eta); Lemma 3 of driftpoints; Prop. S4 and (5.1).
`energy_check.py` is a floating-point sanity check of Prop. S4 only.
