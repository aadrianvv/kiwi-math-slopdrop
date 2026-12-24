# Lean handoff for Dot

Start from this commit on `work-lean`. Its parent `30a76ae4a` on
`work-research` is the latest checked checkpoint. The nine new Lean
files in this handoff are drafts. Run a fresh build, strict compilation
and kernel replay before adding them to the progress script. None of the
three ranked statements below is closed. Publish completed entries
selectively on top of current main. The last release was `3337e9de6`.

## 7 · R404 · Stauffer profile

Read [the optional adapter](../../optional/r404-absolute-arm/README.md)
and start with `ranked_from_ring_tests`. Two comparisons remain open,
stability of the ring experiment and simultaneous component counts and
crossings at arbitrarily small cutoffs. The two-sided disk four-arm
bound is proved. The four new Corridor files explore the second
comparison. Use a single intermediate rim with O(1/δ) cells. Two
separate long connections reaching one cell should force four arms,
so the 5/4 bound should leave O(δ^(1/4)) after summation. Then read
components by connectivity through gates and separation between gates.
Check CorridorRead first for unfinished work.

## 12 · R007 · Graphical partitions and dominance

[Exponents](../../KiwiLean/R007/Exponents.lean) proves all four log
rates with the continuous Gaussian persistence exponent. The positive
Gaussian survival prefactor is proved. The partition prefactors in
equivalent.md remain open. CuspSandwich, RateSlepian and NumericalRate
derive 1/(4√3) ≤ θ ≤ 1/4. Next try exact-power lower bounds via
FiniteBlockPrice, LocalRandomizedMoment and FiniteReferenceScalar.
Control block errors with summable margins, then handle finitely many
early cuts by shifting one geometric coordinate at fixed cost.

## 34 · R420 · Natural reconstruction

See [P26b scope](../../P26b-SCOPE.md) and OddSign. The generic version
is done. For natural coordinates the odd-dimensional primitive sign
remains. InertiaUpdate and RawInertia develop the rank-one change and
continuity of the form on homogeneous representatives. Next try
continuation across a circuit wall. Prove the common wall form has
the smaller rank and bound the rank change by one. Circuit bounds
classes annihilated off the circuit. Showing kernel classes have this
support remains a separate step.
