# Rank-six quartic: verification update

> **Verification campaign (2026-12):** GAP-OPEN (group P2g; proposed, not cleared) — [report](../../../review/reports/p2g.md)

**Candidate proof, not an independently cleared theorem.** This note records the 9 December follow-up audit of the rank-six quartic. It does not change the status of the balanced antepenultimate draft, assert a rank-seven result, or extend the conjecture to arbitrary rank.

## What was checked

- **Signed terms and coverage.** With no rank-three cocircuit, an upper component above a terminal flat of rank h has rank at least 4 minus h: it contains an original cocircuit. Under the corrected [Fink–Shaw–Speyer signed formula](https://arxiv.org/html/2411.19521v2#S4), the only negative terminal splits are 2+2 at rank two, 1+2 at rank three, and 1+1 at rank four. Completing either component sends these to ranks (4,4), (4,5), and (5,5), respectively. A rank-two terminal cannot compete for a rank-five receiver. The rank-three-cocircuit branch is separate and uses signed cap subtraction, including the opposite sign at a pooled disconnected two-port endpoint.
- **Mixed deletion.** The detailed [calculation below](#mixed-deletion) addresses the earlier threshold, boundary-factorization and pushforward obligations at draft level. The printed threshold-gap sign is unchanged.
- **Simultaneous weights.** In the spanning rank-five-join branch, the physical-center case uses one basis made from the shared line and two quotient directions on each side. In the virtual-center case, the five-line restriction forces at least five fixed basis elements on the relevant negative cones, precluding two independent exchanges. In the two-block cases, each dedicated singleton receiver has only its specified competing donor; the ordinary charge is subtracted before the surplus is reused. The [case map](rank-six-audit-map.md) retains the full dependencies.
- **Rank-four seed.** The free point adds a plane on the common line. The plane and incidence corrections cancel exactly, so the two-unit surplus in the 3+3 seed is unchanged. The cancellation is written out in the [actual-line calculation](speyer-quartic-actual-line-and-through-twenty-one-2026-12-03.md).

## Mixed deletion

Let U map strongly onto V on the same ground set. Let e be a nonloop on the right, and assume deleting e preserves ranks on both sides. Write Delta for the top quotient Chern class representing the Bergman class (zero for a loopful matroid). Apply the fixed-point pushforward of [Berget–Eur–Spink–Tseng, §4](https://arxiv.org/html/2103.08021#S4) to the product of the total quotient Chern class of U with Delta for V. Set the equivariant coordinate of e to zero.

With the old elements ordered, as long as greedy on V selects e, greedy on U does too: spanning on the left implies spanning on the right. Throughout that part the specialization of the U factor is the contraction factor. Once V stops selecting e, its top quotient product contains the zero coordinate. The single jump at the right pivot therefore gives the total quotient Chern class for U/e times Delta for V−e: the extra right pivot root cancels the pushforward denominator.

Expand the quotient-root factor from U/e relative to U−e. Its right-pivot part multiplied by Delta for V−e is Delta for V/e. The remaining part is the threshold-gap divisor from the [main comparison note](speyer-all-rank-penultimate-large-cocircuits-2026-12-03.md), multiplied by the old classes. This divisor has coefficient one on old right flat rays spanning e on the right but not the left, and zero otherwise. On each contributing ray the left quotient Chern class splits into the restriction and contraction factors by BEST Proposition 5.3. The right Bergman star likewise splits into the corresponding right minors. The resulting mixed products have nonnegative degrees by [BEST Proposition 7.4](https://arxiv.org/html/2103.08021#S7.SS2) and positivity of stable intersections of effective weights. Thus the two ordinary branches are a lower bound; the gap vanishes for U=V.

## Release status

The rank or corank at most six claim has a candidate argument for the remaining quartic, with the repairs above and a checked inventory of negative term types. This is not a line-by-line sign-off of the integrated proof. Keep it under **Proposed**, separate from the independently checked lower-rank cubic, quadratic, nominal penultimate and Panzer results. Finite catalogues do not certify the universal quartic claim.
