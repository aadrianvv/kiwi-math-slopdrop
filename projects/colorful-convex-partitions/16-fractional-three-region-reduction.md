# A sufficient fractional 2+3+3 test

> **Verification campaign (2026-12):** VERIFIED as a conditional implication (the unequal (2,3,3) endpoint is a hypothesis, not proved) — [report](../../review/reports/p1e.md)

**Theorem.** Take the three-dimensional stocks A=8(k−2), B=6, C=D=5, k≥3, in general position. Suppose there are positive smoothing scales tending to zero, on each of which one can partition the smoothed measures into three convex regions with weights q=(2,3,3). Require total mass kq_i and A mass (k−2)q_i in region i, and require the three values

```math
F_i=(B_i-q_i)_+-(C_i-q_i)_+-(D_i-q_i)_+
```

to agree. Then the original finite input has a colorful partition obtained by refining regions of respectively two, three, and three groups.

**Sign lemma.** This implication uses only the sign/cap constraint, which actually holds for any positive real q_i summing to eight with each pair summing to at least five. Each region has minor mass 2q_i, so at most one minor color exceeds q_i in that region. A common positive value of F_i would require more than eight B mass in all three regions together. A common negative value would require each region to overfill C or D, but neither five-unit color can overfill two regions because their two caps sum to at least five. Thus the common value is zero and every color obeys every cap.

**Discrete rounding at (2,3,3).** Choose subsequences on which the fractional allocations and the pairwise separators converge. The allocations support integer flows with exact quotas: for A send each point to one region with demand (k−2)q_i; for the minorities send each point through its color node in one region, imposing per-color capacity q_i and total demand 2q_i. The limiting fractional allocation is feasible, so both flows have integral solutions. The pairwise limiting planes weakly separate the assigned sets. An intersection of hulls would give an intersection of the hulls of disjoint affinely independent boundary subsets, impossible. Each region's color bounds give combinatorial feasibility in its own group count. Apply the already proved [prime group theorem](02-prime-groups.md) at counts two and three.

**What existence is proved.** The sign lemma applies all along the straight segment from (8/3,8/3,8/3) to (2,3,3). The equal-share endpoint is attained by [Akopyan–Avvakumov–Karasev, Theorem 7.1](https://arxiv.org/abs/1804.03057), equalizing total mass, A mass and one continuous cell functional. Those shares are not integer quotas, and that theorem does not supply the unequal endpoint. The theorem here is only the conditional implication above; there is no assertion of a universal 2+3+3 split.

## Prior work and what is new

- **Not new.** Network-flow integrality and the limiting-separator step of the [common rounding argument](README.md#two-common-elementary-steps) (after Blagojević–Rote–Steinmeyer–Ziegler, [arXiv:1705.03953](https://arxiv.org/abs/1705.03953), §§2–3); the prime-count theorem [02](02-prime-groups.md) at counts two and three; for the remark on existence, the equal-share theorem of [Akopyan–Avvakumov–Karasev, Theorem 7.1](https://arxiv.org/abs/1804.03057) and, for unequal shares in the plane, Bespamyatnikh's prescribed-ratio result (both discussed in [PRIORITY.md](PRIORITY.md)).
- **New here.** The sign lemma for unequal quotas and the resulting conditional reduction of the eight-group saturated stock to an unequal three-region fractional partition. No earlier statement was found (see the report).
- **Reproducibility.** No computation is used.
