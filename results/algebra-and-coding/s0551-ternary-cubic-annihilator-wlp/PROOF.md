# Weak Lefschetz for every ternary Gorenstein algebra with a cubic relation

**Theorem.** Let $A=K[x,y,z]/I$ be a standard graded Artinian Gorenstein algebra over a characteristic-zero field. If $I_3\ne0$, then for a general linear form $\ell$ all maps $A_j\xrightarrow{\ell}A_{j+1}$ have maximal rank. In particular this covers every socle degree and every cubic relation, without a smoothness, reducedness, complete-intersection, generic-coefficient, or splitting hypothesis. The theorem does not assert strong Lefschetz or WLP when $I_3=0$.

## Proof by the cubic type

Pass to an algebraic closure, choose a nonzero $g\in I_3$, and factor it there. The cases below give the result for all possibilities. Since the algebra is finite dimensional, the finite simultaneous nonzero-maximal-minor conditions on $\ell$ define a nonempty Zariski open set and descend to the original characteristic-zero field (which is infinite).

| Cubic over the algebraic closure | Proof |
|---|---|
| Smooth irreducible cubic | [Relative compression and elliptic collinearity rigidity](lefschetz-smooth-cubic-weak.md) |
| Nodal or cuspidal irreducible cubic | [Normalization and multiplicative or additive residual fibres](lefschetz-singular-irreducible-cubic-weak.md) |
| Smooth conic times a line, tangent or secant | [Generic secants and the compulsory linear Koszul syzygy](lefschetz-line-conic-wlp.md) |
| Three distinct nonconcurrent lines | [Triangle elimination and rational Menelaus](lefschetz-triangle-wlp-integrated.md) |
| Three distinct concurrent lines | [Additive secants and the compulsory linear Koszul syzygy](lefschetz-concurrent-wlp.md) |
| Double line times a distinct line | [The doubled-line jet and a rational differential constraint](lefschetz-double-line-wlp.md) |
| Cube of one line | [Strong Lefschetz for the cubed-linear relation](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/lefschetz/lefschetz-ternary-cubed-linear-annihilator.md) |

Over the algebraic closure an irreducible conic is smooth, an irreducible singular plane cubic is nodal or cuspidal, and the remaining factorizations are exactly the line cases in the table. If embedding dimension is at most two one may instead apply the classical binary complete-intersection result.

## Prior results and scope

[Boij–Migliore–Miró-Roig–Nagel–Zanello](https://arxiv.org/abs/1302.5742) give the much broader reduction of the general codimension-three WLP conjecture to compressed algebras of odd socle degree; the reduction here preserves a specified **reduced cubic**. [Miró-Roig–Tran, JPAA 224 (2020), 106305, §3.2](https://csdlkhoahoc.hueuni.edu.vn/data/2020/2/1-s2_0-S0022404920300025-main.pdf#page=13) treat a specified binomial five-generator family with a cubic generator, not every ideal containing a cubic. Characteristic-zero complete intersections, small socle degrees, the [small-Sperner range](https://arxiv.org/abs/2406.17943), and the [three-peak range](https://doi.org/10.1112/blms.70142) are prior. The [triangle proof’s explicit infinite family](lefschetz-triangle-wlp-integrated.md#6-exact-scope-comparison) lies outside those particular ranges. Priority of the unrestricted cubic-annihilator statement remains provisional after targeted searches. The seven rows give **one** theorem, not seven ranked placements.
