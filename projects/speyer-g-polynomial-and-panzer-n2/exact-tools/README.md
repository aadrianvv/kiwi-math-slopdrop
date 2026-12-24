# Exact formulas and a mode-of-proof obstruction

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/p2i.md)

- [Line-color additivity](line-color.md): signed exact identity, with smaller factors, not coefficientwise positivity for the correction.
- [Full first-line geometry](full-two-ray.md) and [the actual positive quadrant from two sweeps](two-sweeps.md): exact two-flat multiplicities, with an explicit negative *subtotal*.
- [Failure of universal cubic ray tests at every mark](mark-obstruction.md): an infinite graphic family; neither orientation admits the stronger raywise criterion. This does not assert a negative actual deletion–contraction correction or a negative polynomial coefficient.

The ranking entry for this group (P2i) also covers the two conditional gluing tools in [structured-abstract](../structured-abstract/README.md): the [disjoint-cap transfer](../structured-abstract/disjoint-cap-transfer.md) (an exact signed indicator and valuation identity) and [marked tree gluing](../structured-abstract/marked-tree-gluing.md) (marked inequalities pass through 2-sums under explicit port hypotheses).

## What is proved, what is conditional

* **Unconditional exact identities.** Line-color additivity (1) and its two-label form (2) for any connected matroid and any simple rank-two set of at least three points (form (2) when the complement spans); the projected support function and the two-flat multiplicity of the full first line; the positive-quadrant two-sweep formula; the disjoint-cap indicator identity and its signed valuation transfer for the abstract pure and rank-three distinct-plane constructions; the 2-sum transfer of $`\Delta_e`$.
* **Obstruction.** An explicit infinite graphic family on which the real relaxation of the spanning-circuit certificate of [low-rank.md](../proofs/low-rank.md) (primal ray test) and its dual fail at every mark. It says nothing about the sign of any actual coefficient; the matroids are graphic, so their $`g`$-polynomials are already known to be nonnegative.
* **Conditional.** Marked tree gluing transfers a marked inequality only when that inequality has been established for the block and the port hypotheses hold. The disjoint-cap transfer does not identify the caps with the local 2-sum factorizations of the working drafts ([CORRECTIONS.md](../CORRECTIONS.md), row "Pure/mixed abstract hyperplane-interface"). None of these files proves a positivity statement for a new class of matroids.

## Prior work and what is new

Ingredients that are not new: valuativity of $`(-1)^{c(M)-1}g_M`$ on indicator functions of matroid polytopes (Speyer, arXiv:math/0603551; Fink–Speyer, arXiv:1004.2403; Fink–Shaw–Speyer, arXiv:2411.19521v2, §1 eq. (1.3) and §§6–7); the permutahedral formula and Chern-fan weights (FSS v2, Thms 3.6, 3.8); the 2-sum rule $`g_{A\oplus_2B}=g_Ag_B/t`$ (Fink–Speyer, Thm 9.3); principal extensions, Higgs lifts and the rank description of base polytopes (standard). Searches of arXiv, Zenodo and the web (December 2026) found no earlier statement of the line-color identity, the two-ray multiplicity formulas, the disjoint-cap transfer or the ray-test obstruction. What these files add is the identities and the obstruction themselves, as proof tools.

## Reproducibility

The notes use no computation. Sanity replays: [checks/REPLAY.md](checks/REPLAY.md) (line-color formulas on all connected matroids with at most seven elements and on random binary lines; obstruction covers at every mark for t = 4, 5; marked 2-sum step). The scripts named inside the notes are not in the repository.
