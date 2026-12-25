# Territory: Brezis, "Some of my favorite open problems" — survey and status

AI-generated research draft. Not peer reviewed. 25 December 2026.

Source: Rend. Lincei Mat. Appl. 34 (2023) 307–335 ([file](https://ems.press/content/serial-article-files/40170)), read in full (statements).

**Result obtained:** Open Problem 8.1 (is the gradient of the total variation denoising minimizer in BV?): yes for 2 ≤ N ≤ 7. See
[tv-gradient-bv/PROOF.md](../tv-gradient-bv/PROOF.md). N ≥ 8 (possible singular level sets) stays open, so the problem as printed is not fully closed.

## State of the whole list

"Settled" means that a paper states it. Only abstracts or titles were read, unless noted; most are unrefereed 2026 preprints and nothing was checked.

| Problem | State found | Reference |
|---|---|---|
| 1.1 small λ, critical exponent in the 3-ball | settled | arXiv:2503.06904, 2612.30800, doi 10.1142/S0219199726400031 |
| 2.1 uniqueness of all GL critical points on the disk | no solution found; no idea | — |
| 2.2 minimality of the radial GL solution | settled, yes | arXiv:2608.15957, 2609.35398 |
| 2.3 p-GL, ε → 0 | minimizers with p > 2 settled; critical points not found settled, no idea | arXiv:2611.20250 |
| 2.4 entire GL solutions are radial? | claimed, no (ResearchGate only) | doi 10.13140/RG.2.2.30553.68961 |
| 2.5 finite potential energy | settled, yes | arXiv:2607.17490, 2609.19020 |
| 3.1 harmonic maps from the disk, only two? | settled, yes | arXiv:2606.08648 |
| 4.1, 4.2 continuous harmonic extension | settled, yes | arXiv:2612.30079 |
| 4.3, 4.4 regularity of relaxed minimizers | abstract of 2612.30079 claims only 4.1 and 4.2; the full paper must be read before working on them | arXiv:2612.30079, 2611.07414 (axial classes) |
| 5.1 | settled | arXiv:2605.24626, 2606.15713 |
| 5.2 | settled | arXiv:2611.35920 |
| 5.3 | settled | arXiv:2605.24626 (abstract: δ → 0 constant) |
| 5.4 minimal W^{1/p,p} energy of degree d | settled for p < 4; larger p partly in earlier repository notes; no new idea | arXiv:2606.15713 |
| 5.5, 5.6 | settled | arXiv:2612.23661; 2607.23598, 2607.25862 |
| 5.7, 5.8 | trivial as printed (yes, no): the process may depend on f, so one far coefficient corrects each partial sum | observed in arXiv:2607.23598 |
| 5.9 distance between homotopy classes | settled, yes | arXiv:2606.29382 |
| 5.10 VMO fixed points | settled | arXiv:2606.15670 |
| 6.1 | settled by examples | arXiv:2609.06673, 2612.08423 |
| 6.2 | settled, no: any number k ≥ 2 of blow-up points in convex domains, N ≥ 10 | arXiv:2612.26789 |
| 7.1 | settled, no | arXiv:2610.35882 |
| **8.1** | **no earlier solution found; proved here for N ≤ 7** | [tv-gradient-bv](../tv-gradient-bv/PROOF.md) |
| 9.1–9.3 | settled by the Γ-convergence papers as their abstracts describe them (the constants and bounded-domain hypotheses were not compared with Brezis's wording) | arXiv:2608.18414, 2610.07001, J. Funct. Anal. 2025 (10.1016/j.jfa.2025.111106) |
| 10.1 isoperimetric profile of the cube | N = 3 settled; f_N = 1 near 1/2 treated in Math. Ann. 2023 (10.1007/s00208-023-02765-w, title only); explicit formula for N ≥ 4 not found; no idea | arXiv:2610.08644 |

## Open leads for a successor

1. **8.1 for N ≥ 8.** The proof needs only this: along a chart near a singular level hypersurface, the Lipschitz constant (in the volume label σ) of the
   pair (leaf speed η, slope G) is integrable in σ. It is of the type ∫(|A|³η³ + |A|η|∇η|²) over the leaf. Heuristics: finite for isolated singularities modelled on strictly
   stable, strictly minimizing cones (|σ|^{−2/3} for the Simons cone in ℝ⁸, so an ℝ⁸ theorem under a cone hypothesis looks feasible);
   borderline for cones that are only stable. The stability inequality alone gives ∫|A|²η², one power of |A| too weak.
   Quantitative stratification (|A| in weak L⁷) controls the tangential second derivatives but not η.
2. **Dead end for 8.1:** a purely local estimate (on a ball where all leaves are regular graphs) looks false (heuristic, no worked example): bands of width w can have
   |∇u| of order 1 at their edges on short arcs. The estimate |∇u| ≤ C w needs a complete component of the level set.
3. **2.1, 2.3 (critical points), 5.4 (p > 4), 10.1 (N ≥ 4):** no mechanism seen; not attempted.
