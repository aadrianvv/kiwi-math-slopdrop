# t-gardner: survey of the open problems in Gardner's *Geometric Tomography*

*AI-generated research draft, 25 December 2026. Not peer reviewed.*

**Verdict: no problem on the list closed.** One partial result, on Problem 9.4, is in
`../shadow-petty-compact/PROOF.md`. The book itself was not available, so wordings come from
[update 3.0](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf) and papers that quote it. The AMS Notices and AIM pages
refused automated access and were left alone.

| Problem | Idea / outcome |
|---|---|
| 9.4 (affine quermassintegrals, compact sets) | Worked on. Hyperplane case proved by transport, then found to be already in arXiv:2612.37526 (Abas, Dec 2026). New here as far as found: equality for lines, domination by one convex body, exponent −(k+1) for all k. Open: 2 ≤ k ≤ n−2 |
| 2.8 (as understood: finite direction set determining planar convex bodies among measurable sets) | Exact wording not seen. Experiment below; no proof idea |
| RYZ Question 10 (constant inner section function and constant brightness) | Perturbation computation below; no counterexample near the ball in the case tested |
| 2.1 (seven directions in general position in E³) | No idea. A finite reflection group W gives pairs with equal X-rays in all root directions; for H3 at most 6 of the 15 roots have no three coplanar, which matches the bound 7. Other examples would need a non-reflection structure, which looks heavily overdetermined |
| 4.4 (Π_i²K homothetic to K) | Such K are critical points of V_{i+1}(Π_iK)/V_{i+1}(K)^i. By a formal second variation the ball is a strict local minimum for i<n−1, and the functional is unbounded at degenerate bodies, so no second critical point is forced |
| 3.1/3.2 modified (k ≥ 3), 3.9, 8.6–8.7, 9.5 | Read in the update and repo; no new idea, not worked on |
| 1.1, 1.5, 2.2, 5.2, 5.6, 8.9(ii),(iii) | No idea, or wording not available |

## Problem 9.4: why the methods stop for 2 ≤ k ≤ n−2

* **Steiner symmetrization can go the wrong way.** Three thin parallel segments over a=−1,0,1, the outer two shifted by c, have
  shadows whose integral over a long range of slopes is smaller by c²/2 than after symmetrization. For k ≥ 2 the shadow is a
  sum over slices, and adding a large constant slice puts the power −n in this linear regime.
* **Passing through (k+1)-dimensional shadows** loses information: only the exponent −(k+1) survives.
* **Direct transport for d=n−k ≥ 2.** With any probability densities g_H on H=F^⊥, ∫m|P_FK|dF is at least the integral over K of
  ∫m(F) g_H(P_H∇ψ) det(D²ψ|_H)dF. For m constant, g_H(z) ∝ (1+|z|²)^{−(n+2)/2} and Hölder appear to give the sharp bound with
  exponent −n/2 (sketch only, not written out). For general m one needs g_H adapted to m; none was found.

## Problem 2.8: experiment (floating point)

`problem28_lp.py` looked for signed measures on a 29×29 grid with zero line sums in the first m of the directions (1,0), (0,1),
(1,1), (1,−1), (2,1), (1,2), (2,−1), (1,−2), nonnegative on a random lattice polygon and nonpositive outside.

| m | polygons tried | not unique |
|---|---|---|
| 4 | 7137 | 614 |
| 5 | 5507 | 1 |
| 6 | 4517 | 0 |
| 7 | 3099 | 0 |
| 8 | 2089 | 0 |

This is weak evidence that a richer finite set might determine convex bodies among measurable sets. The sample is small and biased.

## RYZ Question 10, n=4, bodies of revolution (formal second order)

With support function 1+εo+ε²e, o=s·w(s) odd, s the cosine to the axis, and y=(w')², eliminating e gives the **linear** equation

    s²(1−s²)²y'' + s(1−s²)(4−13s²)y' + (2−25s²+35s⁴)y = const,

with homogeneous solutions s^{-1}(1−s²)^{-2} and s^{-2}(1−s²)^{-3/2}. The solution regular at s=0 has positive Taylor
coefficients in the 400 terms computed, growing like those of (1−s²)^{-2}, so it is singular at the pole. No smooth second-order
counterexample of this type is therefore expected. This was checked symbolically and numerically, not proved, and says nothing
about bodies far from the ball.
