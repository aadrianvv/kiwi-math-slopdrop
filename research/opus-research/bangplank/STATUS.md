# Bang's affine plank conjecture: already settled in the literature

*AI-generated research note, not peer reviewed.*

**Question** (T. Bang, *A solution of the "plank problem"*, Proc. AMS 2 (1951), 990–993). If finitely many planks
\(P_i=\{\ell_i\le f_i\le u_i\}\) cover a convex body \(K\subset\mathbf R^d\), is
\(\sum_i (u_i-\ell_i)/(\max_K f_i-\min_K f_i)\ge 1\)? The statement was taken from the 2026 sources below, not from
Bang's paper itself.

**Verdict: SOLVED (yes, for every convex body, dimension and number of planks), by prior work. Nothing new is claimed here.**

The proof is in *Bang's conjecture is true*, contributed by A. Balitskiy and D. Krachun,
[hexagon:2612.01526](https://hexagonmath.org/2612.01526) (v1 12–13 December 2026, v2 18 December 2026; the extracted text of
the two versions differs only in the version stamp). The contributors state that an AI system found the proof and that they
have read and understood it. It is not refereed. A
[Lean development](https://github.com/a-balitskiy/Bang-s-conjecture-Lean-verification) accompanies it.
As late as February 2026, [Bakaev–Yehudayoff](https://arxiv.org/abs/2602.20290) described the conjecture as open
(they prove the lower bound \(2/(1+\sqrt d)\)).

Work on the problem stopped here, since every fallback target (three planks, triangles, simplices, the plane) is a special case
and a counterexample is impossible.

## What was checked

**The written proof, line by line.** No gap was found. The structure, with the points tested:

1. With \(\theta_i=(f_i-\ell_i)/(u_i-\ell_i)\), each plank gets three functions \(-\theta_i,\ 1,\ \theta_i-1\). They sum to 0, and
   their maxima over \(K\) sum to \(1/p_i\), where \(p_i\) is the relative width.
2. For a word \(\sigma\in\{-,0,+\}^n\), \(H_\sigma(x)=\max_K\sum x_iY_{i,\sigma_i}\) and \(W_\sigma=\int e^{-H_\sigma}\) over a box
   (side \(T\) at signs, \(\infty\) at zeros). For a cover, \(W_\omega\to\infty\) for each word \(\omega\) without zeros. This uses
   separation of the convex image of \(K\) from the open orthant, so convexity of \(K\) is needed.
3. Log-concavity of the truncated integral gives, for every word and vector,
   \((A\cdot v)^2/W\ge\sum_i B_iv_i^2+\sum_{i\ne j}A_{ij}v_iv_j\) (their (5.1)). The delicate point is that the second-order expansion
   holds only for corners \(a\ge0\). Monotonicity of the gradient between \(tv^+\) and \(tv^-\) handles this correctly.
4. Taking \(v_i\) to be the line sums \(D_ig\) of one array \(g\), the \(A_{ij}\) terms become squares on 3×3 slices, and the \(B_i\)
   terms are nonnegative on each line and equal \((D_ig)^2/p_i\) on the line through the zero word.
5. A symmetric linear system chooses \(g\) so that only the zero word and the complete words remain on the left.
   Solvability needs only that \(r\) is orthogonal to the kernel, and the sign \((-1)^{n+1}\) is right. Cauchy–Schwarz gives
   \(1+\sum_\omega 1/W_\omega(T)\ge 1/\sum_i p_i\) for any planks of positive width. Let \(T\to\infty\) for a cover.
   Zero-width planks follow by thickening.

**The Lean development, by reading only.** At commit `016cdcaf09c082af5c47c649c226684255a1374d` the formal statement
(compact convex set with nonempty interior in \(\mathbf R^d\), nonconstant affine \(f_i\), \(\ell_i\le u_i\), pointwise cover)
matches the conjecture. A text search finds `sorry` only in the statement file `Challenge.lean`, and no declared axioms. The
authors' own log reports only the three standard axioms. It was **not compiled here**; Lean is not installed.

**A numerical check** of steps 3 and 5 for two planks and random triangles (a sanity check, not part of any proof):

    python check_word_inequalities.py      # needs mpmath; takes a few minutes at most

Expected output:

    least normalised eigenvalue in (5.1), 6000 words: -2.90033e-98
    least slack in (6.3), 1500 plank pairs:           0.159939

The first number is zero up to rounding at 100 digits. At 30 digits it reads -5.4e-6. That is cancellation between
quantities near 5e25, not a violation.

## Consequence for this repository

`research/major-open-problems-2026-12-16/geometry/bang-affine-plank-equality-strictly-convex-and-smooth.md` relies on this
theorem and credits it. That note concerns only the equality case, and was read but not refereed here. The equality case for
general (nonsmooth, not strictly convex) bodies is not addressed by the manuscript. It is a different question from the one
assigned.
