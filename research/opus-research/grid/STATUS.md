# MO 491045: colouring the n x n grid with no 2x2 subgrid having both diagonals constant

*AI-generated research draft. It has not been peer reviewed.*

**Source.** https://mathoverflow.net/q/491045 (WRayn, 2025; still unanswered when checked through the
SE API on 2026-12-22, with one comment from the asker citing Joos–Mubayi for 2n/3+o(n)).
k(n) is the least k such that [n]x[n] can be k-coloured with no rows i≠i', columns j≠j' satisfying
c(i,j)=c(i',j') and c(i,j')=c(i',j).

**Verdict: PARTIAL / NOT SOLVED (work in progress).** The exponent is still between 1/2 and 3/4.
Nothing below improves either exponent yet.

## Literature
No published solution found. Searched (web, plus the earlier repo review in
review/reports/wave-46-5.md): generalized Ramsey (C4, 3 colours, linear), alternating 4-cycles,
matrices avoiding [[a,b],[b,a]]. Related but different: Joos–Mubayi arXiv:2208.12563; the grid
Ramsey problem of Conlon–Fox–Lee–Sudakov (it colours edges of K_n x K_n, which is a different object).

## Proved: reduction lemma (new, elementary, checked by hand)
Let K=F_{2^m} and G=(K,+)≅F_2^m. Call H: G x G -> [r] a **Q-colouring** if for all b,τ∈G and δ≠0,
NOT [ H(b,τ)=H(b+δ,τ) and H(b,τ+δ)=H(b+δ,τ+δ) ]
(that is, in the 2x2 "δ-square" with rows b,b+δ and columns τ,τ+δ, the two rows are not identical).
Let Sq(m) be the least such r.

**Lemma.** k(4^m) ≤ 2^m · Sq(m)^2.
Construction: rows (a,b)∈K^2, columns (x,y)∈K^2, t=y+ax+b, colour = (t, H(b,t), H(y,t)).
Proof: equal diagonals in t give (sum of four t) = (a+a')(x+x') = 0.
(I) a=a', so b'=b+δ with δ≠0. Then with z=y+ax and z'=y'+ax' we get z'=z+δ. The diagonal cells have t=τ and the
antidiagonal cells have t=τ+δ, so equality of the H(b,t) coordinate on both diagonals says
H(b,τ)=H(b+δ,τ) and H(b,τ+δ)=H(b+δ,τ+δ), which Q excludes.
(II) x=x', so y'=y+δ with δ≠0. The same argument with p=b+ax in place of b, applied to the coordinate
H(y,t), gives a contradiction.
Products: Sq(m1+m2) ≤ Sq(m1)·Sq(m2), using coordinatewise colours.
Hence k(n) = O(n^{1/2 + log2(Sq(m))/m}) for every fixed m. To beat 3/4 we need Sq(m) < 2^{m/4} for some m.

## Numerical (SAT, exact for the instances stated; scripts in scripts/)
- Sq(m)=2 for m=2,3,4 (q_sat.py). With m=4 this gives exponent 3/4 again, which only ties the earlier
  construction.
- Linear ansatz H(b,τ)=Ψ(τ)b with Ψ(τ)∈F_2^{r x m}, equivalently a codim-r subspace W_τ per point with
  τ+τ' ∉ W_τ∩W_τ' (the "W-problem"): r=1 is feasible for m≤4 and UNSAT at m=5; r=2 is feasible at m=5,6
  (w_sat.py, wsym.py). To beat 3/4 we would need r=2 at m≥9 or r=3 at m≥13; these runs are in progress.
- The relaxation "sum of the four H values = 1" (a linear system over F_2) is consistent for m≤3 and
  inconsistent at m=4 (lin.py).
- Local search for Q with 3 colours at m=5: no solution found (inconclusive).

## Dead ends (reason)
- Random or greedy colourings: a cell has about n^2/k forbidden constraints, so these need k ≳ n.
- Product colourings c1 x c2: they fail unless c1 is a Latin square, which gives linear k.
- Bilinear second coordinate (as in the earlier construction): Chevalley–Warning forces r ≥ m/2, so
  exponent 3/4 is the best possible there. A single merged nonlinear coordinate in the sum-of-four
  relaxation forces bilinearity (b→L_b must be affine), so that route ends in the same place.
- Algebraic choices of W_τ (Singer-cyclic, trace or inverse maps): character-sum heuristics give
  failure unless codim ≳ m/2.
- Counting (pairs, the trace identity, the Fourier sum over squares) gives nothing beyond sqrt n, or beyond 2
  colours for Q.

## Current obstacle
Each colour class of a Q-colouring is free of "δ-squares" {b,b+δ}x{w,w+δ}. So Sq(m) ≥ 1/d(m), where
d(m) is the largest density of such square-free sets in F_2^m x F_2^m. Whether d(m) is exponentially small
seems to be open, as it is for corners (best corner-free construction (3.39/4)^n per
Christandl–Fawzi–Ta–Zuiddam; upper bound 4^{n-o(n)}). So this route ties the exponent question to
open additive-combinatorics problems. No lower-bound idea beyond sqrt n has been found.
