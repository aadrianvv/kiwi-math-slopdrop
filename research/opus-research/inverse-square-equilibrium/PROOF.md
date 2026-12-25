# Inverse-square equilibrium configurations on the line are arithmetic progressions

*AI-generated research draft that has not been peer reviewed.*

**Source.** I. Benjamini (by proxy of O. Angel), Question 5 in *Open problems from Random walks on graphs and potential theory*,
ed. J. Sylvester, Warwick, 18-22 May 2015,
<https://warwick.ac.uk/fac/sci/maths/research/events/2014-15/nonsymposium/random/Openprobs.pdf>, Section 4. For a locally finite
configuration (a_n), n in Z, on the real line, "for example" with F(x,y) := |x-y|^{-2}, the system is in equilibrium if
sum_{i != n} F(a_i,a_n) sgn(a_i-a_n) = 0 for all n. *"If (a_n) is in equilibrium, is a_n = αn + β for all n and some α, β in R?"*

**Priority: NOT NEW.** The search made after this text was written found arXiv:2610.06944 (2026), *Equilibria of Inverse-Square
Repulsion on the Line Are Arithmetic Progressions*, whose title states this result. Its hypotheses and method were not compared with
the proof below, which was found without knowledge of it. No novelty is claimed.

**Verdict.** Yes, for the stated force |x-y|^{-2} (already answered in the literature, see Priority).

**Theorem.** Let ... < a_{-1} < a_0 < a_1 < ... be real, a_n -> ±∞ as n -> ±∞, and suppose that for every n the series
sum_{i != n} sgn(a_i-a_n)(a_i-a_n)^{-2} converges absolutely and equals 0. Then a_{n+1}-a_n does not depend on n.

(The converse is immediate by symmetry.)

**Not claimed.** Other forces F; conditionally convergent sums (both one-sided sums infinite, cancelling under some order of
summation); higher dimensions; stability. Terms on one side of a_n have one sign, so absolute convergence means that both one-sided
sums are finite, and this is the only reading in which the sum does not depend on the order. Labels are taken increasing (the force
condition does not depend on labels; for another labelling the conclusion is about the set of points).

## Proof

Write g_n = a_{n+1}-a_n > 0, φ(x) = x^{-2}, and for i<j
D_{ij} = a_j-a_i, D'_{ij} = a_{j+1}-a_{i+1} = D_{ij}+g_j-g_i,
c_{ij} = c_{ji} = (D+D')/(D² D'²) > 0, so that φ(D')-φ(D) = c_{ij}(D-D') = c_{ij}(g_i-g_j).
Let R_n = sum_{k>=1} φ(a_{n+k}-a_n) and L_n = sum_{k>=1} φ(a_n-a_{n-k}). Equilibrium says R_n = L_n < ∞ for all n.

**Step 1 (the gaps are harmonic).** Termwise, R_{n+1}-R_n = sum_{j>n}[φ(D'_{nj})-φ(D_{nj})] = sum_{j>n} c_{nj}(g_n-g_j) and
L_{n+1}-L_n = sum_{i<n}[φ(D'_{in})-φ(D_{in})] = sum_{i<n} c_{in}(g_i-g_n), absolutely convergent. Subtracting,

    sum_{j != n} c_{nj}(g_n-g_j) = 0 for every n, absolutely convergent.                         (1)

**Step 2 (neighbouring gaps are comparable).** Fix n, g = g_n, x_k = a_{n+1+k}-a_{n+1}, y_k = a_n-a_{n-k} (k>=1). Then
R_{n+1} = sum x_k^{-2}, R_n = g^{-2}+sum (x_k+g)^{-2}, L_n = sum y_k^{-2}, L_{n+1} = g^{-2}+sum (y_k+g)^{-2}.
From R_{n+1}+L_n = L_{n+1}+R_n,

    sum_k [x_k^{-2}-(x_k+g)^{-2}] + sum_k [y_k^{-2}-(y_k+g)^{-2}] = 2g^{-2}.

All terms are positive, so t = x_1/g = g_{n+1}/g_n satisfies t^{-2}-(1+t)^{-2} <= 2. The left side is decreasing in t and equals
32/9 > 2 at t = 1/2; hence t > 1/2. The same holds for y_1 = g_{n-1}. Thus

    g_{n+1} > g_n/2 and g_{n-1} > g_n/2 for all n.                                               (2)

Let i<j. Then g_j < 2g_{j-1} <= 2D_{ij}, so D' <= D+g_j <= 3D; and g_i < 2g_{i+1} <= 2D'_{ij}, so D <= D'+g_i <= 3D'. Also
g_i <= D. Therefore

    c_{ij} <= 4D/(D²·D²/9) = 36 D_{ij}^{-3}.                                                      (3)

**Step 3 (energy identity).** Let η_n = h(a_n), h(x) = max(0,1-|x|/L). Only finitely many η_n are nonzero. Multiply (1) by η_n² g_n
and sum over n; the double sum over ordered pairs converges absolutely, so it may be symmetrised:
sum_{i<j} c_{ij}(g_i-g_j)(η_i² g_i-η_j² g_j) = 0. Since (x-y)(a²x-b²y) = (ax-by)² - xy(a-b)²,

    sum_{i<j} c_{ij}(η_i g_i-η_j g_j)² = E(L) := sum_{i<j} c_{ij} g_i g_j (η_i-η_j)²,              (4)

provided E(L) < ∞, which Step 4 shows.

**Step 4 (E(L) -> 0 as L -> ∞).** We have |η_i-η_j| <= min(1,D_{ij}/L), and η_i-η_j = 0 unless a_i or a_j lies in (-L,L).
Put w(r) = r^{-3} min(1,r²/L²) = min(r^{-3}, r^{-1}L^{-2}); w is decreasing and w(r) <= 27 w(3r). By (3),

    E(L) <= 36 sum_{m: |a_m|<L} g_m [ sum_{j>m} g_j w(a_j-a_m) + sum_{i<m} g_i w(a_m-a_i) ].

* j>m, D = a_j-a_m: for y in [a_j,a_{j+1}), y-a_m <= D+g_j <= 3D, so g_j w(D) <= 27 ∫_{a_j}^{a_{j+1}} w(y-a_m)dy. Summing over j,
  at most 27 ∫_{g_m}^∞ w.
* i<m, D = a_m-a_i: for y in [a_{i-1},a_i), a_m-y <= D+g_{i-1} < D+2g_i <= 3D, and g_i < 2g_{i-1}, so
  g_i w(D) <= 54 ∫_{a_{i-1}}^{a_i} w(a_m-y)dy. Summing over i, at most 54 ∫_{g_{m-1}}^∞ w, and g_{m-1} > g_m/2.

So the bracket is at most 81 W(g_m/2), where W(s) = ∫_s^∞ w equals L^{-2}(log(L/s)+1/2) for s<L and 1/(2s²) for s>=L.

At most one m with |a_m|<L has g_m >= 2L (its successor is outside (-L,L)). It contributes g_m W(g_m/2) = 2/g_m <= 1/L.
Let M be the set of the other m with |a_m|<L, and N = #M. If M is non-empty put u_m = g_m/(2L) in (0,1). The intervals (a_m,a_{m+1}),
m in M, are disjoint and lie in (-L,3L), so U = sum_M u_m <= 2. By concavity of -u log u,
sum_M u_m log(1/u_m) <= U log(N/U) <= 2 log N + 1. Hence

    sum_M g_m W(g_m/2) = (2/L) sum_M u_m (log(1/u_m)+1/2) <= (2/L)(2 log N + 2).

Finally sum_{i != 0}(a_i-a_0)^{-2} = 2R_0 < ∞ and every a_i in (-L,L) is within L+|a_0| of a_0, so N <= 1+2R_0(L+|a_0|)².
Thus E(L) <= C (1+log N)/L -> 0 with an absolute constant C.

**Step 5.** As L -> ∞, η_n -> 1 for each n. Each term on the left of (4) is nonnegative and at most E(L) -> 0, and tends to
c_{ij}(g_i-g_j)². As c_{ij} > 0, g_i = g_j for all i, j. ∎

## Remarks

The log-type test function (multiplying (1) by η²/g instead of η² g) would need recurrence of the network c, which is not
known a priori when the gaps may tend to 0. Testing against g itself puts the weight g_i g_j in E(L), which turns the sum into a
Riemann sum and removes the need for any lower bound on the gaps.

Priority: see the paragraph at the top. The proof has not been refereed.
