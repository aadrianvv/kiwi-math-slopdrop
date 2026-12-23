**Verdict: Problem 7.54 PARTIALLY answered.** The coefficients *are* uniformly bounded by an absolute constant (proved here, constant 10.82, all n, all degrees). The bound 1, which is what the problem literally asks, is proved here only for n ≤ 400 (all degrees; computer-assisted) and, for every n, for the coefficients of t^k with k ≤ 2n. For n > 400 and k > 2n it remains open.

*AI-generated research draft. Not peer reviewed.*

# Coefficients of the iterates φ_tⁿ(−1), φ_t(z) = e^{tz} − 1

## Source question

W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, [arXiv:1809.07200](https://arxiv.org/pdf/1809.07200#page=178), Problem 7.54 (P. J. Rippon), printed p. 177:

> Let φ_t(z) = e^{tz} − 1, φ_t¹ = φ_t and φ_t^{n+1} = φ_t ∘ φ_tⁿ for n ≥ 1; it follows that φ_t¹(−1) = e^{−t} − 1 = −t + t²/2! − …, φ_t²(−1) = e^{t(e^{−t}−1)} − 1 = −t² + … etc. Are the coefficients in these formal power series for {φ_tⁿ(−1)}_{n=1}^∞ uniformly bounded by 1 in modulus?
>
> **Update 7.54** No progress on this problem has been reported to us.

## Notation and results

x_0 = −1 and x_{n+1}(t) = exp(t x_n(t)) − 1, so x_n(t) = φ_tⁿ(−1). Each x_n is entire in t. Write x_n(t) = Σ_k a_{n,k} t^k.
For a function u on |t| = ρ let M_ρ[u] be its mean with respect to dθ/2π, and u⁺ = max(u,0).

**Theorem 1.** |a_{n,k}| < 10.82 for all n ≥ 1 and k ≥ 0.

**Theorem 2** (computer-assisted)**.** For 1 ≤ n ≤ 400: a_{n,n} = −1, and |a_{n,k}| < 1 for every k ≠ n.

**Proposition 3.** (a) a_{n,k} = 0 for k < n and a_{n,n} = −1 for every n; so "bounded by 1" has to include equality and no constant below 1 is possible.
(b) There are rationals h_0 = 1, h_1 = −1/2, h_2 = −1/3, h_3 = −1/24, … with a_{n,n+m} = −h_m whenever 0 ≤ m ≤ n.
(c) If (1/2π)∫|x_n(e^{iθ})|² dθ ≤ 1 + Σ_{0≤m≤n} h_m², then |a_{n,k}| ≤ 1 for every k outside n ≤ k ≤ 2n.

**Theorem 4** (one small computation)**.** |h_m| < 0.77 for all m ≥ 1. Hence |a_{n,k}| < 1 for **every** n ≥ 1 and all n < k ≤ 2n.

So what is left open is exactly the range n > 400, k > 2n.

**Not claimed.** The bound 1 for n > 400 and k > 2n is not claimed, not even for all sufficiently large n. The constant 10.82 is not claimed to be near optimal. Theorems 2 and 4 depend on floating-point ball-arithmetic programs and on the stated accuracy of the C library functions; Theorem 1 and Proposition 3 use no computation beyond evaluating one logarithm.

## Proof of Theorem 1

### Step 1. x_n → 0 uniformly on |t| ≤ ρ, for each ρ < 1

*Claim.* For 0 < |t| < 1 and n ≥ 2, |x_n(t)| ≤ 4|t|^{n−1}/(1 − |t|^{n−1})². (For t = 0, x_n = 0 when n ≥ 1.)

Fix t with 0 < |t| < 1 and write φ = φ_t. Since φ(0) = 0 and φ′(0) = t, Koenigs' theorem gives ψ, analytic near 0, with ψ(0) = 0, ψ′(0) = 1 and

  ψ(tw) = φ(ψ(w)), that is, 1 + ψ(tw) = e^{tψ(w)}.  (1)

Let R ∈ (0,∞] be the supremum of the r for which ψ extends analytically to |w| < r. By the identity theorem (1) holds on |w| < R.

ψ is injective on |w| < R: if ψ(w₁) = ψ(w₂), then (1) gives ψ(t^j w₁) = ψ(t^j w₂) for all j ≥ 0. For large j both points lie where ψ is injective, so w₁ = w₂.

R < ∞: otherwise ψ would be entire and injective, hence ψ(w) = w. This takes the value −1, but by (1) ψ(tw) ≠ −1 for all w.

There is w₀ with |w₀| < R and ψ(w₀) = −1. Otherwise 1 + ψ(tw) has no zero in |w| < R/|t|, and (1/t)·log(1 + ψ(tw)), with the branch that vanishes at 0, is analytic there and agrees with ψ near 0 by (1). This extends ψ beyond |w| < R, contradicting the choice of R.

By (1), ψ ≠ −1 on the disc |u| < |t|R. There ψ is univalent with ψ(0) = 0 and ψ′(0) = 1, so Koebe's quarter theorem gives |t|R/4 ≤ 1.

By (1), x_n(t) = φⁿ(ψ(w₀)) = ψ(tⁿw₀). Put u = tⁿw₀. Then |u|/(|t|R) < |t|^{n−1}, and Koebe's growth theorem on the disc |u| < |t|R gives |x_n| ≤ |t|R·|t|^{n−1}/(1 − |t|^{n−1})² ≤ 4|t|^{n−1}/(1 − |t|^{n−1})². ∎

### Step 2. A superharmonic function

Fix a > 2 and for w = x + iy put

  L(w) = ½ log((a + |x|)² + y²),  S(w) = L(w) − (2/a)·x⁺.

*S is superharmonic on ℂ.* S is continuous and locally Lipschitz. On x < 0 it equals log|a − w|, and on x > 0 it equals log|a + w| − (2/a)x; both are harmonic there. By Green's formula in the two half-planes, the distributional Laplacian of S is the measure on the line x = 0 with density

  ∂ₓS(0+,y) − ∂ₓS(0−,y) = [a/(a²+y²) − 2/a] − [−a/(a²+y²)] = 2a/(a²+y²) − 2/a ≤ 0.

A continuous function whose distributional Laplacian is a non-positive measure is superharmonic. Also S(0) = log a.

*Comparison.* For |τ| ≤ 1 and w ∈ ℂ,

  log⁺|τ + w| ≤ ½ log(1 + a^{−2}) + L(w).  (2)

By Cauchy–Schwarz, |τ+w|² ≤ (1 + |w|)² = (a^{−1}·a + 1·|w|)² ≤ (1 + a^{−2})(a² + |w|²) ≤ (1 + a^{−2})((a+|x|)² + y²). The right side of (2) is at least log a > 0, so log⁺ is covered.

### Step 3. A recursion that runs downwards in n

Let 0 < ρ < 1, f_n(t) = t·x_n(t), and A_n = A_n(ρ) = M_ρ[(Re f_n)⁺].
Since e^{f_n} = 1 + x_{n+1}, on |t| = ρ

  Re f_n = log|1 + x_{n+1}| = log|t + f_{n+1}| + log(1/ρ).

By (2) with τ = t,

  A_n ≤ log(1/ρ) + ½ log(1 + a^{−2}) + M_ρ[L(f_{n+1})].

The function f_{n+1} is entire with f_{n+1}(0) = 0, so S∘f_{n+1} is superharmonic and M_ρ[S(f_{n+1})] ≤ S(0) = log a. Hence M_ρ[L(f_{n+1})] ≤ log a + (2/a)A_{n+1}, and

  A_n ≤ log(1/ρ) + ½ log(1 + a²) + (2/a)·A_{n+1}.  (3)

Iterate (3) from n up to n + m. By Step 1, A_{n+m}(ρ) → 0 as m → ∞, and 2/a < 1, so

  A_n(ρ) ≤ [log(1/ρ) + ½ log(1 + a²)]/(1 − 2/a).

Let ρ → 1 with n fixed (f_n is entire) and take a = 28/5: A_n(1) ≤ ½ log(32.36)/(1 − 5/14) < 2.7045.

### Step 4. Coefficients

Let f_n = Σ_{k≥1} b_k t^k, so b_k = a_{n,k−1}. Since f_n(0) = 0, for k ≥ 1

  b_k = (1/π)∫₀^{2π} Re f_n(e^{iθ}) e^{−ikθ} dθ, so |b_k| ≤ 2 M_1[|Re f_n|].

M_1[Re f_n] = 0, so M_1[|Re f_n|] = 2A_n(1). Therefore |a_{n,k−1}| ≤ 4A_n(1) < 10.82. ∎

**Remark.** The recursion has to be started from n = ∞, and only for |t| < 1. On |t| = 1 no pointwise start is available: numerically max_{|t|=1}|x_n| grows slowly with n (2.9 at n = 5, 6.9 at n = 100, 7.7 at n = 200), so Cauchy's estimate on the unit circle does not give a uniform bound.

## Proof of Proposition 3

x_{n+1} = t x_n + (t x_n)²/2 + …. By induction x_n = −tⁿ + O(t^{n+1}), which is (a). Then x_{n+1} = t x_n + O(t^{2n+2}), so a_{n+1,n+1+m} = a_{n,n+m} for 0 ≤ m ≤ n. Thus a_{n,n+m} does not depend on n for n ≥ m; put h_m = −a_{m,2m}. This is (b).
For (c), Parseval's identity gives Σ_k |a_{n,k}|² = (1/2π)∫|x_n(e^{iθ})|² dθ. By (b) the indices n ≤ k ≤ 2n contribute Σ_{m≤n} h_m², so every other coefficient has square at most 1. ∎

## Proof of Theorem 2

For n = 1, a_{1,k} = (−1)^k/k! for k ≥ 1. Let 2 ≤ n ≤ 400. The program `verify.cpp` computes, by ball arithmetic on an adaptive subdivision of the half circle t = e^{iθ}, 0 ≤ θ ≤ π (enough because the a_{n,k} are real):

* an upper bound B_n for (1/2π)∫|x_n(e^{iθ})|² dθ;
* an enclosure of a_{n,2n+1} = (1/2π)∫ x_n(e^{iθ})e^{−i(2n+1)θ} dθ.

The numbers a_{n,n+m} = −h_m for 0 ≤ m ≤ min(n−1, 8) are known exactly: h = 1, −1/2, −1/3, −1/24, −7/60, 59/720, −53/420, 423/4480, −10147/181440. The index 2n+1 is not among these. For every other index k, Parseval gives

  |a_{n,k}|² ≤ B_n − Σ_{m≤min(n−1,8)} h_m² − |a_{n,2n+1}|².

The program checks for each n that the right side, evaluated with the lower bound for |a_{n,2n+1}|, is < 1 and that |a_{n,2n+1}| < 1. Its worst values are

```
max over 2<=n<=400:  ||x_n||^2 bound 2.46816   |a_{n,2n+1}| in [0.3738, 0.6146]
worst bound for |a_{n,k}|^2, all other k:  0.79577  (n = 36)
ALL CHECKS PASSED   (1765958 arcs, tolerance 0.1)
```

(Here [0.3738, 0.6146] runs from the smallest midpoint to the largest upper end of the enclosures.) So for 2 ≤ n ≤ 400 every coefficient other than that of tⁿ has modulus below 0.893.

How the enclosure works: on an arc with midpoint t_c and half-length δ, a ball (m, r) containing x_n(t) for all t of the arc is mapped to a ball containing t x_n(t) (radius r + δ(|m| + r)) and then to one containing e^{t x_n} − 1 (radius |e^{f}|(e^{r_f} − 1)). Every radius is enlarged by a relative 10^{−14} to cover rounding, and 10^{−6} is added to each final integral. If a radius exceeds the tolerance, the arc is halved. The assumption is IEEE double arithmetic with relative error below 10^{−15} in exp, expm1, sin and cos. ∎

## Proof of Theorem 4

**Lemma A.** Let K ⊂ ℂ be compact with Ĉ∖K = g({|ζ| > 1}), where g is univalent and g(ζ) = cζ + O(1) at ∞, c > 0. Then for all z_1,…,z_N ∈ K, N ≥ 2,

  Σ_{i≠j} log|z_i − z_j| ≤ N(N−1)(log c + ε_N), ε_N = log((N+1)/(N−1)) + (2/(N−1)) log((N+1)/2).

*Proof.* Let r > 1. Then K lies inside the curve Γ_r = g(|ζ| = r). By the maximum modulus principle in each variable in turn, the maximum of ∏_{i<j}|z_i − z_j| over the closed interior of Γ_r is attained with all z_i = g(ζ_i), |ζ_i| = r. We may assume these points are distinct. Goluzin's inequality for g/c, with all weights equal to 1, says

  |Σ_{i,j} log[(g(ζ_i) − g(ζ_j))/(c(ζ_i − ζ_j))]| ≤ −Σ_{i,j} log(1 − 1/(ζ_i ζ̄_j)),

where for i = j the quotient is g′(ζ_i)/c. The case N = 1 gives |g′(ζ)|/c ≥ 1 − r^{−2}. Taking real parts,

  Σ_{i≠j} log|z_i − z_j| ≤ N(N−1) log c + Σ_{i≠j} [log|ζ_i − ζ_j| − log|1 − 1/(ζ_i ζ̄_j)|] − 2N log(1 − r^{−2}).

Since |ζ_iζ̄_j − 1|² − |ζ_i − ζ_j|² = (r² − 1)² ≥ 0, each bracket is at most 2 log r. Put r² = (N+1)/(N−1), so 1 − r^{−2} = 2/(N+1), and divide by N(N−1). ∎

**The function h.** Use the notation of Step 1 above, for 0 < |t| = ρ < 1, and write w₀ = w₀(t), r₀ = |w₀|. Then x_n(t)/tⁿ = ψ(tⁿw₀)/tⁿ → w₀(t). By Step 1 the entire functions x_n(t)/tⁿ are bounded on |t| ≤ ρ uniformly in n ≥ 2 (use the maximum principle on |t| = ρ), and by Proposition 3(b) their Taylor coefficients converge to −h_m. So w₀(t) = −h(t) with h(t) = Σ_m h_m t^m analytic in |t| < 1.

**One-sided bound for |h|.** Fix M ≥ 2, put r₁ = ρ^M r₀ and let K = Ĉ∖{1/ψ(w): |w| < r₁}. Since ψ is univalent on |w| < R and r₁ < R, Lemma A applies with g(ζ) = 1/ψ(r₁/ζ) = ζ/r₁ + O(1), so c = 1/r₁. We have 0 ∈ K because ψ is finite. For 0 ≤ i < M, 1/x_i ∈ K: x_i = ψ(t^i w₀) with r₁ < |t^i w₀| < R, and ψ is injective on |w| < R. For the same reason x_i ≠ 0 and the x_i are distinct. Apply Lemma A to the N = M+1 points 0, 1/x_0, …, 1/x_{M−1}. With log|1/x_i − 1/x_j| = log|x_i − x_j| − log|x_i| − log|x_j| the left side becomes

  2[Σ_{0≤i<j<M} log|x_i − x_j| − M Σ_{1≤i<M} log|x_i|]  (x_0 = −1 contributes 0 to the second sum).

Since log c = −log r₀ + M log(1/ρ), this gives

  |h(t)|² = r₀² ≤ ρ^{−2M} e^{2ε_{M+1}} Ω(t), Ω = (∏_{1≤i<M}|x_i|^M / ∏_{0≤i<j<M}|x_i − x_j|)^{4/(M(M+1))}.  (4)

**Conclusion.** Integrate (4) over |t| = ρ: Σ_m h_m² ρ^{2m} ≤ ρ^{−2M} e^{2ε_{M+1}} M_ρ[Ω]. The program `omega.cpp` certifies that x_i ≠ x_j on |t| = 1 for 0 ≤ i < j < M, so Ω is continuous near |t| = 1 and we may let ρ → 1:

  Σ_m h_m² ≤ J := e^{2ε_{M+1}} M_1[Ω].

For M = 40 the program certifies M_1[Ω] ≤ 1.33895 and J ≤ 2.00155 (for M = 30, J ≤ 2.15514). As Σ_{m≤8} h_m² > 1.4111, every m ≥ 9 has h_m² ≤ 0.5905, so |h_m| < 0.77. For 1 ≤ m ≤ 8 the exact values give |h_m| ≤ 1/2. Finally a_{n,n+m} = −h_m for 1 ≤ m ≤ n by Proposition 3(b). ∎

(Why this works: log|x_i − x_j| − log|x_i| has mean 0 over |t| = 1, so the upper bound (4) for log|h|, whose mean is also 0, loses only ε_{M+1} = O(log M / M) on average.)

## Reproducing the computations

```
g++ -O2 -fno-fast-math -ffp-contract=off -o verify verify.cpp
./verify 200 0.03      # about half a minute of CPU
./verify 400 0.1       # about 75 seconds of CPU
g++ -O2 -fno-fast-math -ffp-contract=off -o omega omega.cpp
./omega 40 0.05        # seconds
python table.py        # python-flint; exact rational table
```

`table.py` is an independent exact check: for n ≤ 40 and degree ≤ 150, and for n ≤ 6 and degree ≤ 400, the coefficient of tⁿ is −1 and the largest other modulus is 0.594420, at n = 6, t¹³.

## Credits

The problem is due to P. J. Rippon. Its setting is I. N. Baker and P. J. Rippon, *Convergence of infinite exponentials*, Ann. Acad. Sci. Fenn. Ser. A I Math. 8 (1983), 179–186, [doi:10.5186/aasfm.1983.0805](https://doi.org/10.5186/aasfm.1983.0805). With a = te^{−t} and T(w) = e^{aw} one has T(e^t(1+z)) = e^t(1 + φ_t(z)), so Tⁿ(0) = e^t(1 + φ_tⁿ(−1)). They prove convergence for |t| < 1 and for t a root of unity, and divergence for almost all |t| = 1. Step 1 is the classical Fatou–Koenigs argument that the basin of an attracting fixed point contains a singular value, made quantitative by Koebe's theorems. Goluzin's inequality is in P. L. Duren, *Univalent Functions* (1983), and Ch. Pommerenke, *Univalent Functions* (1975); Lemma A is a routine consequence, of the type of the classical estimates for Fekete points of continua. We found no earlier statement of Theorems 1, 2 or 4, but the literature search was limited (see STATUS.md).
