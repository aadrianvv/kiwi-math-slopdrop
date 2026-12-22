# Log-concavity of Gaussian convex-hull intersection probabilities

*AI-generated research draft. Not peer reviewed.*

**Source question.** Chan, Kalai, Narayanan, Ter-Saakov, White, *Unimodality for Radon partitions of
random vectors*, [arXiv:2507.01353](https://arxiv.org/abs/2507.01353), Conjecture 7.2. For independent
standard Gaussian points X_1,…,X_n in R^d let

  q_k = q_k(n,d) = P( conv{X_1,…,X_k} ∩ conv{X_{k+1},…,X_n} ≠ ∅ )  (p'_k(n,d) in the paper).

"For all n ≥ d+2: (1) q_1 ≤ q_2 ≤ … ≤ q_{⌊n/2⌋}, and moreover (2) the sequence (q_1,…,q_n) is log-concave."
Since q_n = 0, the content of (2) is q_k² ≥ q_{k-1}q_{k+1} for 2 ≤ k ≤ n−2.

**Verdict: PARTIAL.** The conjecture is not proved in every dimension, and no counterexample was found.

**What is proved.**

* **Theorem A (every dimension, all but finitely many n).** For every d ≥ 1 there is an explicit N(d)
  (formula in §3) such that for all n ≥ N(d) and 2 ≤ k ≤ n−2 the *ordinary* strict concavity
  2q_k > q_{k-1}+q_{k+1} holds. Hence (2) holds, and with q_k = q_{n-k} also (1). No computation is used,
  except to evaluate the number N(d).
* **Theorem B (computer-assisted).** For every d ≤ 12 and **every** n ≥ d+2, q_k² > q_{k-1}q_{k+1} for
  2 ≤ k ≤ n−2. So Conjecture 7.2 (both parts) holds in dimensions 1,…,12.

**What is not claimed.** For d ≥ 13 the range d+4 ≤ n < N(d) is open. N(d) grows exponentially
(numerically like 1.45^d), and so does the true threshold for ordinary concavity, so Theorem A cannot be
pushed to all n: ordinary concavity is *false* for d ≥ 4 and small n (§5).
The case n = d+2 is Theorem 1.1 of the source; n = d+3 is claimed in an unrefereed candidate
([Evidence Press, Nov 2026](https://evidencepress.org/releases/gaussian-radon-one-point-extension/));
d = 2, 3 with n ≥ d+4 is `partials/wave-59-6-…` in this repository. Nothing below depends on any of these.
A web search on 2026-12-22 found no other result on the question.

---

## 1. Formula for q_k

Fix n, k, l = n−k, 1 ≤ k ≤ n−1, and s = (1^k,(−1)^l). Let H = s^⊥ ⊂ R^n and
C = C_{k,l} = {μ ∈ H : μ_i ≥ 0 for all i}, a pointed cone of dimension n−1 (C ≠ {0}).
The hulls meet iff there is 0 ≠ μ ∈ C with Σ s_i μ_i X_i = 0. Since the X_i are Gaussian,
{μ ∈ H : Σ s_iμ_iX_i = 0} is a uniformly distributed random subspace of H of codimension d. By the conic
Crofton formula (Amelunxen–Lotz; Schneider–Weil, §6.5) and the Gauss–Bonnet relation
Σ_{j even} v_j = Σ_{j odd} v_j = 1/2 for the conic intrinsic volumes v_j = v_j(C),

  1 − q_k(n,d) = 2 Σ_{0 ≤ j ≤ d−1, j ≡ d−1 (2)} v_j(C_{k,l}).            (1.1)

*Intrinsic volumes.* A nonzero face of C is given by its support, a of the first k and b of the last l
coordinates, a,b ≥ 1, and has dimension m−1, m = a+b. It is a copy of C_{a,b}; let β(a,b) > 0 be the solid
angle of C_{a,b} (normalised, in its span). The normal cone at a face with support J is
{y ∈ H : y_i = λs_i (i∈J), y_i ≤ λs_i (i∉J), λ ∈ R}. Write y = λs + z with z supported off J. Then
λ = −Σ s_iz_i/n, |y|² = |z|² − (Σ s_iz_i)²/n, so for a standard Gaussian y in the span, z has precision matrix
I − ss^T/n of size n−m, i.e. covariance I + ss^T/m. Thus z_i = ξ_i + s_iT with ξ_i standard normal and
T ~ N(0,1/m), all independent, and the external angle is E Φ(T)^{k−a}Φ(−T)^{l−b} (T is symmetric). The
variable u = Φ(T) has density w_m(u) = √m·exp(−(m−1)t²/2), t = Φ^{-1}(u). So, for m ≥ 2,

  v_{m−1}(C_{k,l}) = Σ_{a+b=m, 1≤a≤k, 1≤b≤l} f_a(k),
  f_a(k) = C(k,a) C(l,b) β(a,b) ∫_0^1 u^{k−a}(1−u)^{l−b} w_m(u) du.            (1.2)

The normal cone at 0 is {y ∈ H : max_{i≤k} y_i ≤ min_{i>k} (−y_i)}. For Gaussian y ∈ H the vector
(s_iy_i) is exchangeable, so v_0 = 1/C(n,k).

Put f_a(k) = 0 if a > k or b > l. Since q = 1 − 2Σv, it suffices for concavity that every v_{m−1}, m ≤ d,
m ≡ d (2), has positive second difference at k. The sequence 1/C(n,k) is strictly log-convex, hence
strictly convex, so only m ≥ 2 matters. By symmetry take 2 ≤ k ≤ n/2, so l ≥ n/2.

## 2. Two convexity criteria for v_{m−1}

Notation: n fixed, m ≥ 2, a+b = m, c_m = (m−1)π/2 − m + 2 > 0, M = n + c_m.

**Lemma 1 (bulk).** Suppose for every a with 1 ≤ a ≤ min(k, m−1) we have b ≤ l−1 and

  (1 − a/(k(k+1−a))) (1 − b/(l(l+1−b))) (1 + 2/M)² > 1.            (2.1)

Then v_{m−1}(k−1)+v_{m−1}(k+1) > 2v_{m−1}(k).

*Proof.* Terms with a > k contribute f_a(k+1) ≥ 0. Let a ≤ k. With
r_− = (k−a)(l+1)/(k(l+1−b)), r_+ = (k+1)(l−b)/((k+1−a)l), y = u/(1−u), formula (1.2) gives

  f_a(k−1)+f_a(k+1)−2f_a(k) = f_a(k)·E_ν[ r_−/y + r_+y − 2 ],

ν the probability density proportional to u^{k−a}(1−u)^{l−b}w_m(u). (If a = k then r_− = 0 = f_a(k−1).)
But (2.1) forces a < k: for a = k its first factor is 0. So r_± > 0. Let ρ = √(r_−r_+); then ρ² is the
product of the first two factors of (2.1).
Use the variable σ = log y ∈ R, du = u(1−u)dσ. In σ, ν has density g ∝ u^{k−a+1}(1−u)^{l−b+1}w_m, which
decays exponentially at ±∞ at rate at least 1. Put h = √r_+ e^{σ/2} − √r_− e^{−σ/2}. Then r_−/y + r_+y − 2 = h² + 2ρ − 2,
and h' ≥ √ρ by AM–GM. Integration by parts and Cauchy–Schwarz give

  ρ ≤ (E h')² = (E h·(log g)')² ≤ E h² · J,  J = E((log g)')² = −E (log g)''.

*Bound on J.* −(log g)'' = (n−m+2)u(1−u) − (log w_m)''. With t = Φ^{-1}(u) and
κ(t) = dt/dσ = Φ(t)Φ(−t)/φ(t), −(log w_m)'' = (m−1)(tκ)' = (m−1)κ(κ + tκ_t), where ' is d/dσ. Now
1/κ = φ/Φ(t) + φ/Φ(−t) is the even symmetrisation of the normal hazard rate, which is convex (Sampford 1953);
so κ is even and nonincreasing in |t|, tκ_t ≤ 0, and −(log w_m)'' ≤ (m−1)κ(0)² = (m−1)π/8. Hence
J ≤ (n−m+2)/4 + (m−1)π/8 = M/4.

So E h² ≥ 4ρ/M and E[…] ≥ 4ρ/M + 2ρ − 2 = 2(ρ(1+2/M) − 1) > 0. ∎

**Lemma 2 (small k).** Suppose 2 ≤ k ≤ n/2 and for every a with 1 ≤ a ≤ min(k,m−1), b = m−a ≤ l:

 (i) a ≤ k−1:  (k−a)(l+1)/(k(k+b−1)) ≥ 2, and ≥ 4 if in addition a = k−1 and k ≤ m−1;
 (ii) a = k:  (l+1)/(b+1) · β(k−1,b+1)/β(k,b) ≥ 4.

Then v_{m−1}(k−1) ≥ 2v_{m−1}(k), so the second difference is at least v_{m−1}(k+1) > 0 (for m ≤ n).

*Proof.* (i) φ/Φ is decreasing, so w_m(u) = u^{m−1}g(u) with g decreasing. The functions 1/y and g are both
decreasing, so by Chebyshev's inequality E_ν(1/y) is at least its mean under the Beta density
∝ u^{k−a+m−1}(1−u)^{l−b}, which is (l+1−b)/(k+b−1). So f_a(k−1) = r_−E_ν(1/y) f_a(k) ≥
(k−a)(l+1)/(k(k+b−1)) · f_a(k).
(ii) f_k(k) and f_{k−1}(k−1) contain the same integral ∫(1−u)^{l−b}w_m, so
f_{k−1}(k−1)/f_k(k) = C(l+1,b+1)β(k−1,b+1)/(C(l,b)β(k,b)), the quantity in (ii).
Use half of f_{k−1}(k−1) for a = k−1 and half for a = k (needed only when k ≤ m−1), and all of
f_a(k−1) for the other a. ∎

## 3. Theorem A

Let Θ_2 = 0, Θ_m = max_{2≤k≤m−1} β(k,m−k)/β(k−1,m−k+1) for m ≥ 3 (finite, as β > 0), and

  N(d) = max over 2 ≤ m ≤ d, m ≡ d (mod 2), of max{ 50m, 8m²+2m, 4mΘ_m + m }  (N(1) = 3).

**Theorem A.** If n ≥ N(d) and 2 ≤ k ≤ n−2 then 2q_k(n,d) > q_{k−1}(n,d)+q_{k+1}(n,d).

*Proof.* Fix m, 2 ≤ k ≤ n/2, l = n−k ≥ n/2 ≥ 25m, and k_0 = √(mn)+m. Then k_0 ≤ (0.1415+0.02)n.

*k ≥ k_0.* Here a ≤ m−1 < k and k+1−a > √(mn), so a/(k(k+1−a)) < (m−1)/(mn) < 1/n. Also
l+1−b ≥ n/2 − m ≥ 0.48n, so b/(l(l+1−b)) ≤ m/(0.24n²) ≤ 0.084/n. The product of the first two factors in
(2.1) exceeds 1 − 1.084/n. On the other side 1 − (1+2/M)^{−2} = 4(M+1)/(M+2)². As c_m ≤ 0.571m+0.43 and
n ≥ 50m ≥ 100, M+2 ≤ 1.04n and (M+1)/(M+2) ≥ 0.99, so this is at least 3.8/n. Thus (2.1) holds.

*2m ≤ k < k_0.* All a ≤ m−1 ≤ k/2, so (k−a)/k ≥ 1/2, and k+b−1 < k_0+m. Lemma 2 needs
l+1 ≥ 4(k+b−1), which follows from n ≥ 5k_0+4m = 5√(mn)+9m; true since 5/√50 + 9/50 < 0.89.

*2 ≤ k < 2m.* For a ≤ k−1 put j = k−a ≥ 1; then k+b−1 = m+j−1 ≤ mj, so the quantity in (i) is at least
(l+1)/(km) ≥ (n−2m+2)/(2m²) ≥ 4. For a = k ≤ m−1: l+1 ≥ n−m+2 > 4mΘ_m and b+1 ≤ m−1, so (ii) holds.

So each v_{m−1} in (1.1) with m ≥ 2 has positive second difference at k, as does v_0. ∎

Concavity gives q_{k−1}q_{k+1} ≤ ((q_{k−1}+q_{k+1})/2)² < q_k², and symmetry plus log-concavity of a
positive sequence gives (1).

## 4. Theorem B

[`verify.py`](verify.py) (needs only `python-flint`) checks d ≤ 12, d+2 ≤ n < N(d), 2 ≤ k ≤ n/2:

1. **β(a,b)** from Gauss–Bonnet for C_{a,b}: β(a,b) = 1/2 − v_{m−3} − v_{m−5} − … (with (1.2) on the
   right, only smaller m), in ball arithmetic. Check: Σ_a C(m,a)β(a,m−a) = 1 is within the balls.
2. **Criteria.** For each (m,n,k), (2.1) (with l replaced by ⌈n/2⌉ ≤ l, π < 3.1416, integer arithmetic; after this
   replacement it fails for k ≤ m−1 and is monotone in k ≥ m) and Lemma 2 (integers, plus rational upper
   bounds for β-ratios).
3. **The remaining triples** (n,d,k), where some needed m passes neither criterion: q_{k−1}, q_k, q_{k+1} are
   enclosed by balls and q_k² − q_{k−1}q_{k+1} > 0 is certified. The moments
   E Φ(T)^iΦ(−T)^{N−i} are computed by the trapezoidal rule with step h for
   f(x) = φ(x)Φ(x/√m)^iΦ(−x/√m)^{N−i}. If f is analytic in a strip and ∫|f(x+ib)|dx ≤ 𝓜 for |b| ≤ c, the error is
   at most 2𝓜/(e^{2πc/h}−1) (Trefethen–Weideman, SIAM Review 2014, Thm 5.1). Here
   |Φ(x+ib)| ≤ exp(0.201 b²e^{b²}): integrating φ from x to x+ib gives |Im Φ| ≤ 0.399·b·e^{b²/2} and
   |Re Φ| ≤ 1 + φ(x)|x|·(b²/2)e^{b²/2} ≤ 1 + 0.121b²e^{b²/2}, and (1+p)²+q² ≤ e^{2p+q²}. So
   𝓜 = exp(c²/2 + 0.201·N·(c²/m)·e^{c²/m}) works. The tails |x| > R add at most 2φ(R)/R.

Command and output (about 7.5 minutes, one core):

```
python verify.py 12
Theta_m <= {2: 0.0, 3: 1.000002, 4: 2.465779, 5: 4.610026, 6: 7.740523, 7: 12.302358, 8: 18.938641, 9: 28.577829, 10: 42.559238, 11: 62.813404, 12: 92.121101}
N(d) = {1: 0, 2: 100, 3: 150, 4: 200, 5: 250, 6: 300, 7: 406, 8: 615, 9: 1038, 10: 1713, 11: 2775, 12: 4434}
criterion done 12s
n to compute: 4050, max 4054; triples 24494
  down to n=4031, 24 certified, 15s
  down to n=3791, 264 certified, 39s
  down to n=3551, 504 certified, 61s
  down to n=3311, 744 certified, 87s
  down to n=3071, 984 certified, 115s
  down to n=2831, 1224 certified, 141s
  down to n=2591, 1464 certified, 163s
  down to n=2351, 1867 certified, 191s
  down to n=2111, 2347 certified, 217s
  down to n=1871, 2827 certified, 241s
  down to n=1631, 3307 certified, 266s
  down to n=1391, 3930 certified, 288s
  down to n=1151, 4650 certified, 312s
  down to n=911, 5375 certified, 339s
  down to n=671, 6335 certified, 363s
  down to n=431, 7703 certified, 391s
  down to n=191, 12486 certified, 423s
CERTIFIED: q_k^2 > q_{k-1} q_{k+1} for all d<=12, d+2<=n<N(d), 2<=k<=n-2  (24494 triples by ball arithmetic, rest by the criteria)
largest n with a computed triple where ordinary concavity is not certified: {4: 10, 5: 19, 6: 31, 7: 50, 8: 77, 9: 117, 10: 174, 11: 256, 12: 372}
time 443s
```

## 5. Numerical evidence (floating point or uncertified; not used in proofs)

* All q_k(n,d) for n ≤ 70 and all d (45 digits, from (1.1)–(1.2)): log-concavity holds in every case. Monte
  Carlo with linear programming agrees with the formula for (n,d,k) = (8,4,2..4), (9,3,2), (10,5,3).
* **Ordinary concavity on 2 ≤ k ≤ n−2 fails** exactly for these n: d=4: 7–10; d=5: 7–19; d=6: 8–31; d=7: 9–50;
  d=8: 10 to at least 70 (for d = 8,…,12 the last n not certified concave by `verify.py` is 77, 117, 174, 256, 372). It holds for d ≤ 3. So log-concavity is the natural
  statement for all n; ordinary concavity is a large-n phenomenon with threshold exponential in d. (Reason:
  a point X_1 lies in the hull of the rest only once d ≲ 2 log n, so near k = 2 the q_k are small and convex.)
* The unequal-variance version seems true and may be the right generality: for points X_i/|a_i| (random subspaces of
  a^⊥), flipping signs of a_1,a_2 always gave F(+,+)F(−,−) ≤ F(+,−)F(−,+) (460 random a, n = 5 and 7). The
  log-ratio was also increasing in |a_1| with the other weights fixed (three sign patterns, n = 8, every d).
  Its infinitesimal form ∂_1∂_2 log F ≤ 0 is **false** at general points (d ≥ 2).
* P(x,y) = Σ_k C(n,k)q_k x^k y^{n−k}: for 5 ≤ n ≤ 30 the number of nonreal zeros was 2⌊(n−d−2)/2⌋ wherever the root
  finder converged, except five isolated outputs that look like root-finder noise (not investigated). So P is
  apparently real-rooted for n = d+2, d+3, which would give log-concavity by Newton, but not for n ≥ d+4.
* For fixed d, q(k,l) is also log-concave in k with l fixed (n ≤ 70). It is *not* log-supermodular
  in (k,l) (fails always), so that route from one-sided to antidiagonal log-concavity is closed.

## 6. Routes to all n that failed, and why

1. **Termwise.** The v_{m−1} are not log-concave in k for small m (v_0 = 1/C(n,k) is log-convex), and not convex
   for m comparable with n. Neither property passes to the partial sums (1.1) in the middle range.
2. **Convolution (Liggett).** C(n,k)v_{m−1}(k) is, for fixed T, a convolution of the ULC sequence
   C(m,a)β(a,m−a) with a binomial law of parameter Φ(T). This settles n−m ≤ 1 (so n = d+3), but
   averaging over T destroys ultra-log-concavity: E Φ(T)^iΦ(−T)^{N−i} is log-convex in i.
3. **Real-rootedness / Newton.** Fails for n ≥ d+4 as above (first case n = 5, d = 1: x(x+1)(3x²+5x+3)y).
4. **Deformation from the Wendel case.** Adding a free coordinate of weight √(X−n) interpolates between
   constant q (X = ∞) and the problem (X = n). Numerically log-concavity holds for every X, but the gap is not
   monotone in X (e.g. n = 9, d = 1, k = 4), so a first-failure argument needs more than induction in X.
5. **Conditioning on n−2 points, or on all but one row of the dependency space.** The resulting quadratic forms do
   not share a common negative direction (thin versus saturated configurations), so a mixture argument needs
   information on the joint law. For n = d+2 this is supplied by log-concavity of a one-dimensional density.

## 6a. Follow-up attempts on the open range (d ≥ 13, d+4 ≤ n < N(d))

All statements in this section are floating-point observations for n ≤ 70 (values to about 40 digits from
`explore/q.py`; no rigorous error control). None of them is used in Theorems A or B.
Notation: for a positive sequence f and an index k, Λ_k(f) = f(k−1)f(k+1)/f(k)². q(d) means the sequence
k ↦ q_k(n,d), and v_m means k ↦ v_m(C_{k,n−k}). By (1.1) and Gauss–Bonnet,
q(d) = 2 Σ_{m ≥ d+2, m ≡ d (2)} v_{m−1} (the "upper tail"). Hence q(d) = q(d+2) + 2v_{d+1}.

**(i) Joint properties of v_{m−1}(k) in (m,k): upper-tail route.**
* *Holds:* TP2 in (m,k), steps of 2 in m and k < n/2: v_{m+1}(k+1)v_{m−1}(k) ≥ v_{m−1}(k+1)v_{m+1}(k).
  No failure in any minor tested (2312 at n = 70). Λ_k(v_m) is nonincreasing in m (steps of 2), with
  0 failures in 51,830 cases. v_{m−1} is log-concave at k for m ≥ about k+1, and not below that.
* *Insufficient:* TP2 together with termwise log-concavity does **not** make a sum log-concave. Example:
  a = (0.1,1,10) and b = (0.01,1,100) are log-concave, b/a is increasing, but Λ(a+b) = 3.025. TP2 orders the
  ratios v(k+1)/v(k) and v(k−1)/v(k) in opposite directions in m. That is the unfavourable direction for
  Chebyshev's sum inequality, so any proof has to use the size of the log-concavity slack.
* *False:* the pairwise sufficient condition 2a_kb_k ≥ a_{k−1}b_{k+1} + a_{k+1}b_{k−1} for a = v_{m−1},
  b = v_{m'−1} with m < m' of the same parity. It fails for 31,788 of 40,460 pairs at n = 70, also inside the open range
  (n = 30, k = 2: it holds for all pairs only once m, m' ≥ 17). Discrete midpoint joint log-concavity in (m,k) also
  fails; the first failure is (n; m, m'; k) = (8; 4, 6; 2). (`explore/pair.py`, `explore/t12.py`)

**(ii) Downward induction in d at fixed k.** One has
(A+B)_k² − (A+B)_{k−1}(A+B)_{k+1} = slack_k(A) + slack_k(B) + X_k(A,B), with
X_k(A,B) = 2A_kB_k − A_{k−1}B_{k+1} − A_{k+1}B_{k−1}. Everything here is pointwise in k.
* X_k(q(d+2), 2v_{d+1}) ≥ 0 fails in 16,901 of 50,676 cases (`explore/ind.py`).
* **Observed covering (no exception for n ≤ 70; `explore/cover.py`).** Every (n,d,k) with 2 ≤ k ≤ n/2 satisfies (H) or (T):
  (H) every v_{m−1} with m ≤ d, m ≡ d (2), is convex at k, so q(d) is concave at k;
  (T) for every d' ≥ d with d' ≡ d (2), v_{d'+1} is log-concave at k and X_k(q(d'+2), 2v_{d'+1}) ≥ 0.
  (T) gives log-concavity of q(d) at k by induction from d' = n−2, n−3 downwards, since q(n−1) = q(n) = 0.
  So the conjecture would follow from the following **unproved claim T\***: (T) holds whenever (H) fails.
  Theorem A's Lemmas 1–2 give (H) in many cases. What is missing is a proof of (T), and its cross term
  involves q itself, so it needs a quantitative invariant on q(d) carried along the induction.
* Candidate invariants tested and **false**: Λ_k(q(d)) ≤ Λ_k(v_{d−1}) when v_{d−1} is log-concave at k fails 1025 times,
  first at (n,d,k) = (48,8,5): 0.92054 > 0.91995. Λ_k(v_{d+1}) ≤ Λ_k(q(d)) fails 26,805 times (in the (H)
  regime) (`explore/sand.py`). The increments q_{k+1} − q_k are positive but not log-concave (9865 failures out of 40,786;
  `explore/dlc.py`).

**(iii) Unequal variances (idea of a two-point exchange).** The sign-flip inequality
F(+,+)F(−,−) ≤ F(+,−)F(−,+) (§5) is the conjecture with general weights. Its infinitesimal form,
∂_1∂_2 log F ≤ 0 everywhere, is false, so the inequality is not an integrated pointwise inequality along coordinate
lines. No exchange or coupling argument was found. For a fixed realisation, the image of the relevant cone under
(λ ↦ ⟨z_1,λ⟩, ⟨z_2,λ⟩) is a planar sector. A sector of angle < π that meets the quadrants (+,+) and (−,−)
also meets (+,−) or (−,+). That is a union bound, not the product inequality needed.

**(iv) A uniform argument for d ≥ d_1.** None found. Both Theorem A and the (T)-route need control of q in the
middle range 2d ≲ n ≲ 1.45^d. There q is neither concave (§5) nor dominated by one tail term.

**Missing step (precise).** Claim T\* for d ≥ 13 and d+4 ≤ n < N(d). Equivalently, and more directly:
q_k² ≥ q_{k−1}q_{k+1} at those (n,d,k) where some v_{m−1}, m ≤ d, m ≡ d, is not convex at k.

## 7. Files

* `STATUS.md` (this file); `verify.py` (Theorem B, rigorous).
* `explore/` (floating-point exploration, not rigorous): `q.py N` writes `qN.pkl` with q_k(n,d) for n ≤ N, all d
  (run `python q.py 70` first, inside `explore/`, about 10 s); `an.py 70` checks log-concavity and ordinary concavity;
  `cover.py` checks the (H)/(T) covering, with expected output `uncovered (q-cross): 0 []`; `pair.py`, `t12.py`, `ind.py`,
  `sand.py` and `dlc.py` produce the counts in §6a.
