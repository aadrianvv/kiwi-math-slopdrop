# Referee report on `driftpoints/PROOF.md`

AI-generated review; not a human peer review. Reviewed version: md5 `5b6ddb520426136bc381bef3a485279e` (383 lines).

## Verdict

* **(A) Correct.** No gap found.
* **(B) Correct as stated.** No gap found. The two regularity hypotheses (ω nondecreasing near 0, L(h²) ≤ C₀L(h)) can in fact be
  removed (Section 4 below; this is my addition and has itself not been refereed).
* **Scope.** The modulus-of-continuity question is settled, with critical exponent p = 1/5 and p = 1/5 harmless. The book asks to
  "characterise those functions f"; for an individual f only an energy criterion is given, and that is known theory. So Open Problem 1(d)
  should be described as "sharp modulus test found", not as "solved" without qualification. PROOF.md already says this.
* **Priority.** No earlier modulus test found (Section 6). The energy criterion of Section 1 is not new; a December 2026 Hexagon preprint contains a version of it and should be cited.

## 1. Source statement and external theorem

* The book text (Selected open problems, (1)(d), p. 383) was read in the PDF; the quotation in PROOF.md is accurate.
* Khoshnevisan–Xiao, arXiv:0706.4164, Theorem 1.1, read in the PDF: for *every* N-parameter additive Lévy process on R^d and *every* Borel F,
  E λ_d(X(R₊^N) ⊕ F) > 0 iff some compactly supported probability on F has ∫|μ̂|² Π_j Re(1+Ψ_j)^{-1} < ∞. No symmetry or sector condition.
  This generality is needed, because the space-time processes Y₁=(t,0,X₁), Y₂=(0,t,X₂) in R⁶ have exponents λ − iω_j. The use is legitimate.
* The passage from "0 is hit" to "positive λ₆-measure" is right: B_c − B_b is an independent Gaussian with a density bounded above and positive,
  so positive hitting probability gives positive measure of good shifts x; for every (a₁,a₂) ∈ R₊² the slice has the same expected measure, since the arms restart
  at (a₁,a₂). Then (1+λ)/((1+λ)²+ω²) ≥ cλ/(λ²+ω²) for λ ≥ 1/2 returns the kernel e^{−λ|u−u'|−λ|v−v'|}, and |ξ|<1 contributes a bounded amount.
* The converse (finite energy implies hitting) is proved by hand by a second-moment argument, also right. Only (B) uses the citation.

## 2. Part (A), rederived

* Amplitudes: l'_{n+1} = min(√3 l'_n, l_{n+1}) gives increments of m in {0,1}; 3^{m(n)} ≤ min(l_n, 3^{n/2}); (2.1) is a convolution with a geometric series.
* Curve: Peano steps tile, fold steps retrace the same square; both preserve uniform measure. Modulus: |Δγ| ≤ CS_n = Cε3^{m(n)−n}, and L nonincreasing gives
  L(9^{−n}) ≤ L(h) for h ≤ 9^{−n}. The factor ε is free, so every C>0 is reached.
* Energy at time scale 9^{−n}: normalisation 81^n; each inner time integral 9^{−n}l^{−2}; being near the boundary of the own cell costs l^{−1}. Product l^{−5}. Pairs in
  different fold blocks cost 9^{p−n}l^{−4}; since the p-th level is the k-th fold with m(p)=k, their total is Σ_k 3^{−4k}. Both sums converge.
* Independent copies on disjoint intervals with probability ≥ P₀ each, then Borel–Cantelli: right, and the modulus is preserved because m is nondecreasing.
* The theorem speaks of infinitely many pairs of *times*. They also give infinitely many distinct *points*: otherwise one point p lies in (B+F)(T_k) for infinitely many k, so
  p = 0 by continuity at 0, but in each T_k and on each arm two coordinates of F vanish, and planar Brownian motion does not return to 0.
* Numerical check with my own code (`cost_check.py`: curve evaluated from base-9 digits at random times, no grid, real folds in the curve; not the author's method):

  | amplitude l | near cost × l² | far cost × l³ | product × l⁵ | independent increments: far cost × l² |
  |---|---|---|---|---|
  | 3 | 4.23 | 11.3 | 48 | 3.30 |
  | 9 | 7.43 | 32.4 | 241 | 5.84 |
  | 27 | 8.78 | 39.8 | 349 | 6.50 |
  | 81 | 9.25 | 43.5 ± 0.4 | 402 | 6.58 |

  So the one-arm cost is of order l^{−3} (l^{−2} for independent increments, which is where the earlier 1/4 came from). The author's script reruns and gives 14.9, 33.3, 40.0, 40.1 as stated.

## 3. Part (B), rederived

* **Lemma 2.** The test function with ∫h=0 is what makes the integral converge at ξ=0 (|ĥ|²λ^{−2} ~ |ξ|^{−2} in R⁴). Scaling r⁴ and the localisation are right.
* **Lemma 3.** Checked: A_{2r}=A_r−Λ_r+X_r; |w|² ≤ CΣ4^{−2i}D_i with i₀ determined by κ; Y_i ≤ X_{r_i}+C4^iΛ_{r_i} by the multiplier inequality
  e^{−4s}−e^{−4^{i+1}s} ≤ (4^{i+1}/3)(e^{−s}−e^{−4s}); the telescoped tail; absorption with constant 32C₁κ² ≤ 1/2, C₁ independent of κ. All sums are finite before subtraction, and the bound is uniform in r_min.
* **Lemma 4.** The threshold 120 < 4⁵ and the Fourier multiplier 8se^{−2s} ≤ C(e^{−s}−e^{−4s}) are right.
* **Lemmas 5, 6, 8, 10.** Kernel bounds, the variances 1/4+7/4=2 and 1/4+1/4=1/2, the numbers 8.5, 9, and the subharmonicity constant 48 are right.
* **Lemma 7.** x' = x₀+v with v deterministic. The time a_{2r}(x') is random, but the bound sums over every a' ∈ 4r²Z² within 3R² of a_R, and each a' is counted for at most 7² values of a_R. The factor D²
  in the law of the base point cancels D² in the threshold exactly. No circularity.
* **Lemma 9.** Separation 10−4=6 (units r²), reach 40+9+2=51 < 60, V_r ≥ 72·Q_aQ_b ≥ 7.2D². Right.
* **Proposition 11.** Stopping rule, chains of good steps for both end points of every reached interval, (i) with loss R/r₁ ≤ 128L_*, (ii) with ε_r^{−2} = ε^{−2}(r₁/r)^{1/4} turning r/r₁ into (r/r₁)^{3/4},
  (iii) with Rr₀ ≤ ηR²/L_*²: right. The total time drift is ≤ C₂ηR²/L_*², while the segment has length κR/2; this contradicts the modulus once η is small.
* **Order of constants:** κ, then ε, then η (depending on κ, ε, C₂), then r₁ small. None depends on the scale.
* **Where the hypotheses enter.** ω nondecreasing: (3.1) and the last display of Proposition 11. L(h²) ≤ C₀L(h): only (3.7) and R ≤ 1/16. Divergence: only the last line. A' ≥ cL_*^{−4} uses the modulus at scale R².
* **Is 5 forced?** Yes. A' ≥ cL^{−4} and S > η/L give Σ_r W_r c_r ≥ cL^{−5} for *every* f of the given modulus and every μ, matching (A) up to constants. There is no room between 4 and 5,
  and no competitor drift can do better. The independent-increment drift costs L^{−4}, consistently.

## 4. The hypotheses of (B) can be dropped (referee's addition)

**Claim.** (B) holds for every nonincreasing L with ∫₀ L^{−5}dh/h = ∞. With (A) this is an exact dichotomy for all nonincreasing L.

1. *Monotone ω is not needed.* Let |f(t)−f(s)| ≤ Cω(|t−s|), L nonincreasing. If |t−s| = h' ≤ h ≤ 1/3, one of the points max(s,t)+h, min(s,t)−h lies in [0,1]. It is at distances h and h+h' from s and t (in some order), so
   |f(t)−f(s)| ≤ Cω(h)+Cω(h+h') ≤ (1+√2)Cω(h). Hence |g(z)−g(z')| ≤ C'ω(h) whenever |z−z'|_∞ ≤ h ≤ 1/3. That is all that is used in the estimate of A' and at the end of Proposition 11.
   Absorb C' in L and assume L ≥ 1.
2. *Doubling is not needed.* Put l_i = L(4^{−i}), r₁ = 2^{−i}, L_* := 2l_i, and define R, r₀ as in 3.3. Section 3 uses only (a) L(r₀²) ≤ L_* and (b) R ≤ 1/16. Call i good if both hold.
   Now r₀² ≥ 4^{−(i+s)} with s = ⌈log₂ l_i⌉+C_η. If (a) fails and l_i ∈ [2^k,2^{k+1}), then l_{i+s} > 2^{k+1}, so i is among the last k+C'_η indices of the block {j : l_j ∈ [2^k,2^{k+1})}. These i contribute at most
   Σ_k (k+C'_η)2^{−5k} < ∞ to Σ l_i^{−5}. If (b) fails, then l_i ≥ c2^i, again a convergent contribution. So Σ_{i good} l_i^{−5} = ∞.
3. For good i, Proposition 11 and A' ≥ cL_*^{−4} give (3.8) with constants depending on no property of L. Summing over good i contradicts E(μ) < ∞ as before. ∎

I recommend that the author check this and restate the theorem; Remark 4.1 of PROOF.md would then be replaced.

## 5. Edge cases

* p = 1/5: ∫ dh/(h log(e/h)) = ∞, harmless. L = (log)^{1/5}(log log)^q: threshold q = 1/5, with q = 1/5 harmless; "q > 1/5" is right.
* L constant: divergent, no double points; agrees with Peres–Sousi Theorem 1.6(b) (read in the PDF) and is independent of it.
* L faster than every power of log: the integral converges, (A) applies, and the cap 3^{n/2} in l'_n handles L ≥ h^{−1/2}. Such L violates doubling, but (B) is not claimed there.
* L < 1: replaced by max(L,1), harmless in both parts.
* Consistent with the earlier note in the repository (harmless p ≤ 1/8, harmful p > 1/4).

## Small remarks (no effect on correctness)

1. Theorem 0(A) could state "infinitely many double points", with the short argument in Section 2 above.
2. The title "sharp modulus test" is accurate; avoid "Open Problem 1(d) solved" in summaries.
3. In 2.5, "within 9^{−n} of an end point" gives measure ≤ 2(9^p+1)9^{−n} ≤ 4·9^{p−n}; fine.

## 6. Priority

No published modulus test for double points of B+f in R⁴ was found (searches of 22 December 2026; not exhaustive).

* Peres–Sousi, arXiv:1010.2987 (relevant sections read): Theorem 1.6 treats Hölder-1/2 drifts; Theorem 4.2 gives rough examples (fractional Brownian drift with Hurst index < 2/d). No test at the logarithmic scale and no conjecture about one.
* Antunović–Peres–Vermesi, arXiv:1003.0228, and Erraoui–Hakiki, arXiv:2306.10922 (keyword search of the full texts plus the relevant passage): no double points of B+f.
* Le Gall, Sém. Prob. XXII (1988), pp. 186–189 (most of the text read): one-parameter polar functions. Theorem 1 for the plane allows modulus (2h log log 1/h)^{1/2}. Nothing on double points in the part read.
* **To be cited:** Hexagon 2612.03404 (X. Peng, December 2026, "Hitting probabilities and dimensions of contacts for Gaussian fields and stochastic heat systems"). It proves a two-sided graph-capacity estimate for
  Gaussian fields which, by its Section 3, allows arbitrary Borel drifts, and it remarks that pairs of disjoint boxes test double points. This essentially contains the energy criterion of Section 1 of PROOF.md
  (already described there as essentially known). In the passages I read and in a keyword search of the full text there is no modulus test and no analogue of (A) or (B). It could serve as a second source for Proposition 1(ii).
* Hexagon: all 41 results for "Brownian" (titles, plus a keyword scan of the listing) and the 5 results for "double points" (count, first entry): nothing else relevant. Zenodo: several queries; the nearest item is record 24233317
  (double times on slices of the Brownian sheet, d=4,5), a different question.
* arXiv API and web searches with drift / double points / critical dimension / 2026: nothing further. Mountford (1989) and Graversen (1982) were not read. MathSciNet and zbMATH were not searched.

## 7. Not checked

* The proof of the Khoshnevisan–Xiao theorem (only its statement and definitions).
* No numerical test of the lower bound (B); it was checked by hand only.
* The addition in Section 4 was checked only by me.

## Files

`cost_check.py`: run `python -I cost_check.py` (numpy, a few minutes); expected output is the table in Section 2 (fixed seed).
