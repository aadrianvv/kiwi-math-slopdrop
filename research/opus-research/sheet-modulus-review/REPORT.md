# Referee report: exact modulus of local times along lines of the Brownian sheet

*AI-generated review of an AI-generated draft. Neither has been read by a human expert.*

Text reviewed: `research/opus-research/sheet-line-local-time-modulus/PROOF.md` (as of 25 December 2026) and its `check.py`.
Notation is that of the text: ℓ_u(t)=L⁰_t(W_u), H_u, Λ=log(1/δ), ρ=(δΛ)^{1/2}, Δ=δ^{1/4}Λ^{3/4}, κ=4(2/27)^{1/4}.

## Verdict

- **Upper bound (limsup ≤ κ sup_u(H_u/u)^{1/2}): correct.**
- **Lower bound (liminf ≥ the same): correct.**
- **Both parts of problem (1) are therefore answered, with the exact limit.** I tried to break every step and found no
  gap and no repair that is needed. The remarks at the end are cosmetic.

This was a line-by-line hand check supported by numerics. It is not a formal verification, and a human expert in Brownian local times should
still read Lemma 4.2 and Step 1 of Section 4 before the result is relied on.

## 1. Lemma 4.2 (variance of the conditional density): correct

- E_P[D|W_s]² has expectation E[DD'], with (Z̃',Z') a conditionally independent copy. The Z-factors integrate to 1 because S depends
  only on W_s+Z̃. As (1_S+1_{S'})² = 1_S+1_{S'}+2·1_{S∩S'}, the leftover factor is exp(sλ²|S∩S'|), under a drift
  b=sλ(1_S+1_{S'}) of w. The factor s and the coefficient (not ½) are right.
- U=w+(Z̃+Z̃')/2 and Y=Z̃−Z̃' have rates s+τ/2 and 2τ and are independent under Q₂. Y has no drift. On S∩S' both X and X' lie in (−ρf,0],
  so |U|≤r and |Y|≤ρf≤r. (From |X|,|X'|≤r alone one would only get 2r; the one-sided sets give r.)
- Itô for the logarithmic potential: Δu_φ=−2πφ, hence πm·E∫φ(ξ) ≤ E[u_φ(start)−u_φ(end)] + sup|∇u_φ|·E∫b.
  For the rectangle with half-sides r≤R₁, sup|∇u_φ| ≤ Cr(1+log(R₁/r)). The drift is singular in size, but only E∫b≤Cλr enters, and this has its own
  proof (O+O' ≤ Cr(1+sλ(O+O')) with rλ→0). Starting at a stopping time is legitimate: the same Itô argument works there.
- Sizes: λ²·rR₁Λ = O(δ^{η/2}Λ^{5/2}) and λ³r²Λ = O(δ^{1/4}Λ^{11/4}). Both are ≤δ^{η/3}/2 for small δ. Khasminskii's lemma then gives
  E exp ≤ (1−δ^{η/3})^{−1}, so Var ≤ 2δ^{η/3}.
- Independent numerical check (`constant.py`, part 2). I integrated the exact bivariate Gaussian density for E_P|S∩S'| with f constant. The ratio of
  λ²E|S∩S'| to δ^{η/2}Λ^{5/2} stays bounded and settles near 0.011 (η=0.1) and 0.056 (η=0.5) down to δ=10⁻⁶⁴. So the exponent η/2 is the true one.
  For η=0.1 the quantity is still 1.8 at δ=10⁻⁶⁴: the lemma is purely asymptotic.

## 2. Section 4, Step 1 (Q(G^c∩𝒲) ≤ Cδ^c): correct

- Under Q, w=B^w+sλ∫1_S and Z=ρf+B^Z, with the driving Brownian motions independent of the correct rates. log D = λ∫1_S dB^w + ½sλ²|S| +
  (ρ/δ)∫f'dB^Z + ΛE, with the right signs.
- Drift: O≤Cr(1+sλO) follows from Lemma 2.1's computation, so the total drift is O(λr)=O(Δ) in conditional mean. Lemma 2.1 gives p!A^p for its moments.
  The hypothesis A≤δ^{1/4−γ/2} of Lemma 2.2 holds.
- ℓ_u against ℓ_s: the worst term is ∫(sgn X−sgn w)dB^w, of size ζ^{1/2}δ^{−γ} with exponent (1−η)/4−3γ/2 > 0.2235. The claimed 0.22 is right, and
  1/8 leaves ample room.
- N: only the part of S with −Z<X≤0 contributes drift, with coefficient 2sλ. For Z<0 the relevant set lies in X>0 and misses S, so no negative
  drift arises. 2sλρ=2saΔ. The martingale part has bracket O(ρ) on 𝒲, and Δ²/ρ=Λ gives failure probability δ^c.
- The remaining failure probabilities ({‖B^Z‖>ε₂ρ} and the two Gaussian terms of log D) are polynomially small, not smaller than every power. Only δ^c is claimed and
  only δ^c is used later.

## 3. Proposition 3.1 (uniformity): correct

- *In ψ.* ε₁ and η come from Φ, which involves ψ only through H∈[0,R]. The net g_k and ε', ε'' depend on (T,R,ε) only (modulus √6·m^{−1/2} for
  ∫|g_k|d(ℓ−ψ)). Only "n large" may depend on ψ, and only countably many ψ are used.
- *In v−u=σ≤δ.* The events for θ=(σ/δ)^{1/2}≤1 are contained in fixed events for one Brownian motion β. The set {g: θg∈B̄_k for some θ∈(0,1]} is closed when 0∉B̄_k
  (a limit with θ→0 would put 0 in B̄_k), and E(g)≥E(θg)≥e_k there.
- *In u.* The union bound runs over at most Cδ^{−1−2η} pairs, each of probability O(δ^{1+7η})+O(δ²). The upper semicontinuity problem at H=0 or e=0 is
  handled by monotone convergence of continuous functions on a compact set (Φ(ε₁)→Φ(0)).
- The exponential inequality is applied conditionally on Z, for which N is a martingale in t with bracket 4uΓ. Intersecting with {‖ℓ_u−ψ‖<ε'} only
  decreases the probability. Exponent: a²/(2b)=u²y²Δ²/(8uρ(·))=Λuy²/(8(·)).

## 4. The source

I read the Numdam PDF; page 3 was also viewed as an image because text extraction drops the root sign.

- Theorem 2.1 (p. 3): limsup of sup|L⁰₁(W_u)−L⁰₁(W_v)|/({2δ log(1/δ)}^{1/4}{log(1/δ)}^{1/2}) ≤ 4 (sup_{[1,T]}L⁰₁(W_u))^{1/2}. Quoted correctly.
- Problem (1), p. 23: (a) "Are there corresponding lower bounds to the upper bound in Theorem 2.1?" (b) "Can the lim sup be replaced by a true
  limit?" Quoted correctly. The authors call them "two difficult open problems".
- Their L is the occupation density (their (2.1), with the factor u, and (2.2)), as in the text. The normalisations differ only by 2^{1/4}.
- Comparison in δ^{1/4}Λ^{3/4} units: theirs 4·2^{1/4}=4.757 times sup ℓ_u(1)^{1/2}; the claim 2.087 times sup(H_u/u)^{1/2}. Since H_u<ℓ_u(1) and u≥1, the claim
  is smaller by a factor of more than 2.27. The two are consistent.
- Scaling: under u→cu both sides scale by c^{−3/4}; under time 1→t (H with ∫₀ᵗ) both scale by t^{1/2}. The functional passes both tests.

## 5. The constant, derived a second way

This route uses neither Schilder's theorem nor an optimisation over g. For β a Brownian motion, log E exp(θ∫|β|dψ) ~ θ²H_ψ²/2. The increment u(ℓ_v−ℓ_u) is, to leading
order, a centred Gaussian mixture with variance 4u∫|Z|dℓ_u. So its rescaled log-Laplace transform is 2u²μ⁴H². The Legendre transform at uy is attained at μ³=y/(8uH²) and equals
¾uyμ = (3/8)(u/H)^{2/3}y^{4/3}. Setting this to 1 gives y=(8/3)^{3/4}(H/u)^{1/2}.

This agrees with Lemma 1.1, because **4(2/27)^{1/4} = (8/3)^{3/4}** exactly (fourth powers: 512/27). The simpler form is worth using in the text.
For ψ(t)=t it reproduces the classical tail exp(−3x²/2) of ∫₀¹|β|.
Numerically, for a random ψ with six atoms, log E exp(θ∫|β|dψ)/(θ²H²/2) = 1.145, 1.035, 1.009, 1.002, 1.0006 at θ=5,…,80.
The level 1 is right because there are δ^{−1+o(1)} usable values of u.

## 6. Structure of the upper bound: correct

- N=∫₀¹(sgn(X+Z)−sgn X)dX is a martingale in t, in the filtration of (X,Z), and also conditionally on all of Z. Nothing is a martingale in u.
- Tanaka is used for W_u and W_v separately; subtraction gives (2.3). The remainder is at most |Z₁|+|∫sgn(X+Z)dZ|+σℓ_v(1), hence ≤δ^{1/2}Λ=o(Δ) uniformly on the grid.
- Lemma 2.3 (bracket replaced by ∫|z|dℓ): I redid the block count. The errors ωℓ and h^{−1}rD_{3r} are correct, and the exponents used (1/60−γ>1/100; 1/4−1/20−γ>1/100) hold.
- Interpolation: grid mesh δ_{n−1}^{1+η}, and Hölder exponent γ''<1/4 with (1+η)γ''>1/4. The error is o(Δ). The loss q^{1/2} disappears as q↓1.
- The supremum over u of a random functional is right. u↦ℓ_u is continuous into C[0,1], so near each u there are still δ^{−1+o(1)} nearly fresh increments,
  and all of them see the same macroscopic profile ℓ_u.

## 7. Lower bound, decoupling and Borel–Cantelli: correct

- The random maximiser is handled by countably many rational data (interval, a, f, K, η, ε) and the event Ω*. The choice E(f)≈1/3 with a just below a* gives
  2aI = (8I(1−E)/u)^{1/2} → κ(H/u)^{1/2}. I rechecked this algebra.
- (4.1) needs W_s only through σ(W_s), since (Z̃,Z) is independent of ℱ_s. The splitting into {𝒳<3/4} and {E[D1_{G^c}|w]>1/4} is right.
- Up to n/2 bad blocks are allowed, with probability O(δ^c) by Markov. The supermartingale ∏1_{G_i^c}(1−p)^{−1_{g_i}} then gives (1−p)^{n/2}≤exp(−cδ^{−2η}).
  Both are summable along δ=q^{−k}. This matters, because a union bound over all blocks would fail with only δ^c available.
- The buffer costs only a factor δ^{−η} in the number of blocks, and Ω* leaves room 4η. η is chosen after the target accuracy, so the constant is not affected.
- The buffer is necessary. In simulation at δ=10⁻⁴, two increments started from the same line have correlation 0.30–0.32. With a shared earlier line the correlation is 0.054 at τ/δ=2.5, and it is not detectable (−0.003) at τ/δ=100.

## 8. Measurability and finiteness: correct

Remark 2.4 proves the joint moment bound with exponents (p/4,p/2). Kolmogorov's criterion gives a version continuous in (u,t), hence continuity of u↦ℓ_u in C[0,1] and of H_u.
sup H_u/u is finite by compactness, and positive because ℓ₁ is continuous with ℓ₁(0)=0<ℓ₁(1) a.s., so H₁>0.

## 9. Computations (floating point, illustration only)

`constant.py` (numpy, scipy; under a minute) covers items 1 and 5. `tilt.cpp`: `g++ -O3 -march=native -ffast-math -o tilt tilt.cpp`, usage `tilt A|B delta steps reps seed eta`.

| run | result |
|---|---|
| `A 1e-3 200000 2000 1 .5` | Var N/√δ 1.178 (4/π=1.273), mean bracket/√δ 1.222, normalised variance 1.014, kurtosis 3.06 |
| `A 1e-4 1000000 1500 3 .5` | 1.279, 1.287, 0.974, 3.02 |
| `A 1e-4 400000 1500 6 .1` | 1.334, 1.328, 1.013, 3.04 |
| `B 1e-3 100000 400 2 .1` | N/Δ−2saI_s: mean −0.137, sd 0.51; log D/Λ−(E+½sa²I_s): −0.020, sd 0.37 |
| `B 1e-5 1000000 400 4 .1` | −0.141, sd 0.32; −0.037, sd 0.27 |
| `B 1e-7 5000000 200 5 .1` | −0.078, sd 0.31; −0.004, sd 0.24 |

A samples under P, B under the tilt Q. The variance and the conditional normality of N given the bracket agree with the text.
Under Q the density cost log D/Λ is centred at the claimed value, and its spread follows Λ^{−1/2} (0.38, 0.29, 0.25).
The increment is centred slightly below the claim, with a noisy, slowly shrinking bias. Runs B are therefore consistent with the Step 1 claims but cannot confirm the limit.

The author's `check.py` reruns, and its variational test agrees to six digits. It prints kurtosis 4.05 and 3.68, which might look alarming. This comes from its noisy estimate of the bracket from sign changes:
with the exact discrete bracket I get 3.02–3.06.

## Cosmetic remarks (no effect on the proof)

1. Lemma 4.2: say why |Y|≤r (one-sided sets), and that (4.2) and the bound on E∫b are also used at stopping times.
2. State that κ=(8/3)^{3/4}.
3. Section 5, remark 3 (versions at large u) is only asserted. It is not part of the theorem.
4. `check.py`: explain the kurtosis values, or replace the bracket estimator.

## Literature (25 December 2026)

No earlier answer was found. Searched:
- OpenAlex: all works citing the source (five for the journal record, one for the preprint record) and the ten citing Lacey 1990, by title.
- arXiv: "Brownian sheet" with "local time(s)", "modulus", "along lines", and 2025–26 submissions mentioning the Brownian sheet (first 30 listed), by title.
- zbMATH Open: three queries, and the reviews of the source and of Révész 1985.
- General web searches, a web search restricted to hexagonmath.org, and Zenodo's search (irrelevant hits only, so weak evidence).

Nearby items: Révész 1985 (J. Multivariate Anal. 16), according to its zbMATH review, bounds the local time of the sheet over small boxes, a different quantity. Khoshnevisan's surveys arXiv:math/0406557 and
math/0510518 were text-searched and do not take up the question. Fitzsimmons–Rosen arXiv:2608.14218 (2026) treats spatial moduli for Feller Brownian motions (abstract read), not lines of a sheet.

Not reached or not opened: the full texts of Walsh 1978, Adler 1980, Révész 1985 and Lacey 1990 (the source, which is later, says that it refines Walsh, Révész and Lacey); MathSciNet; Google Scholar; the
full texts of the citing papers. Novelty is therefore "not found", not certified.

## Not checked

Standard theorems (Tanaka, BDG, Kolmogorov, Schilder, Girsanov, Khasminskii) were taken as known. The logarithmic regime itself cannot be simulated. Remarks 1 and 3 of Section 5 are outside the theorem.
