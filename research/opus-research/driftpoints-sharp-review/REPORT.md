# Referee report on `driftpoints-sharp/PROOF.md`

AI-generated review; not a human peer review. Reviewed version: md5 `b5a84e6f9b1664831e6b5d309f9295c3` (282 lines), together with the
file it builds on, `driftpoints/PROOF.md` (**[D]**; its first 383 lines are byte-identical to the version refereed earlier).

## Verdicts

| claim | verdict |
|---|---|
| **Theorem 1** (exact dichotomy ∫₀L⁻⁵dh/h for every nonincreasing L) | **Correct.** No gap found. |
| **Theorem 2** (one continuous f, no hypothesis) | **Correct.** No gap found. It gives a sufficient condition only, as the author says. |
| **Section 5 / Theorem 3** (two paths, drift on one: ∫₀L⁻²dh/h) | **Correct.** No gap found. Needs a citation (Section 6). |
| Remark 4.3 (drift on both paths: L⁻⁵ again) | Correct as a sketch; both directions follow from what is written. |
| Section 6 (triple points in R³) | Heuristic, labelled as such; not refereed as mathematics. |

Priority: no earlier modulus test found. Peres–Sousi Theorem 4.1(a) is the case L = const of the two-path statement and must be cited.
None of this solves Mörters–Peres Problem 1(d) as printed (individual f); the file does not claim it does.

## 1. Proposition S3 and the quoted lemmas

**Search for hidden uses of a modulus.** I went through the lemmas of [D] one by one.

| item in [D] | what it really uses |
|---|---|
| Prop. 1 | g continuous and bounded; Z independent with bounded, positive density |
| Lemma 2 | support of size r² in time and r in space, *imposed by the cut-offs* χ and η_Q, not by a modulus of g |
| Lemma 3 | the algebra A_{2r}=A_r−Λ_r+X_r, Lemma 2, and (1.2). κ is fixed by 32C₁κ²≤1/2, with C₁ independent of κ |
| Lemma 4 | Lemma 3, 120<4⁵, Fourier multipliers |
| Lemmas 5, 6 | Gaussian kernels, second moment in *time* only |
| Lemma 7 | Lemma 4 and \|a_r−a_R\|_∞≤3R²; D² cancels exactly |
| Lemmas 8, 9, 10 | ε_r≤ε and Σε_r≤Cε over **all** dyadic r. So R/r₀ may be arbitrarily large |

No use of ω, of its monotonicity, or of L(h²)≤C₀L(h). In [D] the modulus enters only in (3.1), in A'≥cL_*⁻⁴, in R≤1/16, in (3.7) and at the end of Prop. 11.
The table in Section 1 of the new file is therefore complete.

**No circularity.** κ is fixed by Lemma 3. K=16/κ depends on κ only. ε depends on κ only: Lemmas 8–10 do not mention R/r₁, so not K. η is chosen last. The constants
in (i), (ii) and C₂ contain ε⁻² and κ but not η; r₀ does depend on η, but no constant depends on r₀.

**The arithmetic, redone.**

* (i) Σ_{r≥r₁}(2R/r)Cε⁻²(r/r₁)^{1/4}c_r/A' = C(R/r₁)Σ(r₁/r)^{3/4}c_r/A' ≤ C·2Kℓ·η/ℓ. The two factors ℓ cancel, so the bound CKη is uniform in ℓ.
* (ii) 8r²·(2R/r)(r₁/r)^{1/4} = 16Rr₁(r/r₁)^{3/4}, so **E**T ≤ CRr₁·η/ℓ ≤ CKηr₁². (iii) ≤ Rr₀/2 ≤ Kηr₁².
* The stopped levels satisfy ρ_i≤r₁. Times: 10Σρ_i² along the intervals, 3max² at the joints (Σ_{r≤ρ/2}9r²=3ρ²), 4Σρ_i² from Lemma 10; total 20Σρ_i² ≤ C₂Kηr₁².
* So the time shift is ≤ r₁² and only ω(r₁²) ≤ ℓr₁ is used: 2ℓr₁ against κR/2−8κr₁ ≥ κR/4 ≥ κKℓr₁/4 = 4ℓr₁ (this needs R≥32r₁, true as K≥128). Contradiction confirmed.
* f is used at exactly two time scales, r₁² (here) and 4R² (Lemma S2). Nothing is used below r₁², and no relation between the two is needed.
* The probabilities are 1/4+1/4<1, and step R/2 at x₀ is covered by (i), which the invariant needs.

**Lemma S2.** Correct: ball radius 2ω(4R²)≤4Rℓ(2R); boundedly many times R⁻⁴ cells; ΣM_a≥1.
**Summation.** The weights min(r/r₁,r₁/r)^{3/4} are summable in r₁ for fixed r, whatever r₀(r₁), R(r₁) are; all r≤1/32, so Lemma 4 applies.
**Discarded scales.** Only R>1/16 is dropped. Then λ_i>2^i/(32K), and Σλ_i⁻⁵ over these i is ≤ (32K)⁵Σ2^{−5i}. Correct.

## 2. Theorem 1 against adversarial L

Lemma S1 was rederived: if both third points fell outside [0,1] then t−s>1−2h≥h. So √h L(h) need not be monotone; (1+√2) is right.

| L | statement | proof |
|---|---|---|
| Bounded (also L<1) | ∫=∞, no double points; agrees with Peres–Sousi Thm 1.6(b) | Λ=max(1,·) is bounded; R/r₁ bounded; every term ≥ const |
| L=M_k on blocks of M_k⁵ dyadic scales, M_k growing arbitrarily fast (doubling fails, √hL not monotone at the jumps, L>h^{-1/2} possible) | ∫=∞, harmless | λ_i=M_k on the block; 4R²≥r₁² means the coarser scale has a *smaller* L, so each term ≥M_k⁻⁵. Only scales with M_k>2^i/(32K) are lost, a convergent amount |
| Same with blocks of length M_k⁵/k² | ∫<∞, harmful | (A) needs only (2.1) of [D]; the cap 3^{n/2} and the slope limit √3 cost a convergent geometric convolution |
| L faster than any power of log, or ≥h^{-1/2} throughout | ∫<∞, harmful | (A); the cap keeps the curve continuous |
| L(h)=(log)^{1/5} | ∫=∞, harmless | direct |

A jump of L between r₁² and 4R² can only make ℓ_f(2R) smaller, which helps. A jump below r₁² is never seen. This is why no doubling is needed.

The earlier referee's sketch (skipping scales) is also correct, but the author's route is simpler and stronger.

## 3. Theorem 2

It is what Section 3 proves directly; Theorem 1(B) is deduced from it, not conversely. For continuous f, 1≤ℓ_f(r)<∞, so there is exactly one dyadic number in
[Kℓ_f r₁, 2Kℓ_f r₁): R(r₁) is well defined. As ℓ_f(r₁)r₁=max(r₁,ω_f(r₁²))→0, all small r₁ satisfy R≤1/16. Monotonicity of R in r₁ is neither true in general nor used. K is absolute.
The theorem is not sharp for single f: ω_f is a supremum over all of [0,1], so one rough spot can make (0.1) converge. The file says "only sufficient".

Remarks 4.1 (intrinsic form with M_f) and 4.2 (Σλ_i⁻⁵≤C(1+E)) are correct.

## 4. Section 5

* **(5.1).** Rederived. Upper bound: min(C/τ, C/|y|²)≤2C/(τ+|y|²). Lower bound on s∈[c₀q/2,c₀q] gives (4πq)⁻²e^{−1/c₀}·c₀q/2. Uniform in ε≤1; the lower constant depends on β and sup|f| only, which is harmless for fixed f.
* **Proposition S4.** ∬k_ε dμdν ≥ c𝓘_ε(μ₁) because the kernel after the v'-integration depends only on (u,u'), so only the marginal of μ matters. Cauchy–Schwarz for the positive semidefinite k_ε, with
  E_ε(ν)≤Cβ𝓘_ε and 0<𝓘_ε≤1/ε, gives E_ε(μ)≥c₁𝓘_ε. Both sides increase as ε↓0. Correct.
* **Khoshnevisan–Xiao Theorem 1.1** (statement and capacity definition reread in the PDF): any additive Lévy process, any Borel F. Here F is the graph {(−u,−v,−g(u,v))}; nothing changes when g ignores v.
  Two *independent* paths replace two disjoint arms, so I and J may overlap. A nonzero mean of Z is harmless, since only a bounded density that is positive (locally bounded below) is used.
* **(B).** The layer-cake bound, σ⊗σ(|s−s'|≤2^{−i})≥2^{−i−1} and the Abel summation were checked, including the end terms; they give 2𝓘≥¼Σl_i⁻². It holds for *every* σ, so no clever arrangement of one arm beats exponent 2.
  Lemma S1 is used only for h≤1/4.
* **(A).** λ_n: slope limit √2, λ_n≤l_n, Σλ_n⁻²<∞. Modulus constant: 8+4/(√2−1)=17.7≤18, then ×2. Nearest peak within 4^{−m}/4 for s∈[1/4,3/4], where the tent value is ≥1/2; its support is shorter than |s−s'|, so ξ_{m,j} is
  absent from f(s') and independent of the rest. sup_yE|aξ+y|⁻²≤Ca⁻² in R⁴. Cost 4^{−n}·4^nλ⁻²=λ⁻² per scale. Correct.
* **Infinitely many points.** The modulus of the rescaled copies uses that λ at the coarser relative scale is ≤λ_n; correct. P(E_k)=P₀>0 by scaling (the common starting point cancels), P(limsup E_k)≥P₀, Blumenthal in R⁸.
  The points tend to the starting point x and differ from x since B' does not return to it. So they are infinitely many distinct points. Correct.
* **Consistency.** f=0: 𝓘(σ)=∬|s−s'|⁻¹=∞ for every σ, the classical fact that the paths do not meet. L=const: Peres–Sousi Thm 4.1(a). One drifted arm (2) is less effective than two (5), and L⁻⁴ is what two arms give without the
  Peano arrangement: all consistent. Heuristically a curve of amplitude L√h spends time ~L⁻²h within √h, and an undrifted arm contributes a constant factor.
* **Remark 4.3.** Divergence: Section 3 uses f only through (3.1'), which holds with ω=max(ω_{f₁},ω_{f₂}). Convergence: the curve of [D] 2.2–2.5 with the two arms in complementary planes. Both fine.

**Numerical check** (`check.py`, my own code, floating point, not a proof). Ratio in (5.1), for β=1/2: between 5·10⁻³ and 0.056 when |y|²≤1, with the lower end dropping as |y| grows, as it must. Curve of 5.3 with the amplitude frozen at A,
at h=4⁻⁵: mean of h/(|Δs|+|Δf|²) times A² is

| A | 1 | 2 | 4 | 8 | 16 | 32 |
|---|---|---|---|---|---|---|
| cost × A² | 0.64 | 1.00 | 1.21 | 1.30 | 1.35 | 1.37 |

so the cost per scale is A⁻², as claimed; and |Δf|/(A√h) stays ≤4.1. The author's `energy_check.py` reruns and gives the stated output.

## 5. Suggested small fixes (none affects correctness)

1. **Cite Peres–Sousi Theorem 4.1** in Theorem 3 and Remark 4.3: for two independent paths in d≥4, both with Hölder-1/2 drifts, no intersection except possibly the starting point.
2. Theorem 1(A) says "infinitely many double *points*" and "part (A) of [D], unchanged"; [D] states pairs of *times*. Include the two-line argument (if finitely many points, one of them is 0; but in each T_k each arm has two coordinates without drift,
   and planar Brownian motion does not return to 0).
3. In 5.3 say explicitly that for |t−s|>r_k one uses (5.2) at h=r_k: √r_k λ₀ ≤ √h λ_n.
4. Theorem 3(A) for different starting points: the paths then meet with positive probability only for suitable f; the hypothesis "start at the same point" is needed for "almost surely" and is stated.
5. Cite Erraoui–Hakiki arXiv:2306.10922, Sections 4 and 6, as the closest precedent for random drifts of modulus h^H·(slowly varying); see below.

## 6. Priority (22 December 2026; searches not exhaustive)

* **Peres–Sousi, arXiv:1010.2987** (Section 4 read): Thm 4.1 treats two independent paths with Hölder-1/2 drifts (empty intersection for d≥4), Thm 1.6 double points, Thm 4.2 a fractional Brownian drift. No logarithmic scale, no integral test.
* **Erraoui–Hakiki, arXiv:2306.10922** (introduction and parts of Sections 4 and 7 read, rest keyword-searched): one-parameter hitting of fixed sets by B^H+f, with drifts of modulus r^Hℓ(r), ℓ slowly varying, built from Gaussian processes; they show that Hölder-H cannot be
  relaxed to such moduli in general. Related idea, but no double points, no two-path problem and no sharp test in what I read. **arXiv:2112.02085** (keyword search): none of these either.
* **X. Peng, hexagonmath.org/2612.03404** (abstract page seen; the full text was read by the earlier referee, not again by me): two-sided graph-capacity estimates. It bears on the energy criterion (Prop. S5), for which no novelty is claimed. No modulus test reported.
* Hexagon search: "Brownian" (41 works, all titles), "drift" (57, all titles), "double points" (5; first entries), "Brownian drift" and "Brownian intersection" (0). Nothing relevant beyond Peng.
* Zenodo: six queries; nearest is record 24233317 (double times on slices of the Brownian sheet), a different question. arXiv API (four abstract queries) and three web searches: nothing.
* Not searched: MathSciNet, zbMATH.

## 7. Not checked

* The proof of the Khoshnevisan–Xiao theorem (statement only).
* Part (A) of [D] was reread and its estimates followed, but its numerics were not repeated (the earlier referee did that).
* No numerical test of Proposition S3 or Theorem 2; hand check only.
* Section 6 of the file (triple points) beyond the plausibility of the count.

Run: `python -I check.py` (numpy, a few seconds, fixed seed).
