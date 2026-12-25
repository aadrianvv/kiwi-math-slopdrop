# Referee report on ryz9-volume/PROOF.md (Question 9, i = n: slab volumes, n ≥ 3, n ≠ 4)

**AI referee, 25 December 2026. One reader, about fifteen minutes. Not human peer review, not a formal verification.**

## Verdicts

| item | verdict |
|---|---|
| Theorem | **No error found. Correct as far as I can determine, conditionally on the quoted parts of ryz19 and on Theorem A of ryz19-dims** (both checked by AI only) |
| (3.2), with (1.3) and (3.1) | correct (rederived by hand; confirmed numerically, n = 3, 5, 6) |
| (4.1) | correct (rederived by hand; agrees with the author's numerics) |
| Claim in Proposition 2 | correct |
| Nonlinear step | the iteration really does carry over. It is quoted, not rewritten; every *new* ingredient has the structure the scheme needs (point 5) |
| Novelty | no earlier answer found, **but Yaskin–Yaskina 2015 was not read** by the author or by me (point 1) |

Only expository repairs are needed (listed at the end).

## 1. The question and prior art

* The survey text (section 6, Question 9) was downloaded and is quoted correctly: "Suppose that for some i (1 ≤ i ≤ n) V_i(K∩S_t(ξ)) = V_i(L∩S_t(ξ)), ∀ξ. Is it true that K = L?" So **i = n, the volume,
  is explicitly part of the question**. The next sentence of the survey says only that *without* symmetry the answer is negative.
* arXiv:2603.00002 (Matthews, v2 of July 2026) states exactly the case i = n, n ≥ 2, as "Conjecture 2", and says: "In [18], Yaskin and Yaskina provided the affirmative answer to
  Conjecture 2 in the class of convex polytopes." So a 2026 author who had read that paper regards the general case as open.
* A positive theorem for polytopes does not conflict with the claim: the bodies here are analytic. I found no uniqueness theorem for a class containing C^∞ or analytic bodies of revolution
  near a ball. For one fixed t, equality only says that one function on the sphere vanishes, so the all-t Radon/Fourier argument does not apply.
* **Not read:** Yaskin–Yaskina, *Thick sections of convex bodies*, Adv. Appl. Math. 71 (2015) 174–189 (DOI 10.1016/j.aam.2015.09.010). One guessed ScienceDirect address returned 403; the author's web page
  lists the paper without a file; OpenAlex gave no abstract. Its content is known here only from the sentence above. **Someone with access should read it before any announcement.**
* Ghomi–Howard–Lai (arXiv:2610.06261, first page read): *surface area* of all slabs of one width, one body. No conflict.
* Haddad–Ryabogin (arXiv:2605.00299) and Fish–Ryabogin–Sun–Yaskin (arXiv:2610.10229) concern sections, not slabs (first pages and a word search for "slab" only).
* Correction to my instructions: arXiv:2611.35364 is an arithmetic paper (Jacobi polynomials), not the source of the ryz19 scheme. By ryz19's own credits that is de Groot–Price (hexagonmath 2610.00629), not opened by me.

## 2. Linearisation at the ball, and why n ≠ 4

* The derivative of the cap volume at the ball is f ↦ ∫_{ω·ν>h} f dω. By Funk–Hecke and (1.1) its multiplier on degree l ≥ 1 is |S^{n−2}|(1−h²)^{(n−1)/2}W_{l−1}(h)/(n−1), with W the normalised Gegenbauer
  polynomial of **dimension n+2**; the slab multiplier for even l is −2 times this. I compared it with finite differences of the slab volume computed from
  ∫min(R, t/|ω·ξ|)ⁿdω/n, with no meridian formula: agreement to about 8 digits for l = 2, 6, 8, 10, and zero at l = 4 for h² = 3/(n+4), n = 3, 5, 6 (`check_slab.py`).
* So the resonance in even degree L₀ = p+1 is W_p(h) = 0 in dimension n+2, p odd. (2.3) and the kernel statement (1 and Z_{L₀}) are correct.
* **Uniformity in n.** What is needed is exactly (R1)–(R3) for the zonal polynomials of dimension N = n+2. That is Theorem A of ryz19-dims *verbatim* with n replaced by N; it speaks only about
  Gegenbauer polynomials, not about a functional. It covers all N ≥ 3, N ≠ 4, i.e. all n ≥ 3 here, **including n = 4** (N = 6, p = 3). An exact gcd computation for n = 3,…,30, l ≤ 80 finds no accidental common zero
  (`check_isolation.py`).
* **n = 4 is therefore not excluded by arithmetic**, as my instructions guessed, but by the factor λ(λ−1) in (4.1): κ cannot be moved to first order. The author says so correctly.
  n = 2 is excluded by arithmetic (N = 4).

## 3. Lemma 1, (3.2), Proposition 1, (4.1)

* (1.1)–(1.3): rederived. r_n = ½λ(λ−1)cot a agrees with the classical Legendre value −(1/8)cot a; c_n/c_{n+2} = s/(2λ+1) and c^n_± = ±ic_± are right.
* Lemma 1(a)–(c): rederived, including (2.2), the integration by parts and the constant (2λ+1)/s². **(2.1), which the author did not test separately, agrees with finite differences of the first
  moment to about 9–10 digits** for n = 3, 5, 6 at a non-circular origin-symmetric meridian (`check_symbol.py`, part A).
* (3.2): I multiplied the three symbols again: RD⁻¹ = (i sin x, (2λ+1)cos x)/(2λ+1); D𝒦_±D⁻¹ = c^n_±(f, i(±r_nf − λ∂_xb^♭g − f′)); D²J = −(2λ+1)(1, 0). Zeroth and first order agree with the text, signs included.
  Numerically, k² times the error of the two-term prediction for 𝕋̃W_{l−1} stays below 5 for l = 24,…,192, while without the first-order term it grows to 135, 378, 511 (n = 3, 5, 6; part B).
* (3.3)–(3.5) and Proposition 1: parities, solvability conditions and both first-order cancellations are right. The divisors sin(ma) occur for even m ≠ 0 only.
* (4.1): the first summand is Lemma 8 of ryz19 with (λ, n) → (λ+1, n+2): −½λ(λ+1). In the others ⟨sin x g₁(x+a)⟩ = m sin a and ⟨cos x g₁(x+a)⟩ = −m cos a, which contribute −λ+2λ. The sum is −½λ(λ−1). Correct. It relies on
  J₁ = 0, J₂ = ½cot a·Σm f_m from ryz19, which I did not rederive; the author's finite differences (n = 3, 5, 6) confirm the total.

## 4. Lemma 5, Lemma 6 and the Claim in Proposition 2

* Lemma 5: all chain-rule terms are accounted for (G_θ, G_{τθ}, G_{σθ} and G_q vanish at the ball; G_{τq}q_σ gives c₃⟨ψ_y⟩). The degree-2i, 2j coupling vanishes by weights since 2i, 2j > 2L₀. c₂ is right and non-zero (simple zeros).
* Lemma 6: L₀ is even, so ⟨Z_{L₀}⟩ and c₄ are not 0. They enter only the right sides of three affine conditions whose matrix is that of Lemma 4. Correct.
* The Claim. "First": the limit (5.1) is right, and ε/|d_k| ≤ k²/(2M₀) with ε/|d_k| → 0 for fixed k suffices. "Second": the point I pressed hardest. [𝕋*Ψ]′_p = 0 for *every* Ψ, so the O(ε) errors in Ψ, and the difference
  between Ψ/𝓈 and the normal component of the fixed vector ζ_{δy}, do not contribute; the limit for χ̂ = 0, ψ₀ = δy₀ is G_{τσ} at fixed plane, i.e. c₁c₂δy₀, without a ⟨ψ⟩ term. Correct.
  "Third": if the limit matrix kills a vector, then (iv) gives χ̂ = 0; mean row and (v) give ψ₀ = δy₀; row k₀ gives δy₀ = 0; mean row and (iii) with Lemma 4 give δy = 0. So the 5×5 count is right.
* The extra pair (ψ₀, v) is needed and matched: 𝕋 sees only Ψ_u at the ball, and ℓ₀(1) > 0, ℓ₀(Z_{L₀}) = 0.

## 5. The nonlinear step: proved here, or by analogy?

| ingredient of the ryz19 scheme | status here |
|---|---|
| multiplier zero, isolation, diophantine angle | proved, through Theorem A in dimension n+2 |
| first variation of the functional | proved for the new functional (Lemma 1) |
| reduction to a diagonal plus O(k⁻²) | proved for the new operator (Section 3) |
| non-degenerate finite system | proved (Lemmas 4–6, Proposition 2) |
| choice of b₀ (small divisors) | Lemma 10 of ryz19 in dimension n+2; it uses only (R2), Lemma 1 there and the form of d*_k, so it transfers verbatim |
| tame bounds and stability (St) | short proof by induction over a listed chain; individual losses are not written, reference to ryz19-review2 |
| Newton iteration | quoted. It uses only Proposition 2, (St), ‖F(z^{(M)})‖ and Cauchy's estimate, no property of the functional |

**Decision: this is not a gap.** The new functional is built from the same kinds of operation. The items not in ryz19 are g = ϱ/sin u (division with identically vanishing numerator), b^♭ (a power of a quantity near 1), J and R (explicit
diagonal and two-diagonal matrices), 𝓈, a polynomial integral, and ℰ(y, n₁) (a holomorphic function composed with n₁ near cos x, Lemma 2). Each has a fixed polynomial loss or none, and none introduces a variable
change that shrinks strips. The second term of (2.1) is of the *same* order as the first, but it is included in the zeroth symbol, so no derivative is lost. The deleted index k = λ is treated correctly. As in ryz19, (St) remains the
place an expert should read most carefully.

## 6. Every t > 0; the two bodies

Scaling by t/h gives every t. The bodies are C²-close to the ball, hence convex, and contain tBⁿ in the interior; origin symmetry is preserved because all corrections are π-periodic. K ≠ L since R_K − R_L = εZ_{L₀} + O(ε²).
**They are not rotations of each other either** (not in the text): if K = ρL and L is not a ball, both have the same unique axis, so ρ preserves that axis and, by symmetry of L, ρL = L; if L is a ball, K would be the same ball. Both contradict K ≠ L.

## 7. Independent test of the finite-dimensional picture

`check_slab.py` (polar formula only; first n = 3, h² = 3/7): solve slab(K) = slab(L) in degrees ≤ 20 with K = 1+εZ₄+…, **L = 1+y₀+0.3εZ₁₀** (a non-spherical L; the author tested only a ball). It is solvable; the solved correction is O(ε²)
and the leftover defect on a separate grid is 1.2·10⁻⁷, 1.5·10⁻⁸, 1.9·10⁻⁹ for ε = 0.02, 0.01, 0.005, i.e. O(ε³): this is the second-order check. y₀/ε = −0.0516, −0.0655, −0.0730 extrapolates to about −0.081, the author's −c₄/(2c₂) = −0.0809; that
the Z₁₀ term does not change the limit confirms the weight argument. n = 6: the same picture, defect 4.3·10⁻⁹, 3.3·10⁻¹⁰, 2.8·10⁻¹¹, correction O(ε²), y₀/ε → about −0.099. **n = 5 (h² = 1/3) is irregular**: the
defect is small (4·10⁻⁶, 1·10⁻⁸, 9·10⁻¹⁰) but the solved correction is 0.016, 0.0072, 0.00097, so at ε ≥ 0.01 the solver is not on the small branch. At this h the multiplier is unusually small in degree 14 (scaled by l^{n/2} it is 0.25, against 3 to 8 in the other degrees ≤ 20), which is the likely, untested reason.
For n = 5 the proof uses p = 7, not p = 3, so this is a warning about how small ε must be, not about the theorem. This is no evidence of convergence of the full iteration.

## Expository repairs (none changes the argument)

1. Add the sentence that K and L are not congruent by a rotation (point 6).
2. State that Theorem A is applied with N = n+2 and covers n = 4, so that the only obstruction there is (4.1).
3. In Lemma 5 say that c₃ depends only on the Z_{L₀} part of z₁ and that the O(ε²) constants in Proposition 2 may depend on M.
4. Write out the losses in (St) instead of citing a referee report, or import that proof.
5. The remark on cut-off volumes is fine: with ℓ₀(f) = |S^{n−2}|∫₀^af sin^{n−2}u du the 5×5 argument is unchanged.

## Not checked

The proofs inside ryz19 (J₁, J₂ in Lemma 8, Lemmas 6 and 10, the iteration's exponents: read, not rederived) and ryz19-dims (read; only the finite exact check above); the Baker–Wüstholz input; explicit constants or an admissible ε; the full system numerically
with rotation number and κ prescribed; rigorous numerics; Yaskin–Yaskina 2015; zbMATH, Zenodo and hexagonmath.org directly (three web searches only, no hit on a solution); the author's scripts were not rerun, only their outputs read.

## Scripts (floating point except the exact `check_isolation.py`)

`check_symbol.py`, `check_slab.py`, `check_isolation.py`, with outputs in the `.txt` files. `check_slab.py` takes about six minutes.
