# Referee report on `research/opus-research/slicing-axial/PROOF.md`

AI-generated referee report, not peer reviewed. The text under review does not claim the sharp symmetric slicing conjecture for general K = −K, and nothing below supports such a claim.

## 1. Verdicts

| Claim | Verdict | New? (limited search) |
|---|---|---|
| Proposition 1 (one-variable inequality, all real m ≥ 1) | **Correct**, with its equality cases | **Known for m ≥ 8.295**: it is then a special case of Białobrzeski–Nayar (2021), see Section 3. For 1 ≤ m < 8.295 no earlier source found, except m = 1 (planar bodies) |
| Theorem A and its equality statement | **Correct** | For n ≥ 10 it follows in a few lines from the published theorem. For 3 ≤ n ≤ 9 no earlier source found. The geometric statement was not found in any dimension |
| Corollary 1, including 1-symmetric bodies and equality | **Correct** | No earlier source found. Best earlier explicit bound found: L_K ≤ 1/√2 for all unconditional K |
| Corollary 2 | **Correct** | The case of the balls of ℓ_p^n is known (Schmuckenschläger) and should be cited |
| Corollary 3 and Lemma 2 | **Correct** | No earlier source found |

I assumed an error and did not find one. No step needs a repair. The one substantial request is about prior work: Section 3 below should go into PROOF.md.

## 2. The numbered points

### Point 1. Reduction to at most one kink (Section 1a): complete

- **Existence.** After scaling, 1−t ≤ φ ≤ 1 and φ(0) = 1. Concavity gives slopes ≥ −1/ε on [0,1−ε], so a sequence converges locally uniformly on [0,1), including at 0, and the limit still has φ(0) = 1. Dominated convergence applies and ∫φ^m ≥ 1/(m+1). (PROOF.md says "on (0,1)"; [0,1) is what is true and is what keeps φ(0) = 1.)
- **The space E.** The functions 1, φ_1, φ_2 are independent also when S_1 is the atom at 0, since then φ_1 is a multiple of t. For small κ ∈ E, φ±κ is a constant minus ∫(t−y)_+ against a positive measure, hence concave and nonincreasing.
- **Case A.** The bound |κ| ≤ C(h−t) (κ is Lipschitz with κ(h) = 0) and φ ≥ φ(0)(1−t/h) give φ±sκ ≥ 0. The m-th root is a geometric mean with weights 1−1/m ≥ 0 and 1/m. This is one place where m ≥ 1 is used. H ≢ 0 because φ > 0 on [0,h).
- **Case B.**
  - ker 𝓛 has dimension ≥ 1 and meets the hyperplane {κ(h) = 0} only in 0. So its dimension is 1 and 𝓛 is onto.
  - Ψ is C¹: its derivative is ∫_{φ+κ>0} φ^{m−1}η(1,t²), and the zero set of φ+κ is at most one point.
  - *Junction.* With φ+κ = 0 at h_1, left derivatives give (log G)'(h_1−) = (1−1/m)φ'/φ + (φ'−κ')/(2mφ) = φ'/φ − (φ+κ)'/(2mφ) ≥ φ'(h_1−)/φ ≥ φ'(h_1+)/φ. This is the right inequality in the right direction (identity rechecked symbolically).
  - Nonnegativity of φ−κ on [0,h_1] is even simpler than stated: it is nonincreasing and equals 2φ(h_1) > 0 at h_1.
  - The function φ^m+H lives on the shorter interval [0,h_1], which is allowed because 𝒞 contains all intervals. All three integrals are unaffected.
- **Class closed, degenerate profiles.** Both perturbed functions are in 𝒞, so they compete with φ. No competitor is needed for the constant or for the cone. The conclusion "the support of μ in [0,h) has at most one point" gives exactly the constant and the family φ_{p,ℓ}, including p = 0 and ℓ = 1.
- **Carried out numerically** for m = 1, 1.7, 3, 8 on a three-kink profile with φ(h) = 0. The end point moves from 1 to 0.977, both perturbed roots are concave to rounding error, and one of the two has larger J each time.

### Point 2. The sign count (Section 1b): correct

I rederived everything with independent code (`ref_exact.py`), with p and u symbolic.

- **Closed forms.** The author's script checks A, A', T only for m = 1,…,5. I verified them for all real u by checking the derivative in ℓ and the value at ℓ = 0.
- **Right function.** ∂F/∂ℓ = φ^m B, and Q is B times the positive factor A A' T·u(u+2)·w^{2u+4} (constants aside). My ten coefficients agree with (V2), and q_{u+2} > 0, q_{2u+2} < 0 for all u ≥ 2, p ≥ 0.
- **Order of exponents.** 1 < 2 ≤ u < u+1 < u+2 < u+3 < u+4 ≤ 2u+2 < 2u+3 < 2u+4 for all u ≥ 2.
- **Coincidences** occur only at u = 2.
  - Exponents 2 and u: the combined term is killed by θ_u, and the table entry is 0.
  - Exponents u+4 and 2u+2: both terms are negative.
- **Table.** The signs of q_e(e−1)(e−u)(e−u−1)(e−u−3) are −(or 0), −, −, −, +, sign q_{2u+4}, as stated. So there are at most two zeros with multiplicity.
- **Values at w = 1.** All reproduced. For p = 0, Q_4 has a zero at w = 1 with Q_4' = 10u(u−1)(u+2) > 0, which uses up one of the two zeros. So Q_4 is positive just to the right of 1 in every case, and "negative throughout" is excluded.
- **Descent.** θ_e g = w^{e+1}(w^{−e}g)', so property (P) passes down from Q_{k+1} to Q_k when Q_k(1) ≥ 0. This is used correctly four times.
- **Step 1 (ℓ = 1).** The derivative identity, the limit at p → ∞ and the monotonicity in u with equality at u = 2 are right.
- **Step 3.** Right, including strictness for 0 < ℓ < 1.
- **Numerical control.** On 144 pairs (m,p) with m from 1 to 30 and p from 0 to 500, at 60 digits, dF/dℓ has sign pattern "+" (49 times) or "+,−" (95 times), never anything else.

**m ≥ 1 is sharp.** For m < 1 the cone violates the inequality (J = 1.0026 at m = 0.9, 1.0101 at m = 0.3).

### Point 3. Lemma 2: correct

Rederived by hand:
- The formula L_B² = i/(2Na²).
- The triangle integral λP(1+2P²)/6.
- The part of B beyond the chord lies over |s| ≤ λ, and the disc beyond the chord lies inside the sector.
- The bound q: the mean of s² is at most λ²/3, and its coefficient 1−(2+P)/6 = (4−P)/6 is positive.
- The discriminant condition.

In ball arithmetic:

| N | q² | right side |
|---|---|---|
| 5 | 0.778670 | 0.788722 |
| 7 | 0.877312 | 0.911044 |
| 9 | 0.923124 | 0.963768 |
| 11 | 0.947600 | 0.990987 |

It also holds for every odd N up to 1001 directly. My own tail bound for N ≥ 11 is 1.0159 > 1; the author's constant 0.3821 is slightly wasteful but valid. For N = 3 the condition fails, as it must (the triangle).

The thin margin at N = 5 belongs to the method, not to the statement: the largest 12L_B² found by hill-climbing is 0.9711, the value of the regular pentagon.

### Point 4. Theorem A from the inequality: correct

- **Brunn–Minkowski.** It gives concavity of |K_t|^{1/m} with m = n−1, the right power.
- **"Nonincreasing".** It needs only (i): an even concave function on [−h,h] is nonincreasing on [0,h]. No central symmetry of K is used.
- **(i) cannot be dropped.** For φ = t one gets J = 3, 5.8, 19 at m = 1, 2, 5. For m = 1, triangles violate the bound itself.
- **Position.** A linear map of ℝ^m takes M to I, multiplies all |K_t| by one constant, and changes neither L_K nor the L_{K_t}.
- **Covariance.** Sections centred at 0 give no correlation between y and t, and E t = 0 by (i). So Cov K = xI ⊕ T/A with x = ∫cφ^m/A ≤ A'/(12A), and det Cov K/|K|² ≤ T A'^m/(12^m·4A^{m+3}). The powers of A are right.
- **"One fixed matrix".** Only the averaged covariance enters, so the hypothesis can be weakened: it suffices that (det of the mean of Cov K_t)^{1/m} ≤ A'/(12A), for example Cov(K_t) ≤ (φ(t)²/12)M with det M = 1. It cannot simply be dropped in this argument, because det^{1/m} is concave and averaging can only increase it. PROOF.md says this.
- **Equality (m ≥ 2).** φ is constant, so equality holds in Brunn–Minkowski, the sections are translates, and centred translates are equal. Correct.

Remark: the same computation with L_{K_t} ≤ L_0 gives L_K^{2n} ≤ L_0^{2(n−1)}/12. For N = 3 in Corollary 3 this yields L_K ≤ (4/3)^{1/6}/√12 ≈ 1.049/√12, from the planar bound for all bodies. This could be added.

### Point 5. Corollary 1: correct

- Base n = 1 is trivial.
- For n ≥ 2 each K_t with interior is invariant under **all** sign changes and permutations of x_2,…,x_n. So its covariance is scalar and it lies in the (smaller) class of 1-symmetric bodies in ℝ^{n−1}. The induction is sound.
- (i) follows from the sign change in x_1.
- The equality argument is correct, including the separate case n = 3, which is needed because K_0 could be a square or a diamond. In dimension 2 the diamond is a cube up to a linear map.
- In the larger class of Corollary 1 the same argument shows that equality for n ≥ 3 forces a parallelepiped.

### Point 6. Corollary 3 and the citation: correct

- **Source read:** M. Meckes, *On symmetric versions of Sylvester's problem*, [arXiv:math/0305411](https://arxiv.org/abs/math/0305411), Corollary 2.10(1): L_K ≤ L_P = 12^{−1/2} for every symmetric planar body K. It is derived from Theorem 2.9 (parallelograms maximise the moments of the area of random symmetric polygons). This is exactly what is used, with the same normalisation.
- **Second source.** I also checked the self-contained proof in `../sylvester-uncond/PROOF.md`, Lemma 4: det Cov is a convex quadratic in the horizontal displacement of a vertex pair, so vertices can be removed. It is right, so Corollary 3 does not depend on the citation.
- **Even N.** The rotation contains −I on the plane, so K_t = −K_t and the planar bound applies.
- **Reduction.** A linear symmetry of finite order N conjugate to a rotation becomes a rotation when Cov K = I (same eigenvalues, orthogonal). (i) comes from K = −K. A generator of the cyclic group rotates by 2π/N.
- **Groups.** O_h and I_h are covered and T_h is not. The remark on infinite groups is right.

### Point 7. Numerics (`ref_numeric.py`, floating point, exploration only)

- **Inequality.** Nelder–Mead ascent over five-piece concave profiles for 16 values of m between 1 and 200: sup log J = 0 to 4·10⁻¹⁵. The cone value tends to log(6/e²) = −0.208 as m → ∞.
- **Theorem A, K = −K in ℝ³ with C_N symmetry.** Hill-climbing gives L_K/L_cube up to 1.00000000 (N = 4), 0.98471 (5), 0.98726 (6), 0.98312 (7). For N = 3, which is not claimed, the best found is 0.99916.
- **Corollary 1 class.** 1.00000000 for n = 3 and 0.99999996 for n = 4.
- No counterexample to any claim was found.

## 3. Literature: the inequality is a Rényi entropy–variance inequality

Let X have the even density f(t) = φ(|t|)^m/(2A), and put α = 1+2/m. Then ∫f^α = 2A'/(2A)^α, and h_α(X) = (1−α)^{-1} log ∫f^α gives

e^{2h_α(X)} = (∫f^α)^{−m} = 4A^{m+2}/A'^m, while 12 Var(X) = 12T/A.

So Proposition 1 says exactly

**12 Var(X) ≤ e^{2h_α(X)}, α = 1+2/m, for symmetric X whose density f has f^{1/m} concave.**

- **[Białobrzeski–Nayar, arXiv:2108.10100](https://arxiv.org/abs/2108.10100)** (IEEE Trans. Inform. Theory 2023), Theorem 1, prove this for *all* symmetric log-concave X and α ≤ α* ≈ 1.2411, where (log α*)/(α*−1) = ½ log 6. Equality for α < α* holds only for uniform X.
  - If φ is concave then φ^m is log-concave. So **Proposition 1 with its equality case is contained in their theorem for m ≥ 2/(α*−1) = 8.2948**. That is every integer m ≥ 9, i.e. n ≥ 10.
  - For α > α* their extremal is the two-sided exponential and the inequality fails for log-concave densities. So for m < 8.29 the stronger hypothesis "φ concave" is really needed, and Section 1 of PROOF.md does something their theorem does not.
- **[Madiman–Nayar–Tkocz, arXiv:1811.00345](https://arxiv.org/abs/1811.00345)** prove the case α ≤ 1 (the limit m → ∞) and discuss the link with the slicing problem.
- **Method.** Both papers reduce to densities that are constant and then log-affine by a "degrees of freedom" argument going back to Fradelizi and Guédon. Section 1a is the 1/m-concave version of that reduction and should credit it. The final sign count differs.
- No classical two-line derivation (Berwald, Borell, Marshall–Olkin–Proschan) was found. With φ(0) = 1 one has 3T ≥ A³ and A' ≤ A, so the inequality is a trade-off between two one-sided bounds. It is an equality at both ends of the family when m = 1. I have not proved that no short derivation exists.
- I found no version for s-concave densities in arXiv, zbMATH or web searches. A Zenodo preprint of 1 December 2026 ([record 24725892](https://zenodo.org/records/24725892), only its abstract read) treats non-symmetric log-concave densities.

**Geometric statements.** The sharp symmetric bound is still quoted as a conjecture in [Kipp–Milman, arXiv:2611.41211](https://arxiv.org/abs/2611.41211) (30 November 2026). Known cases and related results found:
- n = 2: Meckes, see point 6.
- B_p^n for 1 ≤ p ≤ ∞: M. Schmuckenschläger, *Volume of intersections and sections of the unit ball of ℓ_p^n*, Proc. AMS 1998, as quoted by Meckes. PROOF.md should cite it next to Corollary 2.
- Unconditional bodies: L_K ≤ 1/√2 (Schmuckenschläger, Arch. Math. 58 (1992) 376–383; Bobkov–Nazarov), as quoted in Kipp's thesis. Corollary 1 replaces this by the sharp constant for 1-symmetric bodies.
- Kipp, [arXiv:2411.08722](https://arxiv.org/abs/2411.08722), Corollary 6.6: only a necessary condition for local maximisers among 1-symmetric bodies.
- [Fradelizi–Marín Sola, arXiv:2406.07406](https://arxiv.org/abs/2406.07406): equivalence of the sharp conjecture with an entropy inequality. No cases by symmetry were found there.
- Rademacher, Meyer–Reisner, Alonso-Gutiérrez and coauthors, Klartag–Lehec: no overlap found.

**Relative to `../slicing3d`** (local maximality of the cube; symmetric 3-polytopes with at most 8 facets; the octahedron): the present results are global and cover other bodies, and neither folder contains the other. The octahedron, a strict local maximiser there, is covered here by Corollary 1, with ratio 0.99527 consistent with J = 0.972 = 243/250 at the cone for m = 2.

## 4. Requested changes (none affects a proof)

1. Add the entropy formulation and cite Białobrzeski–Nayar, Madiman–Nayar–Tkocz and Fradelizi–Guédon. State that Proposition 1 is known for m ≥ 8.295 and claim novelty at most for m < 8.295.
2. Cite Schmuckenschläger for ℓ_p^n and Schmuckenschläger/Bobkov–Nazarov for the unconditional bound 1/√2.
3. Section 1, existence: "locally uniformly on [0,1)".
4. (V1) in `verify.py` is a check at m = 1,…,5 only. For real u the derivative check in `ref_exact.py` can be used.
5. Optional: say that m ≥ 1 is sharp, that (ii) can be weakened, and add the bound for N = 3.

## 5. Not checked

- Schmuckenschläger's two papers and Bobkov–Nazarov: not read. The publisher page returned an error and the zbMATH web page refused automated access, so I did not pursue it (the zbMATH API gave a short summary of the 1992 paper). The summary speaks of "an explicit numerical bound" for 1-unconditional bases. I rely on later quotations for its value 1/√2 and have not excluded a sharper remark on symmetric bases inside that paper.
- The proofs in Białobrzeski–Nayar were read only in part; I rely on their Theorem 1 as published.
- OpenAlex search was unavailable (service paused). A citation search for Białobrzeski–Nayar failed (rate limit); the one for Madiman–Nayar–Tkocz worked and showed nothing closer.
- hexagonmath.org and Zenodo were searched only through a general web search restricted to those sites.
- He–Leng (2005) and Wu–He (2007), in Chinese journals, are known to me only from a zbMATH summary: containment between two balls, and regular polyhedra in ℝ³.
- The author's `sanity.py` was read but not rerun; `ref_numeric.py` covers the same ground.
- Absence of an earlier source is not proof of novelty.

## 6. Rerun

With PY = a Python that has numpy, scipy, sympy, mpmath and python-flint:

    PY ref_exact.py      # exact and ball arithmetic, under a minute; ends with EXACT CHECKS DONE
    PY ref_numeric.py    # floating point, a few minutes, seed 20261225; ends with NUMERICS DONE

`ref_exact.py` prints the ten coefficients, the signs −1, −1, −1, −1, 1, None in the table for Q_4, the values Q_k(1), and the Lemma 2 table above ("None" means indefinite sign, as claimed for q_{2u+4}).
The author's `verify.py` was also rerun and prints ALL CHECKS PASSED.
