# The sharp symmetric slicing bound for bodies with isotropic sections along one axis: all 1-symmetric bodies, and all centrally symmetric bodies in R³ with a rotational symmetry of order at least 4

**AI-generated research draft. Not peer reviewed.**

**Source question.** For a convex body K ⊂ R^n let L_K = (det Cov K)^{1/(2n)}/|K|^{1/n}. Is L_K ≤ L_cube = 1/√12 for every K = −K?
([Kipp, arXiv:2407.01353](https://arxiv.org/abs/2407.01353), (1.2); [Kipp–Milman, arXiv:2611.41211](https://arxiv.org/abs/2611.41211). Kipp treats 1-symmetric bodies as a separate
class in [arXiv:2411.08722](https://arxiv.org/abs/2411.08722), Section 5, where only a necessary condition for local maximisers is given.)

**Verdict on the source question: PARTIAL** (it stays open for general K = −K, every n ≥ 3). **Complete for the classes in Corollaries 1–3.**

## 0. Results

**Theorem A.** Let n ≥ 2, m = n−1, and let K ⊂ R^n be a convex body with sections K_t = {y ∈ R^m : (y,t) ∈ K}. Suppose that

* (i) |K_t| = |K_{−t}| for all t;
* (ii) there is a fixed positive definite M such that, for almost every t with |K_t| > 0, K_t has centroid 0 and Cov(K_t) = c(t)M;
* (iii) L_{K_t} ≤ 1/√12 for almost every such t (automatic for m = 1).

Then L_K ≤ 1/√12. For n ≥ 3 equality holds only if K = K_0 × [−h,h] with L_{K_0} = 1/√12.

A convex body is *1-symmetric* if it is invariant under all changes of sign and all permutations of the coordinates.

**Corollary 1 (every dimension).** Let K ⊂ R^n be invariant under all changes of sign of the coordinates and under all permutations of x_2,…,x_n. Then L_K ≤ 1/√12. In particular this holds for every 1-symmetric convex body.
For n ≥ 3 a 1-symmetric body with equality is a cube.

**Corollary 2 (warped products).** Let C ⊂ R^m have centroid 0 and L_C ≤ 1/√12, and let φ ≥ 0 be an even concave function on an interval [−h,h], φ ≢ 0. Then K = {(y,t) : |t| ≤ h, y ∈ φ(t)C} has L_K ≤ 1/√12. In particular the class of
symmetric bodies that satisfy the conjecture is closed under ℓ_p-sums with a segment, 1 ≤ p ≤ ∞, and contains all convex bodies of revolution that are symmetric about a hyperplane orthogonal to the axis.

**Corollary 3 (R³).** Let K = −K ⊂ R³ have a linear symmetry that is conjugate to a rotation of finite order at least 4. Then L_K ≤ 1/√12.

So for K = −K in R³ the conjecture remains open only if all rotations in the symmetry group (in the position Cov K = I) have order 1, 2 or 3. (An infinite closed symmetry group contains rotations of order 4.)
Bodies with cubical (O_h) or icosahedral (I_h) symmetry are covered; the pyritohedral group T_h is not.

*Not claimed.* The conjecture for unconditional bodies; for bodies in R³ whose rotational symmetries have order at most 3; or for bodies with a permutation group smaller than required in Corollary 1. Equality cases in Corollary 3 are not discussed.

*External inputs.* Brunn–Minkowski; and in Corollary 3 the known planar inequality L_B ≤ 1/√12 for B = −B ⊂ R² ([Meckes, arXiv:math/0305411](https://arxiv.org/abs/math/0305411), Cor. 2.10; a proof is also in ../sylvester-uncond/PROOF.md, Lemma 4).
No 2026 preprint is used.

The marks (V1)–(V5) refer to exact symbolic checks in `verify.py`.

## 1. A one-dimensional inequality

Let 𝒞 be the set of functions φ ≥ 0 on a compact interval [0,h], h > 0, that are concave, continuous, nonincreasing, and not identically 0.

**Proposition 1.** Let m ≥ 1 be real and φ ∈ 𝒞. Then

(1)  3 ∫t²φ^m dt · (∫φ^{m+2} dt)^m ≤ (∫φ^m dt)^{m+3}.

For m > 1 equality holds only for constant φ. For m = 1 it holds only for constant φ and for φ = c(1−t/h).

Write J(φ) for the left side divided by the right side. J does not change if φ is multiplied by a constant or t is rescaled. So we may take h = 1, φ(0) = 1; then φ ≥ 1−t.
A maximiser of J exists: a sequence of such functions has a subsequence converging locally uniformly on (0,1) to a concave nonincreasing function (made continuous at the end points), the integrals converge by dominated convergence, and ∫φ^m ≥ 1/(m+1).

### 1a. A maximiser has at most one kink

Let φ be a maximiser. There is a finite or σ-finite measure μ ≥ 0 on [0,h), with an atom −φ'(0+) at 0 if this is positive, such that φ(t) = φ(0) − ∫_{[0,h)}(t−y)_+dμ(y). *Claim: the support of μ in [0,h) has at most one point.*

Otherwise choose disjoint S_1, S_2 ⊂ [0,h), relatively compact in [0,h), with μ(S_i) > 0, put φ_i(t) = ∫_{S_i}(t−y)_+dμ(y), and E = span{1,φ_1,φ_2}. E has dimension 3, and its elements are Lipschitz. Note φ > 0 on [0,h). Let
𝓛: E → R², 𝓛κ = ∫φ^{m−1}κ·(1,t²)dt.

It is enough to find H ≢ 0 with ∫H = ∫t²H = 0 such that φ^m+H and φ^m−H are m-th powers of elements of 𝒞. Then the functions (φ^m±H)^{1/m} have the same ∫φ^m and ∫t²φ^m as φ, and by strict convexity of x ↦ x^{(m+2)/m} the sum of their integrals
∫(·)^{m+2} exceeds 2∫φ^{m+2}. So one of them has larger J, a contradiction.

*Case A: there is κ ≠ 0 in ker 𝓛 with φ(h) > 0 or κ(h) = 0.* Take H = sφ^{m−1}κ with small s > 0. Then φ^m±H = φ^{m−1}(φ±sκ). The function φ±sκ is concave and nonincreasing, because it is a constant minus the integral of (t−y)_+ against the measure μ with its restrictions to S_1, S_2 multiplied by factors near 1.
It is ≥ 0: clear if φ(h) > 0; if κ(h) = 0 use |κ| ≤ C(h−t) and φ ≥ φ(0)(h−t)/h. The m-th root is φ^{1−1/m}(φ±sκ)^{1/m}, a weighted geometric mean of nonnegative concave nonincreasing functions, so it is in 𝒞.

*Case B: φ(h) = 0 and there is no such κ.* Then ker 𝓛 ∩ {κ(h) = 0} = 0, so dim ker 𝓛 = 1 and 𝓛 is onto. Let ker 𝓛 be spanned by κ* with κ*(h) < 0. The map Ψ: E → R²,
Ψ(κ) = ∫[φ^{m−1}(φ+κ)_+ − φ^m](1,t²)dt
is C¹ near 0, since for small κ the concave function φ+κ is positive at 0 and so has at most one zero in [0,h]. Also Ψ(0) = 0 and DΨ(0) = 𝓛 is onto. By the implicit function theorem there is a curve κ_s = sκ*+o(s) in E, s > 0 small, with Ψ(κ_s) = 0.
Fix a small s, write κ = κ_s and H = φ^{m−1}(φ+κ)_+ − φ^m. Since κ(h) < 0, H ≢ 0, and φ+κ is positive exactly on some [0,h_1), 0 < h_1 < h.

* φ^m+H = φ^{m−1}(φ+κ)_+. On [0,h_1] its m-th root is a geometric mean as in Case A, so this function is the m-th power of an element of 𝒞 on [0,h_1].
* φ^m−H = 2φ^m − φ^{m−1}(φ+κ)_+ equals φ^{m−1}(φ−κ) on [0,h_1] and 2φ^m on [h_1,h]. Let G be its m-th root. It is continuous, as φ+κ = 0 at h_1. On [0,h_1] the function φ−κ is concave and nonincreasing, and for small s it is ≥ 0
 (κ < 0 near h, and away from h φ is bounded below). So G is concave on [0,h_1], and G = 2^{1/m}φ is concave on [h_1,h]. At h_1 we have φ−κ = 2φ, so with left derivatives
 (log G)'(h_1−) = (1−1/m)φ'/φ + (φ'−κ')/(2mφ) = φ'/φ − (φ+κ)'/(2mφ) ≥ φ'(h_1−)/φ(h_1) ≥ (log G)'(h_1+),
 because φ+κ is nonincreasing. So G is concave on [0,h], nonincreasing, and G ∈ 𝒞. ∎ (Claim)

So a maximiser is constant, or after scaling (φ(0) = 1, slope −1 after the kink) it is one of the functions

φ_{p,ℓ}(t) = 1 on [0,p], φ_{p,ℓ}(t) = 1−(t−p) on [p,p+ℓ], p ≥ 0, 0 < ℓ ≤ 1.

### 1b. The two-parameter family

Put u = m+1 ≥ 2, A = ∫φ_{p,ℓ}^m, A' = ∫φ_{p,ℓ}^{m+2}, T = ∫t²φ_{p,ℓ}^m, and F(p,ℓ) = −log J(φ_{p,ℓ}) = (m+3)log A − m log A' − log(3T). We show F(p,ℓ) ≥ 0.

**Step 1: ℓ = 1.** Here uA = up+1, (u+2)A' = (u+2)p+1, and
3u(u+1)(u+2)T = D(p) := u(u+1)(u+2)p³+3(u+1)(u+2)p²+6(u+2)p+6.
Let G(p) = F(p,1). Then G'(p) = (m+3)/A − m/A' − (dT/dp)/T, and clearing positive denominators, −G'(p) has the sign of (V4)

3(u(u+1)p²+2(u+1)p+2)(up+1)((u+2)p+1) − (3up+1)D(p) = 2(u−1)p·(u(u+1)p²−3p−3).

So G increases and then decreases on [0,∞), and G(p) → 0 as p → ∞. Hence G ≥ min(G(0),0). Finally G(0) ≥ 0 says ((u+2)/u)^u·(u+1)/u ≥ 6. At u = 2 there is equality.
The logarithmic derivative of the left side in u is log(1+2/u) − 2/(u+2) − 1/(u(u+1)) ≥ 2/(u+1) − 2/(u+2) − 1/(u(u+1)) = (u−2)/(u(u+1)(u+2)) ≥ 0, by log(1+y) ≥ 2y/(2+y). So G ≥ 0, and G(p) = 0 only for p = 0, u = 2.

**Step 2: for fixed p, F(p,·) on (0,1] is increasing, or first increasing and then decreasing.** We have ∂F/∂ℓ = φ^m·B with φ = 1−ℓ, t = p+ℓ,
B = (m+3)/A − mφ²/A' − t²/T.
Let 0 < ℓ < 1, w = 1/(1−ℓ) ∈ (1,∞), W = w^{−u}, c_1 = up+1, c_2 = (u+2)p+1. Then (V1)

uA = c_1−W, (u+2)A' = c_2−Ww^{−2},
T = p³/3+p²/u+2p/(u(u+1))+2/(u(u+1)(u+2)) − W[(p+1)²/u − 2(p+1)/((u+1)w) + 1/((u+2)w²)].

(The closed forms for real u follow by the substitution r = 1−s in ∫_0^ℓ(p+s)^j(1−s)^k ds.) B has the sign of

Q(w) = w^{2u+4}{(u+2)[uc_2 − (u−1)c_1w^{−2} − Ww^{−2}]T − (p+1−w^{−1})²(c_1−W)(c_2−Ww^{−2})} = Σ_e q_e w^e,

where e runs through the ten exponents 1, 2, u, u+1, u+2, u+3, u+4, 2u+2, 2u+3, 2u+4 and (V2)

* q_1 = −2(p+1)/(u+1), q_2 = 2(p+1)²/u, q_u = uc_1, q_{u+1} = −2(p+1)c_1(u²+2u−1)/(u+1), q_{u+3} = 2(p+1)(u²+u−1)c_2/(u+1), q_{u+4} = −(p+1)²(u+1)c_2, q_{2u+3} = 2(p+1)c_1c_2;
* q_{u+2} > 0 and q_{2u+2} < 0 for u ≥ 2, p ≥ 0; q_{2u+4} = (u−1)c_2(u(u+1)p³−3(u+1)p²−3(u+2)p−3)/(3(u+1)) can have either sign.

(For u = 2 two pairs of exponents coincide. This does not affect what follows.)

Let θ_e g = w g' − e g = w^{e+1}(w^{−e}g)'. Put Q_0 = Q, Q_1 = θ_1Q_0, Q_2 = θ_uQ_1, Q_3 = θ_{u+1}Q_2, Q_4 = θ_{u+3}Q_3. The coefficient of w^e in Q_4 is q_e(e−1)(e−u)(e−u−1)(e−u−3). For the remaining exponents its sign is:

| e | 2 | u+2 | u+4 | 2u+2 | 2u+3 | 2u+4 |
|---|---|---|---|---|---|---|
| sign | − (0 if u = 2) | − | − | − | + | sign of q_{2u+4} |

By Descartes' rule for real exponents Q_4 has at most two zeros in (0,∞) with multiplicity, and its sign pattern on (0,∞) is −,+ or −,+,− (it is negative near 0; it could also be negative throughout). The values at w = 1 are (V3)

* Q_0(1) = 0, Q_1(1) = (2/3)p⁴u(u−1)(u+2), Q_2(1) = (2/3)p³u(u−1)(u+2)(3pu+5p+4), Q_3(1) = p²·(positive), Q_4(1) = p·(positive), all ≥ 0;
* for p = 0: Q_4(1) = 0 and Q_4'(1) = 10u(u−1)(u+2) > 0.

So in every case Q_4 > 0 just to the right of 1, and on (1,∞) Q_4 is positive, or first positive and then negative. This property (P) passes from Q_{k+1} to Q_k: w^{−e}Q_k is ≥ 0 at w = 1, first strictly increasing and then possibly strictly decreasing; so it is positive, or first positive and then negative.
Thus Q = Q_0 has property (P), which is the assertion of Step 2.

**Step 3.** As ℓ → 0, F(p,ℓ) → 0: for p > 0 this is F for a constant function, and for p = 0 rescale φ_{0,ℓ} to [0,1], where it tends to 1 uniformly. By Step 2, F(p,ℓ) ≥ min(0,F(p,1)) ≥ 0, with strict inequality for 0 < ℓ < 1. With Step 1 this proves (1) and the equality cases. ∎

## 2. Proof of Theorem A

By a linear map of R^m take M = I. Let 2h be the length of the projection of K to the t-axis; by (i) it is [−h,h]. Put φ(t) = |K_t|^{1/m}, concave by Brunn–Minkowski and even, so nonincreasing on [0,h] (redefine it at h by continuity). By (ii) and (iii), Cov(K_t) = c(t)I with c(t) ≤ φ(t)²/12.
With integrals over [0,h] let A = ∫φ^m, A' = ∫φ^{m+2}, T = ∫t²φ^m. Then |K| = 2A, K has centroid 0, there is no correlation between y and t since the sections are centred, Var(t) = T/A, and Cov(y) = xI with x = ∫c φ^m/A ≤ A'/(12A). So

L_K^{2n} = det Cov(K)/|K|² ≤ T A'^m/(12^m·4A^{m+3}) ≤ 1/(12^m·4·3) = 12^{−n}

by (1). If equality holds and m ≥ 2, then φ is constant and L_{K_t} = 1/√12 for almost all t. Constant |K_t| means equality in Brunn–Minkowski, so all K_t, |t| < h, are translates of each other, hence equal by (ii). ∎

## 3. The corollaries

*Corollary 1.* Induction on n. For n = 1 every interval has L = 1/√12. Let n ≥ 2. The body is symmetric in the coordinate t = x_1. A section K_t with nonempty interior is, in the coordinates x_2,…,x_n, invariant under all sign changes and permutations. So its centroid is 0, its covariance is a multiple of I, and it satisfies the assumption of Corollary 1 in
dimension n−1, so L_{K_t} ≤ 1/√12. Apply Theorem A. 

*Equality.* Let K be 1-symmetric with equality, n ≥ 3. By Theorem A K = [−h,h]×K_0 (first factor the x_1-axis), K_0 is 1-symmetric with equality, and by symmetry K_0 ⊂ [−h,h]^{n−1}, where h is attained as a coordinate. If n ≥ 4, then K_0 is a cube by induction, so K_0 = [−h,h]^{n−1}. If n = 3, then (h,0,0) ∈ K, so (0,h,0) ∈ K,
so (h,0) ∈ K_0, so (h,h,0) ∈ K, so (0,h,h) ∈ K, so (h,h) ∈ K_0 and K_0 = [−h,h]². ∎

*Corollary 2.* K is convex: if y_i ∈ φ(t_i)C, then λy_1+(1−λ)y_2 ∈ (λφ(t_1)+(1−λ)φ(t_2))C ⊂ φ(λt_1+(1−λ)t_2)C, as 0 ∈ C. The sections are φ(t)C, so (i)–(iii) hold. For the ℓ_p-sum of C = −C and [−1,1] take φ(t) = (1−|t|^p)^{1/p}. For bodies of revolution C is a ball, whose isotropic constant is at most 1/√12
(iterate this very statement: the ball in R^m has ball sections; start from the segment). ∎

*Corollary 3.* A compact group of linear symmetries preserves Cov(K); normalise Cov K = I, so the symmetries are orthogonal. Let K be invariant under a rotation of order N ≥ 4 about the t-axis. As K = −K, (i) holds. Each K_t is invariant under a planar rotation of order N ≥ 3, so its centroid is 0 and its covariance is a multiple of I_2. By Theorem A it is enough to show:

**Lemma 2.** If B ⊂ R² is a convex body invariant under the rotation by 2π/N about 0, N ≥ 4, then L_B² ≤ 1/12.

*Proof.* If N is even, B = −B and this is the planar inequality quoted above. Let N ≥ 5 be odd. Scale so that max{|x| : x ∈ B} = 1, attained at x_1, and let x_2 be the image of x_1 under the rotation by 2π/N. Put P = cos(π/N), λ = sin(π/N). In the sector between the rays through x_1, x_2 let a be the area of B and i the integral of |x|² over B; Cov(B) is
scalar, so L_B² = i/(2Na²). In the sector B contains the triangle 0x_1x_2, of area λP, on which |x|² has integral λP(1+2P²)/6. The rest of B in the sector is, in coordinates (s,y) parallel and orthogonal to x_1x_2, {|s| ≤ λ, P ≤ y ≤ g(s)}, with g concave, P ≤ g(s) ≤ √(1−s²) ≤ 1−s²/2. Let c be its area.
For fixed s the mean of y² is (P²+Pg+g²)/3 ≤ (1+P+P²)/3 − s²(2+P)/6. The mean of s² over this region is at most λ²/3 (replace g−P by its even part, which is nonincreasing in |s|). So the mean of |x|² = s²+y² over the region is at most
q = (1+P+P²)/3 + λ²(4−P)/18 ≤ (2+P)/3.
Hence i ≤ λP(1+2P²)/6+qc and a = λP+c for any upper bound q, and i ≤ Na²/6 follows if (N/6)a² − qa + λP(q−(1+2P²)/6) ≥ 0 for all a, i.e. if

q² ≤ 4(N/6)λP(q−(1+2P²)/6).

For N = 5, 7, 9 this holds with the first value of q: 0.7787 < 0.7887, 0.8774 < 0.9110, 0.9232 < 0.9637 (V5). For N ≥ 11 use q = (2+P)/3 ≤ 1, so that q−(1+2P²)/6 = (3+2P−2P²)/6. Let f = π/N, f² ≤ 0.0816, e = 1−P. Then NλP = (N/2)sin 2f ≥ π(1−2f²/3), and (3+2P−2P²)/6 = ½+e(1−e)/3 ≥ ½(1+0.3098f²) by
e ≥ f²/2−f⁴/24, 1−e ≥ 0.939. So the right side is at least (π/3)(1−0.3821f²) > 1 ≥ q² (V5). ∎

## 4. Verification

    python verify.py     # sympy and mpmath, under a minute; do not use -O
    python sanity.py     # floating point, not part of the proof

`verify.py` checks (V1) for m = 1,…,5, (V2)–(V4) as identities in p and u (positivity: all coefficients in p and u−2 are positive), and (V5) in interval arithmetic. It ends with `ALL CHECKS PASSED`.
`sanity.py`: the largest J on 20,000 random profiles is 0.999996; the largest L_K/L_cube on random 1-symmetric polytopes is 0.9995 (n = 3) and 0.9939 (n = 4), and 1.000000 on random K = −K ⊂ R³ with a rotation of order 4 to 7.

## 5. Notes for a referee

* The steps to read most carefully: Section 1a, Case B (the perturbation moves the end point of the support); Section 1b, Step 2 (the elimination and the sign table; the exponent 2 and the coincidences at u = 2).
* The inequality is close to sharp at the far end of the family: for the cone (p = 0, ℓ = 1) J = 1 at m = 1 and 0.972 at m = 2 (the octahedron). So no lossy estimate of J can replace Section 1b.
* The induction in Corollary 1 does not extend to general unconditional bodies: the second moments of the sections in different directions need not be proportional, and Hölder's inequality then goes the wrong way.
* Literature, 25 December 2026: web searches (also restricted to arXiv, Zenodo and hexagonmath.org), the titles returned by an arXiv query for "isotropic constant", and an OpenAlex full-text query for "isotropic constant" with "1-symmetric" (first 20 of 24 titles) showed no earlier statement of Theorem A or its corollaries.
  zbMATH and the full texts were not searched. This does not establish novelty. The planar case of the conjecture is known.

## Remarks added after the review

An independent AI referee rederived the one-variable inequality (all real m ≥ 1, with equality cases), Theorem A,
Corollaries 1–3 and Lemma 2, and found **no error and no gap** ([report](../slicing-axial-review/REPORT.md)). This
is not human peer review. The additions below have not been carried out in the text above.

1. **Part of the one-variable inequality is known, and the text must say so.** With α = 1 + 2/m the inequality says
   exactly 12 Var(X) ≤ exp(2h_α(X)), h_α the Rényi entropy, for symmetric X whose density f has f^{1/m} concave.
   M. Białobrzeski and P. Nayar (arXiv:2108.10100, Theorem 1) prove this for all symmetric log-concave X when
   α ≤ 1.2411. So the inequality is already known for m ≥ 8.295, and Theorem A for n ≥ 10 follows from their theorem
   in a few lines. For smaller m their extremal changes and concavity of φ is really needed; there the referee found
   no earlier source, except m = 1 (the planar case). Novelty of the inequality may be claimed at most for m < 8.295.
2. **Method credit.** The one-kink reduction is the analogue of the "degrees of freedom" method (Fradelizi–Guédon;
   Madiman–Nayar–Tkocz) and should credit it. No two-line derivation from Berwald, Borell or
   Marshall–Olkin–Proschan was found.
3. **Checks made.** Section 1a: the maximiser exists and the class is closed under the perturbations; the Case B
   junction inequality points the right way (also run numerically for m = 1, 1.7, 3, 8). Say "locally uniformly on
   [0,1)" in the existence step. Section 1b, Step 2: the referee's symbolic code, with u and p symbolic, reproduces
   all ten coefficients, the sign table and the values at w = 1 for all real u (the author's script checks the
   closed forms only for m = 1,…,5); exponents coincide only at u = 2, harmlessly. Lemma 2: ball arithmetic confirms
   0.77867 < 0.78872 at N = 5 and the inequality for every odd N up to 1001; a tail bound covers N ≥ 11.
4. **Sharpness of hypotheses.** Hypothesis (i) with Brunn–Minkowski gives "nonincreasing", and (i) cannot be
   dropped; m ≥ 1 is sharp (the cone violates the inequality for m < 1).
5. **The planar input.** Meckes's Corollary 2.10(1) (source read) is exactly the bound used; the proof in
   [sylvester-uncond](../sylvester-uncond/PROOF.md), Lemma 4, also checks, so Corollary 3 does not depend on the
   citation.
6. **Geometric statements.** No earlier source found for Theorem A, Corollary 1 or Corollary 3. The sharp symmetric
   bound was still quoted as a conjecture on 30 November 2026 (Kipp–Milman, arXiv:2611.41211). Earlier results to
   cite: ℓ_p balls (Schmuckenschläger); L_K ≤ 1/√2 for unconditional bodies (Schmuckenschläger; Bobkov–Nazarov).
   [slicing3d](../slicing3d/PROOF.md) and this text do not contain one another; the values for the octahedron agree.
7. **Optional.** The same argument gives L_K ≤ 1.049/√12 for K = −K ⊂ ℝ³ with a rotation of order 3.
8. **Not checked.** Schmuckenschläger's 1992 paper (Arch. Math. 58) could not be read; its zbMATH summary mentions
   only "an explicit numerical bound" for unconditional bases, and someone with access should look for a sharper
   remark on symmetric bases. The Białobrzeski–Nayar proof was read only in part. OpenAlex search was down.
