# Sylvester–Blaschke in dimension 3 for bodies with a non-tetrahedral symmetry

**AI-generated research draft. Not peer reviewed.** This is a PARTIAL result. The conjecture for all convex bodies in dimension d ≥ 3 is **not** proved here.

**The main results depend on a recent preprint.** They use the theorem that simplices maximise the isotropic constant, [Theorem 1.1 of "A sharp entropy bound and the simplex inequality for isotropic constants", 5 October 2026](https://github.com/openai/math/blob/main/preprints/A-sharp-entropy-bound-and-the-simplex-inequality-for-isotropic-constants-October-5-2026/isotropic-simplex.pdf). I read its statement and the outline of its argument, but did not referee its proof. Everything else is proved below or cited to classical sources.

## 0. Question and results

For a convex body K ⊂ R^d with volume |K|, let S(K) = E|conv(X_0,…,X_d)| / |K|, with X_i independent and uniform in K. The conjecture is S(K) ≤ S(Δ) for a simplex Δ ([Campi–Colesanti–Gronchi 1999](https://rendiconti.dmi.units.it/volumi/31/06.pdf); see also [Ambrus–Böröczky](https://arxiv.org/abs/1005.5024) and [Marckert–Morin](https://arxiv.org/abs/2411.08456)). It is known for d = 2 and open for d ≥ 3. For d = 3, S(Δ) = 13/720 − π²/15015 (Buchta–Reitzner).

Write L_K = (det Cov(K)/|K|²)^{1/(2d)} and f_d = L_Δ^d = d!/((d+1)^{(d+1)/2}(d+2)^{d/2}). The cited theorem is

    (I)   L_K ≤ L_Δ, with equality only for simplices.

**Theorem 1 (d = 3, threshold; does not use (I)).** Let c_3 = 0.879931…. If L_K³ ≤ 0.8799 L_Δ³, then S(K) < S(Δ).

**Theorem 2 (d = 3, all bodies; uses (I)).** S(K) < 1.1365 S(Δ) for every convex body K ⊂ R³.

**Theorem 3 (d = 3, main result; uses (I)).** Let K ⊂ R³ be a convex body whose group of affine symmetries is not affinely conjugate to a subgroup of the symmetry group of a tetrahedron. Then S(K) < S(Δ).

Explicitly, the hypothesis of Theorem 3 holds exactly when K has at least one of:

* (a) a centre of symmetry;
* (b) an affine symmetry conjugate to a rotation of finite order n ≥ 4 about an axis (this includes all bodies of revolution);
* (c) an affine symmetry conjugate to a rotation of order 3, together with either the reflection in the plane orthogonal to its axis or a half-turn about a line orthogonal to its axis.

**Theorem 4 (d = 3; does not use (I)).** S(K) < S(Δ) for every direct sum K = B ⊕ I of a planar convex body and a segment.

**Theorem 5 (all d ≥ 2; does not use (I)).** If L_K ≤ (1 − 11 log d / d) L_Δ, then S(K) < S(Δ).

**Theorem 6 (uses (I)).** If K ⊂ R^d is a body of revolution about an axis (invariant under O(d−1)) and d ≥ 41, then S(K) < S(Δ).

Not claimed: any statement for d = 3 bodies outside these classes, or bodies of revolution for 4 ≤ d ≤ 40. The numerical inequalities marked [V] are checked in ball arithmetic by `verify.py`.

## 1. Fixed covariance: balls maximise S(K)/L_K^d

**Lemma 1.** For every d and K, S(K)/L_K^d ≤ S(B)/L_B^d, where B is a ball.

*Proof.* Put m = d+1. By affine invariance assume K has centroid 0 and covariance I. For a compactly supported law ν on R^d let Z_ν = ∫ [0,(1,x)] dν(x) ⊂ R^m, a zonoid. If the X_i are independent with law ν, then E|det((1,X_i))_{i=0..d}| = m!|Z_ν|, and this determinant is d! times the volume of the simplex.

*Rotation average.* Let ν be uniform on K and ν̄ its average over O(d). Then Z_ν̄ is the Minkowski average of the images of Z_ν under diag(1,O), so |Z_ν̄| ≥ |Z_ν| by Brunn–Minkowski. Since K is star-shaped about 0 with radial function ρ, ν̄ is a mixture of uniform laws on balls of random radius R, where the law of R is that of ρ(u) under the density ρ^d/∫ρ^d dσ on the sphere (σ uniform probability). From E|X|² = d we get E R² = d+2.

*Comparison with one ball.* Let B have radius R_0 = √(d+2), so B has covariance I. Let Y_i be independent uniform in B and ψ(x) = E|det((1,x),(1,Y_1),…,(1,Y_d))| / E|det((1,Y_0),…,(1,Y_d))|. Minkowski's first inequality for Z_B and Z_ν̄ reads (|Z_ν̄|/|Z_B|)^{1/m} ≤ ∫ψ dν̄ = E Φ(R²), where Φ(s) is the mean of ψ over the uniform law on the ball of radius √s. Clearly Φ(R_0²) = 1. It remains to show that Φ is concave, because then E Φ(R²) ≤ Φ(E R²) = 1.

*Concavity.* Rescale so that R_0 = 1. By the affine Blaschke–Petkantschin formula, the hyperplane through Y_1,…,Y_d, weighted by the (d−1)-volume v of their simplex, has uniform normal and signed distance p with density proportional to E_H[v²]|B∩H|^d ∝ w(p) = (1−p²)_+^{(d−1)(d+2)/2}. One factor v is the Jacobian and the other comes from the determinant, which is a constant times v·dist(x,H). For U uniform in the ball of radius R, a fixed coordinate of U is Rt, where t has density proportional to g(t) = (1−t²)_+^{(d−1)/2}. Hence, for a constant C > 0,

    Φ(R²) = C ∬ w(p) g(t) |p − Rt| dp dt,
    dΦ(R²)/dR = C ∫ g(t) t W(Rt) dt,     W(y) = ∫_{−y}^{y} w.

So dΦ/ds at s = R² equals (C/2) ∫ g(t) t² [W(Rt)/(Rt)] dt. As w is even and nonincreasing on [0,∞), W(y)/y is even and nonincreasing in |y|. Thus dΦ/ds is nonincreasing. ∎

*Constants, d = 3.* S(B) = 9/715 (Kingman) and L_B³ = 5^{−3/2}/(4π/3). Hence

    c_3 := (S(Δ)/f_3)/(S(B)/L_B³) = 0.879931… > 0.8799,   1/c_3 < 1.1365.   [V]

*Proof of Theorem 1.* S(K) ≤ (S(B)/L_B³) L_K³ ≤ (0.8799/c_3) S(Δ) < S(Δ). ∎

*Proof of Theorem 2.* S(K) ≤ (S(B)/L_B³) L_K³ ≤ (S(B)/L_B³) f_3 = S(Δ)/c_3 by (I). ∎

*Proof of Theorem 4.* Covariance determinants and volumes multiply over direct sums, so L_K³ = L_B²·L_I with L_I = 12^{−1/2} = f_1. In the plane L_B² ≤ f_2 is classical (Campi–Colesanti–Gronchi; Saroglou for uniqueness). So L_K³/f_3 ≤ f_1f_2/f_3 = 0.82817… < 0.8799 [V]. ∎

## 2. Reduction of Theorem 3 to three cases

The affine symmetry group of K is compact and fixes the centroid. Normalise K to have centroid 0 and covariance I. The group is then a closed subgroup G of O(3). Let T_d be the full symmetry group of a regular tetrahedron centred at 0. Its rotations have order at most 3.

Suppose none of (a), (b), (c) holds. An infinite closed G contains a circle of rotations, hence a rotation of order 5, which is excluded. So G is finite with rotation subgroup H, all of whose rotations have order at most 3. From the classification, H is C1, C2, C3, D2, D3 or T. D3 is excluded by (c) (half-turn about an orthogonal line).

If G = H, then G is conjugate into T_d. Otherwise H has index 2 in G and −1 ∉ G, so G' = H ∪ (−(G∖H)) is a finite rotation group containing H with index 2. The options are:

| H | G' | G |
|---|---|---|
| C1 | C2 | generated by a reflection; in T_d |
| C2 | C4 | generated by a rotoreflection of order 4; in T_d |
| C2 | D2 | C2v; in T_d |
| C3 | C6 | contains the reflection orthogonal to the axis; excluded by (c) |
| C3 | D3 | C3v; in T_d |
| D2 | D4 | D2d; in T_d |
| T | O | T_d |

So G is conjugate into T_d. Conversely each of (a), (b), (c) prevents this: T_d contains neither −1 nor a rotation of order ≥ 4, and the groups in (c) contain D3, or −1 times a rotation of order 6, neither of which is in T_d.

By Theorem 1 it now suffices to prove L_K³ ≤ 0.8799 f_3 in each of the three cases.

## 3. Section replacement

**Lemma 2.** Let K ⊂ R³ have centroid 0 and be invariant under the rotation of order n ≥ 3 about the z-axis. Let A(z) = |K_z| be the area of its horizontal section, and Δ_0 a regular triangle of area 1 centred at 0. Then K* = {(A(z)^{1/2}x, z) : x ∈ Δ_0} is a convex body. If L²(K_z) ≤ λ f_2 for almost every z with A(z) > 0, then L_K³ ≤ λ L_{K*}³ ≤ λ f_3.

*Proof.* A^{1/2} is concave by Brunn–Minkowski and 0 ∈ Δ_0, so K* is convex. The bodies K and K* have the same A, hence the same volume and the same variance in z. Every section of either body is invariant under a rotation of order ≥ 3, so its centroid is on the axis and its covariance is a multiple s(z)I_2 with s(z) = L²(section)·A(z). So both covariance matrices are diagonal, with horizontal entries A-weighted averages of s(z). For K this is at most λ times the value for K*, because L²(Δ_0) = f_2. Therefore det Cov(K) ≤ λ² det Cov(K*). The last inequality is (I) for K*. ∎

## 4. Case (b): a rotation of order n ≥ 4

By Lemma 2 it suffices that every planar convex body B invariant under rotation by 2π/n about 0, with n ≥ 4, satisfies L_B² ≤ 0.8799 f_2.

**n even.** Then B = −B, and I claim L_B² ≤ 1/12 = 0.866… f_2 < 0.8799 f_2 [V]. By approximation let B be a centrally symmetric polygon with at least 6 vertices. Let v be a vertex with neighbours u, w and choose coordinates with uw horizontal at height y_0 and v above it. The vertices −u, −w lie at height −y_0 and below the line uw. They are distinct from u, w, so y_0 > 0. Move v horizontally and −v oppositely. This shifts each horizontal chord by sβ(y), with β odd, continuous and supported on the two disjoint ears. Area is preserved, and

    det Cov(s) = E(x+sβ)² E y² − (E(x+sβ)y)²

is a quadratic in s with leading coefficient Eβ²Ey² − (Eβy)² ≥ 0. So it is at most its value at one of the two ends of the interval on which the vertices stay in convex position. These ends are finite, and there the number of vertices has dropped by at least two. Repeating leads to a parallelogram, for which L² = 1/12.

**n odd, n ≥ 5.** Scale so that max{|x| : x ∈ B} = 1, attained at x_1, and let x_2 be its rotation by 2π/n. Put p = cos(π/n), ℓ = sin(π/n). Consider the sector between the rays through x_1 and x_2, and write a for the area of B in this sector and i for the integral of |x|² over it. Since the covariance is a multiple of the identity, L_B² = i/(2na²).

The sector contains the triangle 0x_1x_2, of area ℓp, over which the integral of |x|² is ℓp(1+2p²)/6. The rest of B in the sector lies beyond the chord x_1x_2 and in the unit disc. It is {(t,y): |t| ≤ ℓ, p ≤ y ≤ p+h(t)} in coordinates along and orthogonal to the chord, with h ≥ 0 concave and p + h ≤ 1. Let c be its area. The mean of t² over it is at most ℓ²/3: replace h by its even part, which is nonincreasing in |t|. The mean of y² is at most that over [p,1], which is (1+p+p²)/3. So the mean of |x|² there is at most q = (2+p)/3, and

    i ≤ ℓp(1+2p²)/6 + q c,   a = ℓp + c.

With λ_2 = 2·0.8799 f_2, the required i ≤ λ_2 n a² follows if λ_2 n a² − qa + ℓp(3+2p−2p²)/6 ≥ 0 for all a, i.e. if

    q² ≤ 4 λ_2 n ℓp (3+2p−2p²)/6.                                        (1)

This is checked for n = 5, 7 [V] (0.87673 < 0.88819 and 0.93507 < 0.98188). For n ≥ 9 let φ = π/n, so φ² ≤ 0.1219, and e = 1 − p. Then nℓp = (n/2) sin 2φ ≥ π(1 − 2φ²/3), and (3+2p−2p²)/6 = 1/2 + e(1−e)/3 ≥ (1/2)(1 + 0.3098φ²), using e ≥ φ²/2 − φ⁴/24 and 1 − e ≥ 0.939. So the right side of (1) is at least 2πλ_2(1 − 0.3821φ²) > 1 ≥ q² [V]. ∎

## 5. Case (a): centrally symmetric K

Normalise K = −K to Cov = I and V = |K|, so that L_K³ = 1/V. Suppose L_K³ > 0.8799 f_3.

*Halving.* Let h(θ) = E|⟨θ,X⟩| on the unit sphere, minimised at θ with r = h(θ). Let K_+ = K ∩ {⟨θ,x⟩ ≥ 0} and b its centroid. By symmetry the second-moment matrix of K_+ is I, and b = E[sgn⟨θ,X⟩X] = ∇h(θ). At a minimum on the sphere b is parallel to θ, so |b| = r. Hence det Cov(K_+) = 1 − r² and |K_+| = V/2. Applying (I) to K_+ gives 4(1−r²)/V² ≤ f_3², that is

    L_K³ ≤ f_3 / (2(1−r²)^{1/2}).                                         (2)

*Bound on r.* The minimum is at most the spherical average, and the average of |⟨θ,x⟩| is |x|/2, so r ≤ E|X|/2. As in Lemma 1, |X| is distributed as the norm of a uniform point in a ball of random radius R, where R has the law of ρ_K(u) under the density ρ_K³/∫ρ_K³dσ. So

* E|X| = (3/4)E R, giving r ≤ (3/8)E R;
* 3 = E|X|² = (3/5)E R², giving E R² = 5;
* E R^{−3} = 1/∫ρ_K³ dσ = (4π/3)/V = (4π/3)L_K³ > β := (4π/3)·0.8799 f_3.

Also R ≥ √3. Indeed the marginal of X in any direction is even and, by Brunn's theorem, nonincreasing in |t|, so if it is supported in [−α,α] then its variance 1 is at most α²/3. Hence K contains the ball of radius √3.

For all R ≥ √3 we have R ≤ a_0 + b_0R² − c_0R^{−3} with a_0 = 1.557, b_0 = 0.1689, c_0 = 1.72 [V: the quintic b_0R⁵ − R⁴ + a_0R³ − c_0 is positive at √3 and has no real root beyond]. Therefore E R ≤ a_0 + 5b_0 − c_0β < 2.18887, and (2) gives L_K³ ≤ 0.8754 f_3 [V]. This contradicts L_K³ > 0.8799 f_3. ∎

## 6. Case (c): order 3 and an even area profile

In both variants of (c), with the rotation axis taken as the z-axis and the centroid at 0, |K_z| = |K_{−z}|. By Lemma 2 with λ = 1 (the planar bound L² ≤ f_2) we have L_K³ ≤ L_{K*}³, where K* has sections r(z)Δ_0 with r = |K_z|^{1/2} even and concave, hence nonincreasing on [0,h]. Scale so that r(0) = 1. With integrals over [0,h] put a = ∫r², b = ∫r⁴, c = ∫z²r². Then |K*| = 2a, the variance in z is c/a and the horizontal variances are f_2b/a, so

    L_{K*}³ = (f_2/2) J^{1/2},   J = c b²/a⁵.

For the prism (r constant) J = 1/3 and L³ = f_2f_1.

Let w(ρ) = sup{z ∈ [0,h] : r(z) ≥ ρ} for ρ ∈ [0,1]. It is concave and nonincreasing. Let E denote integration against 2ρdρ on [0,1]. By layer cake a = E w, c = E w³/3 and b = E[2ρ²w]. So 3J = E[w³](E[2ρ²w])²/(E w)⁵, and we may normalise E w = 1.

Every concave nonincreasing w ≥ 0 on [0,1] is a mixture of the functions v_τ(ρ) = min(1, (1−ρ)/(1−τ)), 0 ≤ τ < 1, and v_1 = 1. Write w = ∫ w_τ dμ(τ) with w_τ = v_τ/E v_τ and μ a probability measure. Let α(τ) = (E w_τ³)^{1/3} and κ(τ) = E[2ρ²w_τ]. By Minkowski's inequality in L³ and linearity,

    3J ≤ 𝒜³ℳ²,   𝒜 = ∫α dμ,   ℳ = ∫κ dμ.

Direct integration with L = 1−τ gives

    E v_τ = (1+τ+τ²)/3,
    E v_τ³ = τ² + 2(L/4 − L²/5),
    E[2ρ²v_τ] = τ⁴ + 4(L/2 − L² + 3L³/4 − L⁴/5).

Interval subdivision shows 1.02α(τ) + κ(τ) ≤ 2.024 on [0,1) [V]; at τ = 1 the value is 2.02. So 1.02𝒜 + ℳ ≤ 2.024, and by weighted AM–GM 𝒜³ℳ² ≤ (0.6·2.024/1.02)³(0.4·2.024)² < 1.1062 [V]. Hence L_K³ ≤ f_2f_1·1.1062^{1/2} < 0.8711 f_3 [V] < 0.8799 f_3. ∎

This completes the proof of Theorem 3.

## 7. All dimensions

Put m = d+1. Two facts are used.

*Upper bound.* With T the random simplex in K, E(|T|/|K|)² = ((d+1)/d!) L_K^{2d}. So S(K) ≤ ((d+1)/d!)^{1/2} L_K^d.

**Lemma 3.** S(Δ) ≥ m^{−m} m! (12!/(m+12)!)^{1/2}.

*Proof.* Let Y be an m×m matrix of independent mean-one exponential variables. Its rows are independent Gamma(m) multiples of independent uniform barycentric vectors, so E|det Y| = m^m S(Δ). Expose the rows one at a time. |det Y| is the product of the distances of each row to the span of the previous ones. Conditionally on the previous rows such a distance is Q^{1/2} with Q = |PY|², P a projection of rank k, where k runs over m, m−1, …, 1.

Write Y = 1+ξ, so that ξ_i has third moment 2 and fourth cumulant 6, and let s = |P1|². Then q := E Q = k+s, and

    Var Q = 4s + 2k + 6ΣP_ii² + 8ΣP_ii(P1)_i ≤ 4s + 8k + 8(ks)^{1/2} ≤ 12q.

By Hölder E Q^{1/2} ≥ (E Q)^{3/2}(E Q²)^{−1/2} ≥ q/(q+12)^{1/2} ≥ k/(k+12)^{1/2}. Multiply over k = 1,…,m. ∎

The two moments for K = Δ give ((d+1)/d!)^{1/2} f_d = (E(det Y)²)^{1/2}/(m(m+1))^{m/2} = ((m+1)!)^{1/2}/(m(m+1))^{m/2}. Dividing Lemma 3 by this,

    S(Δ) / [((d+1)/d!)^{1/2} f_d] ≥ (1+1/m)^{m/2} (12! m!/((m+12)!(m+1)))^{1/2} =: κ_m.      (3)

*Proof of Theorem 5.* By the upper bound and (3) it suffices that (L_K/L_Δ)^d < κ_m. We have κ_m > (12!)^{1/2}(m+12)^{−6.5} = (12!)^{1/2}(d+13)^{−6.5}, and the hypothesis gives (L_K/L_Δ)^d ≤ d^{−11}. (The hypothesis is vacuous when 1 − 11 log d/d ≤ 0.) As d+13 ≤ 7.5d for d ≥ 2, 6.5 log(d+13) − ½log 12! ≤ 6.5 log d + 3.11 ≤ 11 log d. ∎

*Proof of Theorem 6.* Let k = d−1, let the axis be the z-axis, and replace each section K_z, a k-dimensional ball, by the homothetic copy of equal volume of a regular k-simplex centred on the axis. As in Lemma 2 this gives a convex body K* with L_K^d = (L_{B_k}^k/f_k) L_{K*}^d ≤ q_k f_d, where q_k = L_{B_k}^k/f_k. The duplication formula and Stirling's lower bound for Γ give

    q_k = π^{1/2}(k+1)^{(k+1)/2} / ((4π)^{k/2} Γ((k+1)/2)) ≤ (e/2)^{1/2}(k+1)^{1/2}(e/2π)^{k/2}.

So it suffices that this bound is less than κ_m with k = m−2. This holds at d = 41 [V]. When m increases by one the left side is multiplied by (e/2π)^{1/2}(m/(m−1))^{1/2}, which decreases in m, and the factor of κ_m other than (1+1/m)^{m/2}, which is increasing, is multiplied by ((m+1)/(m+13))^{1/2}((m+1)/(m+2))^{1/2}, which increases in m. At m = 42 the first is smaller than the second [V], so the inequality persists for all larger d. ∎

## 8. Verification

`python verify.py` (needs python-flint) checks every inequality marked [V] in 200-bit ball arithmetic. Expected last lines:

    E R <= [2.1888690 ...]  L_K^3/f3 <= [0.87538306 ...]
    3 J <= [1.1061799 ...]  ratio <= [0.87103201 ...]
    revolution bodies: d0 = 41
    ALL CHECKS PASSED

`python sanity_mc.py` is a floating-point Monte Carlo check, not part of the proof. It computes S and L³ for ten bodies. All agree with Lemma 1 and with (I), and the ball attains equality in Lemma 1 to within sampling error.

## Remarks added after the review

An independent AI referee rederived every step and rechecked every marked numerical inequality with its own code, and found
no error ([report](../sylvester-review/REPORT.md)). It did not referee the October 2026 preprint. Its remarks:

- Case (c) of Theorem 3 (a rotation of order 3 together with an end swap) does not use the preprint: it is unconditional.
  The text above understates this.
- The planar bound for centrally symmetric bodies used in Section 4 is already in M. Meckes, arXiv:math/0305411, Corollary 2.10.
- Theorem 5 is true but empty for d ≤ 40; balls satisfy its hypothesis only from d = 171.
- Cases (a) and (b) of Theorem 3, Theorem 2 and Theorem 6 remain conditional on the preprint.
