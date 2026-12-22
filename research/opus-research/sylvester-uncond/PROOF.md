# Sylvester–Blaschke in R³ for bodies with a non-tetrahedral symmetry, from classical theorems only

**AI-generated research draft. Not peer reviewed.**

**Source question.** For a convex body K ⊂ R^d let S(K) = E|conv(X_0,…,X_d)| / |K|, X_i independent and uniform in K. Is S(K) ≤ S(Δ) for a simplex Δ? ([Campi–Colesanti–Gronchi 1999](https://rendiconti.dmi.units.it/volumi/31/06.pdf); see also [Ambrus–Böröczky](https://arxiv.org/abs/1005.5024).) Known for d = 2, open for d ≥ 3.

**Verdict: PARTIAL for the conjecture. SOLVED for the task of this note:** Theorem 3 of [../sylvester/PROOF.md](../sylvester/PROOF.md) was conditional on an October 2026 preprint (simplices maximise the isotropic constant). Here it is proved without that preprint. Sections 1, 2, 5 and 7 repeat arguments of that file so that this one is self-contained; Sections 3, 4 and 6 are new.

## 0. Results

L_K = (det Cov(K)/|K|²)^{1/(2d)}, and f_d = L_Δ^d = d!/((d+1)^{(d+1)/2}(d+2)^{d/2}). So f_2 = 1/(6√3), f_3 = 3/(40√5).

**Theorem 1 (main result).** Let K ⊂ R³ be a convex body whose group of affine symmetries is not affinely conjugate to a subgroup of the symmetry group of a regular tetrahedron. Then S(K) < S(Δ) = 13/720 − π²/15015.

The hypothesis holds exactly when K has at least one of

* (a) a centre of symmetry;
* (b) an affine symmetry conjugate to a rotation of finite order n ≥ 4 (this includes all bodies of revolution);
* (c) an affine symmetry conjugate to a rotation of order 3, together with the reflection in the plane orthogonal to its axis or a half-turn about a line orthogonal to its axis.

**Theorem 2 (isotropic constants, d = 3).**

* (i) If K = −K, then L_K³ ≤ 3/104 (< 0.8601 f_3).
* (ii) If K has an affine symmetry conjugate to a rotation of order n ≥ 3, then L_K³ ≤ f_3. If n ≥ 4, then L_K³ ≤ 0.8799 f_3.
* (iii) If all sections of K orthogonal to an axis are translates along the axis of r(z)T, for one planar convex body T with centroid on the axis, then L_K³ ≤ L_T² f_3/f_2 ≤ f_3.

**Corollary.** S(K) < 1.1365 S(Δ) for every convex K ⊂ R³ with an affine symmetry conjugate to a rotation of order 3.

**Theorem 3.** S(K) < S(Δ) for every body of revolution K ⊂ R^d (invariant under O(d−1)) with d ≥ 46.

*External inputs.* S(Δ) = 13/720 − π²/15015 for d = 3 (Buchta–Reitzner); S(ball) = 9/715 for d = 3 (Kingman); L_B² ≤ f_2 for planar convex B (Campi–Colesanti–Gronchi, Saroglou); Ball's theorem on norms defined by even log-concave functions (Studia Math. 88 (1988), 69–84); Brunn–Minkowski, Minkowski's first inequality, affine Blaschke–Petkantschin. Theorem 3 also uses Lemma 3 of ../sylvester/PROOF.md §7, which is proved there without the preprint.

*Not claimed.* The conjecture for all bodies in R³; anything sharp for S; the inequality L_K ≤ L_Δ for all K; the conjecture L_K³ ≤ 12^{−3/2} for symmetric K (3/104 is 20% larger); equality cases in Theorem 2; bodies of revolution for 4 ≤ d ≤ 45. The factor 1.1365 for *all* bodies (Theorem 2 of the earlier file) still depends on the preprint.

[V] marks inequalities checked by `verify.py`, in exact rational or 200-bit ball arithmetic.

## 1. Threshold: L_K³ ≤ 0.8799 f_3 implies S(K) < S(Δ)

**Lemma 1.** For every d and every convex body K ⊂ R^d, S(K)/L_K^d ≤ S(B)/L_B^d, where B is a ball.

*Proof.* Let m = d+1. By affine invariance let K have centroid 0 and covariance I. For a compactly supported law ν on R^d let Z_ν = ∫[0,(1,x)]dν(x) ⊂ R^m, a zonoid. For independent X_i with law ν, E|det((1,X_i))_{0≤i≤d}| = m!|Z_ν|, and the determinant is d! times the volume of the simplex.

Let ν be uniform on K and ν̄ its average over O(d). Then Z_ν̄ is a Minkowski average of the images of Z_ν under diag(1,O), so |Z_ν̄| ≥ |Z_ν| by Brunn–Minkowski. K is star-shaped about 0, so ν̄ is a mixture of uniform laws on balls of random radius R, and E|X|² = d gives E R² = d+2.

Let B have radius R_0 = √(d+2), so Cov(B) = I. Let Y_i be independent uniform in B and

ψ(x) = E|det((1,x),(1,Y_1),…,(1,Y_d))| / E|det((1,Y_0),…,(1,Y_d))|.

Minkowski's first inequality for Z_B and Z_ν̄ gives (|Z_ν̄|/|Z_B|)^{1/m} ≤ ∫ψdν̄ = E Φ(R²), where Φ(s) is the mean of ψ over the ball of radius √s. As Φ(R_0²) = 1 and E R² = R_0², it suffices that Φ is concave.

Rescale to R_0 = 1. By the affine Blaschke–Petkantschin formula, the hyperplane H through Y_1,…,Y_d, weighted by the (d−1)-volume v of their simplex, has uniform normal and signed distance p from 0 with density proportional to w(p) = (1−p²)_+^{(d−1)(d+2)/2}. (One factor v is the Jacobian, the other comes from the determinant, a constant times v·dist(x,H).) A coordinate of a uniform point of the ball of radius R is Rt, where t has density proportional to g(t) = (1−t²)_+^{(d−1)/2}. So for a constant C > 0

Φ(R²) = C∬w(p)g(t)|p−Rt|dp dt,  dΦ/dR = C∫g(t)tW(Rt)dt,  W(y) = ∫_{−y}^{y}w,

and at s = R² we get dΦ/ds = (C/2)∫g(t)t²·W(Rt)/(Rt)dt. Since w is even and nonincreasing in |p|, W(y)/y is even and nonincreasing in |y|. So dΦ/ds is nonincreasing. ∎

For d = 3, L_ball³ = 5^{−3/2}/(4π/3), and c_3 := (S(Δ)/f_3)/(S(B)/L_B³) = 0.879931… > 0.8799 [V]. Hence

**(1)** L_K³ ≤ 0.8799 f_3 ⟹ S(K) ≤ (0.8799/c_3)S(Δ) < S(Δ);  L_K³ ≤ f_3 ⟹ S(K) ≤ S(Δ)/c_3 < 1.1365 S(Δ).

## 2. Reduction to the cases (a), (b), (c)

The affine symmetry group of K is compact and fixes the centroid. Normalise K to centroid 0 and covariance I; the group becomes a closed subgroup G of O(3). Let T_d ⊂ O(3) be the symmetry group of a regular tetrahedron centred at 0; its rotations have order at most 3.

Suppose none of (a), (b), (c) holds. An infinite closed G contains a circle of rotations, hence a rotation of order 5, contrary to (b). So G is finite, and its rotation subgroup H has only elements of order at most 3. Hence H is C1, C2, C3, D2, D3 or T, and D3 is excluded by (c). If G = H, it is conjugate into T_d. Otherwise [G:H] = 2 and −1 ∉ G, so G' = H ∪ (−(G∖H)) is a finite rotation group containing H with index 2:

| H | G' | G |
|---|---|---|
| C1 | C2 | generated by a reflection; in T_d |
| C2 | C4 | generated by a rotoreflection of order 4; in T_d |
| C2 | D2 | C2v; in T_d |
| C3 | C6 | contains the reflection orthogonal to the axis; excluded by (c) |
| C3 | D3 | C3v; in T_d |
| D2 | D4 | D2d; in T_d |
| T | O | T_d |

So G is conjugate into T_d. Conversely, T_d contains neither −1 nor a rotation of order ≥ 4, and the groups in (c) contain D3 or −1 times a rotation of order 6, neither of which embeds in T_d. By (1), Theorem 1 follows if L_K³ ≤ 0.8799 f_3 in each of the three cases.

## 3. Homothetic sections: proof of Theorem 2(iii)

Let 𝒞 be the set of concave functions r ≥ 0, not identically 0, on some compact interval of positive length, continuous there. Extend r by 0. Put

a = ∫r²,  b = ∫r⁴,  v = variance of the probability density r²/a,  **J(r) = b²v/a⁴.**

J is unchanged when r is multiplied by a constant and when z is replaced by an affine function of z.

If K has sections r(z)T with |T| = 1 and centroid of T at 0, then r ∈ 𝒞 (after changing r at the endpoints), |K| = a, the variance in z is v, there is no correlation between z and x, and the horizontal covariance is (b/a)Cov(T). So

**(2)** L_K³ = (det Cov(K))^{1/2}/|K| = L_T² J(r)^{1/2}.

For T a triangle and r = 1−z on [0,1], K is a tetrahedron: a = 1/3, b = 1/5, v = 3/80, J = 243/2000 = (f_3/f_2)².

**Proposition 2.** J(r) ≤ 243/2000 for all r ∈ 𝒞.

With (2) and L_T² ≤ f_2 this is Theorem 2(iii).

**Step 0: a maximiser exists.** Scale to the interval [0,1] and max r = 1, attained at z_0. Then r is at least the tent function with apex (z_0,1), so a ≥ 1/3. A maximising sequence is bounded and concave, hence has a subsequence converging locally uniformly on (0,1) to a concave r. By dominated convergence a, b and the first two moments of r² converge, and a(r) ≥ 1/3. So J(r) = sup J.

**Step 1: there is a maximiser that is nonincreasing on [0,h].** Let r ∈ 𝒞 with maximum M. For 0 < ρ < M let {r ≥ ρ} = [α(ρ),β(ρ)], w = β−α, μ̃ = (α+β)/2. These intervals decrease as ρ grows, α is convex and β concave, so w is concave and nonincreasing. Let r̃ be the function on [0,h], h = w(0+), whose level sets are [0,w(ρ)]. It is concave and nonincreasing. By the layer cake formula a and b are the same for r and r̃. Choose ρ with density 2ρw(ρ)/a on (0,M) and then z uniform in [α(ρ),β(ρ)]; then z has density r²/a, and

v(r) = E[w(ρ)²]/12 + Var μ̃(ρ).

For ρ < ρ' the intervals are nested, so |μ̃(ρ)−μ̃(ρ')| ≤ ½(w(ρ)−w(ρ')). As Var X = ½E(X−X')² with X' an independent copy, Var μ̃(ρ) ≤ Var(w(ρ)/2), and the right side is the value for r̃. So v(r) ≤ v(r̃) and J(r) ≤ J(r̃).

**Step 2: a nonincreasing maximiser r on [0,h] is affine or consists of two affine pieces.** Let μ = −r'', a nonnegative Radon measure on (0,h). Suppose that its support contains two points. Then there are disjoint intervals S_1, S_2, relatively compact in (0,h), with μ(S_1), μ(S_2) > 0. Let φ_i(z) = ∫_{S_i}(z−y)_+dμ(y), a Lipschitz function with φ_i'' = μ|_{S_i}, and let

E = span{1, z, φ_1, φ_2},  𝓛: E → R³, 𝓛κ = ∫_0^h rκ·(1,z,z²)dz.

E has dimension 4: a vanishing combination has second derivative c_1μ|_{S_1}+c_2μ|_{S_2} = 0, so c_1 = c_2 = 0. All elements of E are Lipschitz on [0,h]. Also r(0) > 0, r(z) ≥ r(0)(1−z/h), so r > 0 on [0,h).

*Claim.* There is H ∈ L²(0,h), H ≠ 0, with ∫H(1,z,z²)dz = 0, such that r²+H and r²−H are squares of elements of 𝒞.

The claim contradicts maximality: a and v are the same for (r²±H)^{1/2} and r, while ∫(r²+H)²+∫(r²−H)² = 2b+2∫H² > 2b, so one of the two has larger b and larger J.

*Proof of the claim.* *Case A: there is κ ≠ 0 in ker 𝓛 with r(h) > 0 or κ(h) = 0.* Take H = 2trκ with t > 0 small. Then r²±H = r(r±2tκ). Here r±2tκ ≥ 0: if r(h) > 0 because r ≥ r(h), and if κ(h) = 0 because |κ| ≤ C(h−z) and r ≥ r(0)(h−z)/h. For small t the function r±2tκ is concave, since its second derivative is −μ ± 2t(c_1μ|_{S_1}+c_2μ|_{S_2}) ≤ 0. The geometric mean of two nonnegative concave functions is concave, so (r²±H)^{1/2} ∈ 𝒞. The moments of H vanish because κ ∈ ker 𝓛.

*Case B: r(h) = 0 and no such κ exists.* Then {κ(h) = 0} ∩ ker 𝓛 = 0, so dim ker 𝓛 = 1, 𝓛 is onto, and ker 𝓛 is spanned by some κ* with κ*(h) < 0. The map

Ψ: E → R³, Ψ(κ) = ∫_0^h[(r+κ)_+² − r²](1,z,z²)dz

is C¹ (as s ↦ s_+² is C¹ with Lipschitz derivative), Ψ(0) = 0 and DΨ(0) = 2𝓛 is onto. By the implicit function theorem there is a curve κ_t = tκ*+o(t) in E, t > 0 small, with Ψ(κ_t) = 0. Fix such a small t, write κ = κ_t and H = (r+κ)_+²−r². We have κ(h) < 0, so H ≠ 0.

* r²+H = (r+κ)_+². For small t, r+κ is concave, positive at 0, and negative at h. So it is positive exactly on some [0,h_1) with 0 < h_1 < h, and r+κ restricted to [0,h_1] is in 𝒞.
* r²−H = 2r²−(r+κ)_+². On [0,h_1] this is the product
  ((√2−1)r−κ)·((√2+1)r+κ).
  Both factors are concave for small t. The second is √2r+(r+κ) ≥ 0. The first is ≥ 0: there is δ > 0 with κ* ≤ κ*(h)/2 on [h−δ,h], hence κ < 0 there for small t; and on [0,h−δ] r is bounded below by a positive constant while κ → 0 uniformly. So F := (r²−H)^{1/2} is concave on [0,h_1]. On [h_1,h] F = √2r is concave. At h_1, r > 0 and F = √2r(1−O((h_1−z)²)) as z ↑ h_1, so the left derivative of F there is √2r'(h_1−) ≥ √2r'(h_1+), the right derivative. So F is concave on [0,h] and F ∈ 𝒞. ∎ (Claim)

**Step 3: the remaining polynomial inequality.** By Step 2 the support of −r'' has at most one point. So r is given by lengths p, q ≥ 0 (p+q = h > 0), a terminal value V ≥ 0, and slopes −m on [0,p] and −(m+g) on [p,p+q], with m, g ≥ 0:

r(z) = V+(m+g)q+m(p−z) on [0,p],  r(z) = V+(m+g)(p+q−z) on [p,p+q].

With M_1 = ∫zr², M_2 = ∫z²r² we have a²v = M_2a−M_1², so J ≤ 243/2000 is equivalent to Q ≥ 0, where

Q = (243/2000)a⁶ − b²(M_2a−M_1²),

a polynomial in V, m, g, p, q. Exact expansion gives 877 monomials, **all with positive coefficients** (the smallest is 1/600) [V]. So Q ≥ 0 for nonnegative arguments. ∎

(As a check, Q vanishes identically for V = g = 0 and for V = p = 0, the two ways of writing the tetrahedron [V].)

## 4. Order n ≥ 3: section replacement, proof of Theorem 2(ii) and of case (b)

**Lemma 3.** Let K ⊂ R³ have centroid 0 and be invariant under the rotation of order n ≥ 3 about the z-axis. Let A(z) = |K_z|, r = A^{1/2}, Δ_0 a regular triangle of area 1 centred at 0, K* = {(r(z)x,z): x ∈ Δ_0}. If L²(K_z) ≤ λf_2 for almost every z with A(z) > 0, then L_K³ ≤ λL_{K*}³ ≤ λf_3.

*Proof.* r is concave by Brunn–Minkowski, so K* is a convex body. K and K* have the same A, hence the same volume and variance in z. Each horizontal section of either body is invariant under a rotation of order ≥ 3, so its centroid is on the axis and its covariance is L²(section)A(z)I_2. So both covariance matrices are diagonal, with horizontal entries the A-weighted averages of L²(section)A(z). For K this is at most λ times the value for K*. So det Cov(K) ≤ λ² det Cov(K*). The last inequality is Proposition 2 with (2) for T = Δ_0. ∎

With λ = 1 (planar theorem) this is the first part of Theorem 2(ii), and with (1) the Corollary. For the second part, and for case (b), it suffices that **every planar convex body B invariant under the rotation by 2π/n about 0, n ≥ 4, has L_B² ≤ 0.8799 f_2.**

**Lemma 4 (n even; [Meckes, Cor. 2.10](https://arxiv.org/abs/math/0305411)).** If B = −B ⊂ R² then L_B² ≤ 1/12, and 1/12 < 0.8799 f_2 [V].

*Proof.* By approximation let B be a centrally symmetric polygon with at least 6 vertices. Let v be a vertex with neighbours u, w, and choose coordinates with uw horizontal at height y_0 and v above it. The vertices −u, −w are different from u, w and lie below the line uw at height −y_0, so y_0 > 0. Move v horizontally and −v oppositely. This shifts the horizontal chord at height y by sβ(y), with β odd, continuous and supported in the two disjoint ears. Area is preserved, and

det Cov(s) = E(x+sβ)²·E y² − (E(x+sβ)y)²

is quadratic in s with leading coefficient Eβ²·E y²−(Eβy)² ≥ 0. So its value at s = 0 is at most the larger of the values at the ends of the interval on which the vertices stay in convex position. These ends are finite, and there at least two vertices have disappeared. Repeating, we reach a parallelogram, where L² = 1/12. ∎

**n odd, n ≥ 5.** Scale so that max{|x|: x ∈ B} = 1, attained at x_1, and let x_2 be its rotation by 2π/n. Put p = cos(π/n), ℓ = sin(π/n). In the sector between the rays through x_1 and x_2 let a be the area of B and i the integral of |x|² over B. As Cov(B) is a multiple of I, L_B² = i/(2na²).

The sector contains the triangle 0x_1x_2, of area ℓp, on which |x|² has integral ℓp(1+2p²)/6. The rest of B in the sector lies beyond the chord x_1x_2 and in the unit disc. In coordinates along and orthogonal to the chord it is {|t| ≤ ℓ, p ≤ y ≤ p+h(t)}, with h ≥ 0 concave and p+h ≤ 1. Let c be its area. The mean of t² over it is at most ℓ²/3 (replace h by its even part, which is nonincreasing in |t|). The mean of y² is at most that over [p,1], (1+p+p²)/3. So the mean of |x|² there is at most q = (2+p)/3, and i ≤ ℓp(1+2p²)/6+qc, a = ℓp+c. With λ_2 = 2·0.8799 f_2 the wanted i ≤ λ_2na² follows if λ_2na²−qa+ℓp(3+2p−2p²)/6 ≥ 0 for all a, that is, if

**(3)** q² ≤ 4λ_2nℓp(3+2p−2p²)/6.

For n = 5, 7 this holds: 0.87674 < 0.88818 and 0.93507 < 0.98187 [V]. For n ≥ 9 let φ = π/n, so φ² ≤ 0.1219, and e = 1−p. Then nℓp = (n/2)sin 2φ ≥ π(1−2φ²/3), and (3+2p−2p²)/6 = 1/2+e(1−e)/3 ≥ ½(1+0.3098φ²), by e ≥ φ²/2−φ⁴/24 and 1−e ≥ 0.939. So the right side of (3) is at least 2πλ_2(1−0.3821φ²) > 1 ≥ q² [V]. ∎

This proves Theorem 2(ii) and case (b) of Theorem 1.

## 5. Case (c): order 3 and an even area profile

In (c), with the rotation axis as z-axis and centroid 0, |K_z| = |K_{−z}|. By Lemma 3 with λ = 1, L_K³ ≤ L_{K*}³ with r = |K_z|^{1/2} even and concave, hence nonincreasing on [0,h]. Scale to r(0) = 1. With integrals over [0,h] put a = ∫r², b = ∫r⁴, c = ∫z²r². Then

L_{K*}³ = (f_2/2)J_1^{1/2}, J_1 = cb²/a⁵.

Let w(ρ) = sup{z: r(z) ≥ ρ}, concave and nonincreasing on [0,1], and let E denote integration against 2ρdρ on [0,1]. Then a = E w, c = E w³/3, b = E[2ρ²w]. Normalise E w = 1; so 3J_1 = E[w³](E[2ρ²w])².

Every concave nonincreasing w ≥ 0 on [0,1] is a mixture of v_τ(ρ) = min(1,(1−ρ)/(1−τ)), 0 ≤ τ < 1, and v_1 = 1. Write w = ∫w_τdμ(τ) with w_τ = v_τ/E v_τ and μ a probability measure. Let α(τ) = (E w_τ³)^{1/3}, κ(τ) = E[2ρ²w_τ]. By Minkowski's inequality in L³ and linearity 3J_1 ≤ 𝒜³ℳ², 𝒜 = ∫αdμ, ℳ = ∫κdμ. With L = 1−τ,

E v_τ = (1+τ+τ²)/3, E v_τ³ = τ²+2(L/4−L²/5), E[2ρ²v_τ] = τ⁴+4(L/2−L²+3L³/4−L⁴/5).

Interval subdivision gives 1.02α+κ ≤ 2.024 on [0,1) [V]; at τ = 1 the value is 2.02. So 1.02𝒜+ℳ ≤ 2.024, and by weighted AM–GM 𝒜³ℳ² ≤ (0.6·2.024/1.02)³(0.4·2.024)² < 1.1062. For r constant 3J_1 = 1 and L³ = f_1f_2, so L_K³ ≤ f_1f_2·1.1062^{1/2} < 0.8711 f_3 [V]. ∎

## 6. Case (a): L_K³ ≤ 3/104 for K = −K

Normalise K = −K to Cov(K) = I and put 𝒱 = |K|, so L_K³ = 1/𝒱. We show **𝒱 ≥ 104/3**. Let M = max{|x|: x ∈ K}, attained at Mu, |u| = 1.

**Lemma 5.** 𝒱 ≥ (40/3)M. (Equality holds for the octahedron.)

*Proof.* For y ∈ u^⊥ let G(y) be the length of K∩(y+Ru). G is even, and concave on its support, the projection of K. Also ∫G = 𝒱, ∫G(y)yyᵀdy = 𝒱I_2, and G(0) = 2M. For a unit vector φ in the plane u^⊥ put

n(φ)² = (2/G(0))∫_0^∞G(sφ)s ds,  N = {sφ: 0 ≤ s ≤ n(φ)}.

A function that is concave on its convex support is log-concave, so by Ball's theorem (exponent 2) x ↦ (∫_0^∞G(sx)s ds)^{−1/2} is a norm. So N = −N is a planar convex body. In polar coordinates |N| = ½∫n²dφ = 𝒱/G(0).

For fixed φ let q(s) = G(sφ)/G(0). It is concave on its support [0,τ], q(0) = 1, and nonincreasing as G is even. Let ℓ(s) = (1−s/T)_+ with T²/6 = ∫ℓs ds = ∫qs ds. Then T ≥ τ, since q ≥ 1−s/τ. On [0,τ], q−ℓ is concave and vanishes at 0; beyond τ it is ≤ 0. So for some s_0 it is ≥ 0 on [0,s_0] and ≤ 0 after s_0, and ∫(q−ℓ)s(s²−s_0²)ds ≤ 0. Hence

∫qs³ds ≤ ∫ℓs³ds = T⁴/20 = (9/5)(∫qs ds)² = (9/5)n(φ)⁴/4.

Multiply by G(0)φφᵀ and integrate over φ:

𝒱I_2 = ∫Gyyᵀ ≤ (9/5)G(0)∫φφᵀ(n⁴/4)dφ = (9/5)G(0)∫_N yyᵀdy = (9/5)𝒱 Cov(N)

as quadratic forms. So (det Cov N)^{1/2} ≥ 5/9. By Lemma 4, (det Cov N)^{1/2} ≤ |N|/12 = 𝒱/(12G(0)). Therefore 𝒱 ≥ (20/3)G(0) = (40/3)M. ∎

If M ≥ 13/5, Lemma 5 gives 𝒱 ≥ 104/3. Now let **M ≤ 13/5**.

*K contains the ball of radius √3.* The marginal of K in any direction is even and, by Brunn's theorem, nonincreasing in |t|. If its support is [−α,α], then its variance 1 is at most α²/3. So the support function of K is at least √3 everywhere.

Let ρ(θ) be the radial function of K and E the mean over the uniform law on the sphere. Then √3 ≤ ρ ≤ 13/5, 𝒱 = (4π/3)Eρ³, and trace Cov(K) = 3 gives (4π/5)Eρ⁵ = 3𝒱, that is Eρ⁵ = 5Eρ³. The function ρ⁵ is a convex function of ρ³, and

ρ⁵ ≤ 8.35ρ³ − 27.79 at ρ = √3 and at ρ = 13/5 [V],

so this holds on [√3,13/5]. Taking means, 5Eρ³ ≤ 8.35Eρ³−27.79, so Eρ³ ≥ 27.79/3.35 and 𝒱 ≥ (4π/3)·27.79/3.35 > 34.74 > 104/3 [V]. ∎

So L_K³ ≤ 3/104 < 0.8601 f_3 < 0.8799 f_3 [V]. This is Theorem 2(i) and case (a). With Sections 4 and 5, **Theorem 1 is proved.** ∎

## 7. Bodies of revolution in high dimension: proof of Theorem 3

Let k = d−1, m = d+1, and let K have sections r(z)B, where B is the k-dimensional ball of volume 1 and r is concave. With a = ∫r^k, b = ∫r^{k+2}, v the variance of the density r^k/a, as in (2)

L_K^{2d} = L_{B}^{2k}·v b^k/a^{k+2}.

Let R = max r. Then b ≤ R²a. Moreover v ≤ (7/4)a²/R^{2k}. To see this, make r nonincreasing on [0,h] as in Section 3, Step 1 (weight kρ^{k−1} instead of 2ρ), which does not decrease v, and scale to R = a = 1. The density ϕ = r^k satisfies ϕ(0) = 1, ϕ ≤ 1 and is log-concave. log ϕ+z is concave on [0,h] and 0 at 0, so ϕ−e^{−z} changes sign at most once, from + to −; both functions have integral 1, so ∫z²ϕ ≤ ∫z²e^{−z} = 2. And ∫zϕ ≥ 1/2 because ϕ ≤ 1. So v ≤ 2−1/4.

Hence L_K^d ≤ (7/4)^{1/2}L_B^k = (7/4)^{1/2}(L_B^k/f_k)(f_k/f_d)f_d. By ../sylvester/PROOF.md §7 (duplication formula and Stirling), L_B^k/f_k ≤ (e/2)^{1/2}(k+1)^{1/2}(e/2π)^{k/2}. Also f_k/f_{k+1} = ((k+2)/(k+1))·(1+2/(k+1))^{(k+1)/2} < e(k+2)/(k+1).

By the same section (second moments and Lemma 3 there), L_K^d < κ_mf_d implies S(K) < S(Δ), where κ_m = (1+1/m)^{m/2}(12! m!/((m+12)!(m+1)))^{1/2}. So it suffices that

(7/4)^{1/2}·e·(m/(m−1))·(e/2)^{1/2}(m−1)^{1/2}(e/2π)^{(m−2)/2} < κ_m.

This holds for d = 46 [V]. When m grows by one, the left side is multiplied by less than (e/2π)^{1/2}(m/(m−1))^{1/2}, which decreases in m, and κ_m by at least ((m+1)/(m+13))^{1/2}((m+1)/(m+2))^{1/2}, which increases in m. At m = 47 the first is smaller than the second [V]. So the inequality holds for all d ≥ 46. ∎

## 8. Verification

    python verify.py     # needs python-flint; a few seconds; do not use -O

Expected output:

    c3 = [0.879931680233 +/- 1.04e-13]
    Q: 877 monomials, smallest coefficient 1/600
    n = 5 [0.876731 +/- 2.81e-7] < [0.888189 +/- 2.42e-7]
    n = 7 [0.935069 +/- 6.98e-8] < [0.981876 +/- 3.80e-7]
    |K| >= [34.748203 +/- 7.74e-8] if M <= 13/5; needed [34.666667 +/- 3.34e-7]
    (3/104)/f3 = [0.86002615 +/- 4.81e-9]
    (c) ratio <= [0.87103201 +/- 4.57e-9]
    revolution bodies: d0 = 46
    ALL CHECKS PASSED

`python sanity.py` (floating point, numpy and scipy, not part of the proof) evaluates J on 40,000 random concave profiles (maximum 0.121500, the bound) and tests Lemma 5 and Theorem 2(i) on 3,000 random symmetric polytopes (smallest |K|/(40M/3) = 1.00000, at the octahedron; largest L_K³ = 0.02406, the cube).

## 9. Notes for a referee

* The step to read most carefully is Section 3, Step 2, Case B: the perturbation there moves the end point of the support. Without it (Case A only, κ(h) = 0) one would be left with profiles with two kinks.
* Lemma 5 uses Ball's theorem only for the exponent 2 in the plane.
* The margin in case (a) is 0.8601 against 0.8799. In case (b) the margin is in (3) for n = 5 (0.8767 against 0.8882).
* Lemma 4 is known (Meckes). I found no earlier source for Proposition 2 or Lemma 5 in a short search in December 2026. This does not establish novelty. Proposition 2 is contained in the October 2026 preprint's theorem if that is correct.

## Remarks added after the review

An independent AI referee rederived Sections 3, 4, 6 and 7, recomputed the 877-monomial polynomial with a different
parametrisation, carried out Case B numerically, and found no error and no gap; no step uses a 2026 preprint
([report](../sylvester-uncond-review/REPORT.md)). Its remarks, which are part of this document:

- **Priority for the symmetric bound.** Kipp and Milman (arXiv:2611.41211, 30 November 2026) prove L_K ≤ e^{−1.07044} for
  symmetric K in every dimension, which in R³ is weaker than 3/104 and too weak for case (a). Their Section 5 announces,
  without details, numerically optimised exponents 1.22251 and 1.22825, which would give L_K³ ≤ 0.0255 and 0.0251, better
  than 3/104 = 0.02885, and would imply case (a). So 3/104 is a self-contained explicit bound, not the best announced one.
- No earlier source was found for the homothetic-section bound or Lemma 5; the full texts of Campi–Colesanti–Gronchi,
  Saroglou, Rademacher and Ball were not searched.
- The maximiser in Section 3 need not have finitely many kinks: the argument uses the measure −r″ and two disjoint sets
  of positive mass.
- Equality in L_K³ ≤ L_T² f₃/f₂ holds exactly for cones over T (short proof in the report).
- The bound for bodies of revolution works from d = 46 and fails at d = 45.
- The conjecture for general bodies in R³ remains open.
