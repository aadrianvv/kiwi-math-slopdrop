# Dwyer's conjecture: the mean size of the Delaunay triangulation of uniform points in a convex body

*AI-generated research draft. It has not been peer reviewed. 22 December 2026.*

**Verdict: SOLVED (subject to refereeing), for every convex body in every dimension d ≥ 2.**

## 0. Source, statement, and what is not claimed

**Source.** R. A. Dwyer, *Higher-dimensional Voronoi diagrams in linear expected time*, Discrete Comput. Geom. 6 (1991), 343–367 ([PDF](https://link.springer.com/content/pdf/10.1007/BF02574694.pdf)).

- The setting is n independent uniform points, n fixed. S_n is the number of d-simplices of the Voronoi dual (p. 344: "(d + 1) sites are vertices of a d-simplex in the Voronoi dual if and only if the inside of the hypersphere passing through these sites contains no other sites").
- For the unit ball, p. 350 says: "We actually show that ES_n ~ C_d n. and give C_d exactly in (2.3)." Formula (2.3), p. 355, is

  ES_n ~ d! d^{d−1} μ_d v_d n/(d+1), with v_d = Γ((d²+1)/2) Γ(d/2)^{d+1} / (√π d! Γ(d²/2) Γ((d+1)/2)^d).

  Here μ_d is the volume of the unit d-ball (defined on p. 350; the expression printed for μ_d on p. 355 is a misprint) and v_d is the mean volume of a simplex with d+1 random vertices on the unit sphere. So (2.3) covers only the d-simplices. The values are C_2 = 2, C_3 = 24π²/35 ≈ 6.77, C_4 = 286/9 ≈ 31.78.
- The conjecture, p. 365: "it is reasonable to conjecture that (2.3) in fact holds for point set chosen from a uniform distribution on any convex body."

**Notation.** K ⊂ R^d is a convex body (compact, convex, nonempty interior). X_n is a set of n independent uniform points in K. X'_n is a Poisson process on K with intensity n/|K|. For a finite set X in general position with at least d+1 points, Del(X) is its Delaunay triangulation, and f_k(X) is its number of k-faces. If X has at most d points, f_k(X) counts the (k+1)-subsets lying on the boundary of a ball with no point of X in its interior. c_{d,k} is the mean number of k-faces per point in the Delaunay mosaic of a stationary Poisson process in R^d (precisely: the mean number of k-faces whose lexicographically smallest vertex lies in a given set of volume one, at intensity one).

> **Theorem.** Let d ≥ 2, let K ⊂ R^d be any convex body and 0 ≤ k ≤ d. Then, as n → ∞,
>
> E f_k(X_n) = c_{d,k} n + O(n^{1−1/d} log n), and E f_k(X'_n) = c_{d,k} n + O(n^{1−1/d} log n),
>
> where the implied constants depend only on K and d. Moreover c_{d,d} = C_d, Dwyer's constant in (2.3).

The case k = d for X_n is Dwyer's conjecture, with a rate. The other k are a bonus.

**Not claimed.**

- No surface term: the order n^{1−1/d} is not identified, and the factor log n is not claimed to be sharp. In the simulations below it looks like an artefact.
- No statement on variances, on almost sure convergence, or on running times of algorithms.
- For d = 2 the statement k = 2 is classical and easy: f_2 = 2n − 2 − h, where h is the number of hull vertices, and E h = o(n). The content is d ≥ 3.

**Idea.** Only simplices whose circumball sticks out of K can spoil the constant. If the centre z of the ball B lies in K, then |K∩B| ≥ c r^d, and such balls are easy. If z is outside K, the paraboloid lifting turns K∩B into the shadow of a cap (a halfspace section) of a convex set in R^{d+1}. A covering argument in the style of Macbeath regions and economic cap coverings then covers all the sets K∩B of volume about s by few sets of volume O(s). This works for all convex bodies at once. No smoothness is needed.

## 1. Conventions

E f_k is unchanged under similarities, so **we assume |K| = 1**. Then the Poisson intensity is n. C and c denote positive constants, possibly different at each occurrence, that depend only on K and d, and on a parameter a where one is named. B(z,r) is a closed ball, ω the volume of the unit ball, D the diameter of K, and B(o,ρ) a fixed ball contained in K.

Almost surely no d+2 points of the samples lie on a sphere and no d+1 lie on a hyperplane. In this situation Del(X) (|X| ≥ d+1) is a triangulation of conv X. A (k+1)-subset F of X is a k-face of Del(X) if and only if some ball has F on its boundary and no point of X in its interior, and every k-face lies in a d-simplex (Dwyer's Facts 1, 2, 4). The same facts hold for the stationary Poisson process η on R^d, whose Voronoi cells are almost surely bounded.

For affinely independent x = (x_0,…,x_d) ∈ (R^d)^{d+1} let z(x), r(x) be the centre and radius of its circumsphere, B(x) = B(z(x), r(x)), and V(x) = |K ∩ B(x)|.

**Two inner volume bounds.**

(1.1) If z ∈ K and 0 < r ≤ D, then |K ∩ B(z,r)| ≥ c r^d.
(1.2) If p ∈ K and h > 0, then |K ∩ B(p,h)| ≥ c min(h,D)^d.

*Proof.* Put θ = min(h,D)/D ≤ 1. The set p + θ(B(o,ρ) − p) lies in K by convexity, within distance θD ≤ h of p, and has volume ω(ρ/D)^d min(h,D)^d. (1.1) is the special case p = z. ∎

**Boundary layer.** With Δ(z) = dist(z, ∂K), for all ε > 0:

(1.3) |{z ∈ R^d : Δ(z) ≤ ε}| ≤ C(ε + ε^d), and |{z ∈ K : Δ(z) ≤ ε}| ≤ Cε.

The outer part is the Steiner formula. The inner part is at most ε times the surface area of K, by the coarea formula, because inner parallel bodies are convex subsets of K and so have surface area at most that of K.

**Spherical change of variables** (Miles; Dwyer's (1.1)). With x_i = z + r u_i, u_i ∈ S^{d−1},

(1.4) dx_0⋯dx_d = d! |conv(u_0,…,u_d)| r^{d²−1} dz dr dσ(u_0)⋯dσ(u_d).

The factor d! |conv(u_i)| is bounded.

## 2. The covering lemma

> **Lemma 1.** Let N ≥ 1, let Q ⊂ R^N be convex, let α ≥ 1, β > 0, and let W ⊂ R^N be measurable with |W| < ∞. Let 𝒞 be a nonempty family of compact sets with nonempty interior, each of the form C = Q ∩ G with a closed halfspace G, such that β ≤ |C| ≤ αβ and C ⊂ W. Then there are C_1,…,C_m ∈ 𝒞 and points a_i ∈ C_i, with m ≤ 4^N |W|/β, such that every C ∈ 𝒞 satisfies C ⊂ a_i + Λ(C_i − a_i) for some i, where Λ = 16^N α + 1.

*Proof.*

*Step 1 (centres).* For C ∈ 𝒞 the substitution u = a+y, v = a−y gives ∫∫ 1[a+y ∈ C] 1[a−y ∈ C] dy da = 2^{−N}|C|². So ∫ |(C−a) ∩ (a−C)| da = 2^{−N}|C|². The integrand vanishes unless a ∈ C, since a is the midpoint of a+y and a−y. Hence there is a = a_C ∈ C such that the compact, convex, centrally symmetric set M_C = (C−a) ∩ (a−C) has |M_C| ≥ 2^{−N}|C| ≥ 2^{−N}β. In particular M_C has nonempty interior. Put S_C = a_C + ½M_C ⊂ C, so that |S_C| ≥ 4^{−N}β.

*Step 2 (packing).* If C_1,…,C_m ∈ 𝒞 have pairwise disjoint S_{C_i}, then m·4^{−N}β ≤ |W|. So we can choose such a family with m maximal. Write a_i, M_i, S_i. For every C ∈ 𝒞 there is then an i with S_C ∩ S_i ≠ ∅.

*Step 3 (C contains a translate of ¼M_i).* Let y ∈ S_C ∩ S_i, C = Q ∩ G, G = {g ≥ 0}, g affine with linear part g_0. Then g(y) ≥ 0 because y ∈ C. Since y ∈ a_i + ½M_i, we have y + ½M_i ⊂ a_i + M_i ⊂ C_i ⊂ Q. Let w ∈ M_i maximise g_0 on M_i, and put b = y + ¼w, E = b + ¼M_i. Then E ⊂ y + ½M_i ⊂ Q. On E we have g ≥ g(y) + ¼g_0(w) − ¼g_0(w) ≥ 0, because M_i is symmetric. So E ⊂ C.

*Step 4 (no point of C is far away).* Let x ∈ C and let γ be the norm of x − b in the norm with unit ball M_i. If γ > ½, consider the points b_j = b + τ_j(x−b), τ_j = j/(4γ), for the integers 0 ≤ j ≤ 2γ, so that τ_j ≤ ½. By convexity of C, C ⊃ τ_j x + (1−τ_j)E ⊃ b_j + ⅛M_i. The b_j have mutual distances at least ¼ in this norm, so the sets b_j + ⅛M_i have disjoint interiors. There are at least 2γ of them. Hence αβ ≥ |C| ≥ 2γ·8^{−N}|M_i| ≥ 2γ·16^{−N}β, that is, γ ≤ 16^N α/2. This bound also holds trivially if γ ≤ ½.

*Step 5.* x − a_i = (x−b) + (b−y) + (y−a_i) ∈ (γ + ¼ + ½)M_i ⊂ ΛM_i ⊂ Λ(C_i − a_i). ∎

## 3. Balls with centre outside K

Let z ∉ K, let p be the point of K nearest to z, t = |z−p| > 0 and u = (z−p)/t. Put δ(x) = u·(p−x). Then δ ≥ 0 on K. Let r > t, H = r² − t² > 0, A = K ∩ B(z,r), V = |A|. (If r ≤ t, then A ⊂ {p}, so such balls carry no circumsphere of d+1 points of K.) From |x−z|² = |x−p|² + 2tδ(x) + t²,

(3.1) A = {x ∈ K : |x−p|² + 2tδ(x) ≤ H}.

Let φ(x) = r² − |x−z|² = H − |x−p|² − 2tδ(x). It is concave, A = {x ∈ K : φ ≥ 0}, and max_K φ = φ(p) = H.

**Lemma 2.** Assume V > 0.

- (a) V ≤ ωH^{d/2}.
- (b) Every x ∈ A satisfies dist(x,∂K) ≤ δ(x) ≤ C V^{1/d}.
- (c) If H > 2D², let κ = H/(4t) and A' = {x ∈ K : δ(x) ≤ 2κ}. Then A ⊂ A', |A'| ≤ 2^d V, and every x ∈ A' satisfies dist(x,∂K) ≤ C V^{1/d}.

*Proof.* (a) A ⊂ B(p, √H) by (3.1).

(b) Let h = r − t. For x ∈ A we have t + δ(x) = u·(z−x) ≤ |z−x| ≤ r, so δ(x) ≤ h. Trivially δ(x) ≤ D. The point x + δ(x)u lies on the supporting hyperplane {y : u·(y−p) = 0}, hence not in the interior of K, so dist(x,∂K) ≤ δ(x). Finally B(p,h) ⊂ B(z,r), so V ≥ c min(h,D)^d by (1.2). Thus δ(x) ≤ min(h,D) ≤ C V^{1/d}.

(c) Let A'' = {x ∈ K : δ(x) ≤ κ}. On K we have |x−p|² ≤ D² < H/2, so x ∈ A'' gives |x−p|² + 2tδ(x) ≤ H/2 + H/2, that is, A'' ⊂ A. Also x ∈ A gives 2tδ(x) ≤ H, that is, A ⊂ A'. If x ∈ A', then the midpoint of p and x lies in A''. So A' ⊂ p + 2(A''−p) and |A'| ≤ 2^d|A''| ≤ 2^d V. By (b) that midpoint x̄ ∈ A satisfies δ(x̄) ≤ C V^{1/d}, and dist(x,∂K) ≤ δ(x) = 2δ(x̄). ∎

> **Proposition 3.** For s = 2^{−i}, i = 0, 1, 2, …, let 𝓜(s) be the (d²+d)-dimensional measure of the set of x ∈ K^{d+1} with z(x) ∉ K and s/2 < V(x) ≤ s. Then 𝓜(s) ≤ C(1 + log(1/s)) s^{d+1/d}.

*Proof.* Let L_s = {x ∈ K : dist(x,∂K) ≤ C_1 s^{1/d}}, with C_1 the larger of the constants in Lemma 2(b), (c). By (1.3), |L_s| ≤ C s^{1/d}. For x as in the proposition, B(x) = B(z,r) has r > t and V > 0, and all x_i lie in A = K ∩ B(x).

*Case 1: H > 2D².* Apply Lemma 1 with N = d, Q = K, and 𝒞 the family of all sets A' arising from balls with z ∉ K, H > 2D², s/2 < V ≤ s. These are sections of K by closed halfspaces, with volumes in (s/2, 2^d s], and they are contained in L_s. So α = 2^{d+1}, β = s/2, W = L_s. Lemma 1 gives m ≤ C|L_s|/s ≤ C s^{1/d−1} sets a_i + Λ(A'_i − a_i), each of volume at most Λ^d 2^d s, such that all d+1 points x_0,…,x_d lie together in one of them. The measure of these x is at most m(Cs)^{d+1} ≤ C s^{d+1/d}.

*Case 2: H ≤ 2D².* Split into the classes H_0/2 < H ≤ H_0, where H_0 = 2D²·2^{−j}, j = 0, 1, …. By Lemma 2(a), s/2 < V ≤ ωH_0^{d/2} in a nonempty class, so H_0 ≥ c s^{2/d}. Hence at most C(1 + log(1/s)) classes are nonempty. Fix one of them. In R^{d+1} = R^d × R let

Q = {(x,y) : x ∈ K, y ≥ |x|²},

which is convex. For a ball B(z,r) of the class, ℓ(x) = |x|² + φ(x) = 2z·x − |z|² + r² is affine, and

C_B = Q ∩ {y ≤ ℓ(x)} = {(x,y) : x ∈ A, |x|² ≤ y ≤ |x|² + φ(x)}

is a section of Q by a closed halfspace. It is compact, and it has nonempty interior because V > 0 and φ is concave, continuous and positive at p. Its image under the projection π(x,y) = x is exactly A. Its volume is ∫_A φ ≤ HV. Also, for 0 ≤ θ ≤ 1, concavity gives p + θ(A−p) ⊂ {x ∈ A : φ(x) ≥ (1−θ)H}, so |{x ∈ A : φ ≥ λH}| ≥ (1−λ)^d V and ∫_A φ ≥ HV ∫_0^1 (1−λ)^d dλ = HV/(d+1). So for the balls of the class

β := sH_0/(4(d+1)) ≤ |C_B| ≤ sH_0 = αβ, with α = 4(d+1).

By Lemma 2(b), C_B ⊂ W := {(x,y) : x ∈ L_s, |x|² ≤ y ≤ |x|² + H_0}, and |W| = H_0|L_s| ≤ C H_0 s^{1/d}. Lemma 1 with N = d+1 gives m ≤ 4^{d+1}|W|/β ≤ C s^{1/d−1} balls B_i with the following property. For each ball B of the class there is an i with C_B ⊂ a_i + Λ(C_{B_i} − a_i). Applying π gives A ⊂ π(a_i) + Λ(A_i − π(a_i)), a set of volume at most Λ^d s. As in Case 1, the measure of the x of this class is at most m(Λ^d s)^{d+1} ≤ C s^{d+1/d}. Multiply by the number of classes. ∎

**Remark (why H_0 cancels).** The factor H_0 occurs in |W| and in β, and only |W|/β enters. This is what makes the lifting work at every scale of H.

> **Corollary 4.** For every a > 0 and all ν ≥ 2, ν^{d+1} ∫_{K^{d+1}} 1[z(x) ∉ K] e^{−aνV(x)} dx ≤ C_a ν^{1−1/d} log ν.

*Proof.* V(x) > 0 for almost every x ∈ K^{d+1}, because K ∩ B(x) contains the simplex with vertices x_i. And V ≤ |K| = 1. So the left side is at most ν^{d+1} Σ_{i≥0} 𝓜(s_i) e^{−aνs_i/2}, s_i = 2^{−i}. The terms with s_i ≥ 1/ν have 1 + log(1/s_i) ≤ C log ν. They contribute at most C ν^{1−1/d} log ν · Σ (νs_i)^{d+1/d} e^{−aνs_i/2}, where the sum over a dyadic sequence is at most C_a. The terms with s_i < 1/ν contribute at most Cν^{d+1} Σ (1+i) s_i^{d+1/d} ≤ Cν^{d+1} ν^{−d−1/d} log ν. ∎

## 4. Balls with centre in K, and the full-space process

For a > 0, Δ ≥ 0 and ν > 0, the substitution τ = νr^d gives

(4.1) ν^{d+1} ∫_Δ^∞ r^{d²−1} e^{−aνr^d} dr = (ν/d) ∫_{νΔ^d}^∞ τ^{d−1} e^{−aτ} dτ ≤ C_a ν e^{−aνΔ^d/2}.

By (1.3), for ν ≥ 1,

(4.2) ∫_{R^d} e^{−aνΔ(z)^d/2} dz = ∫_0^∞ |{Δ ≤ ε}| · d(−e^{−aνε^d/2}) ≤ C_a(ν^{−1/d} + ν^{−1}) ≤ C_a ν^{−1/d}.

**Lemma 5.** Let a > 0 and ν ≥ 2.

- (a) ν^{d+1} ∫_{K^{d+1}} 1[z(x) ∈ K, B(x) ⊄ int K] e^{−aνV(x)} dx ≤ C_a ν^{1−1/d}.
- (b) ν^{d+1} ∫_{(R^d)^{d+1}} 1[B(x) ∩ K ≠ ∅, B(x) ⊄ int K] e^{−aνω r(x)^d} dx ≤ C_a ν^{1−1/d}.
- (c) ν^{d+1} ∫_{K^{d+1}} e^{−aνV(x)} dx ≤ C_a ν.

*Proof.* (a) If z ∈ K and all x_i ∈ K, then r ≤ D, so V ≥ c r^d by (1.1). If B(z,r) ⊄ int K, then r ≥ Δ(z). Use (1.4), (4.1), (4.2).

(b) If z ∈ K, then r ≥ Δ(z) as before. If z ∉ K, then r ≥ dist(z,K) = Δ(z). Use (1.4), (4.1), (4.2).

(c) For z ∈ K use V ≥ c r^d and (4.1) with Δ = 0, and integrate over z ∈ K. For z ∉ K use Corollary 4 and ν^{1−1/d} log ν ≤ Cν. ∎

## 5. The Poisson case

Let η be a stationary Poisson process on R^d with intensity n ≥ 2, and X' = η ∩ K, which is a copy of X'_n. Call a d-simplex of Del(η), or of Del(X') when |X'| ≥ d+1, *inner* if its closed circumball lies in int K, and *outer* otherwise.

**The inner simplices of Del(η) and Del(X') are the same.** In either case they are the (d+1)-subsets of X' whose circumball lies in int K and has no point of X' in its interior.

Let N_k be the number of k-faces of Del(η) whose lexicographically smallest vertex lies in K. The measure "mean number of k-faces with smallest vertex in a set" is translation invariant, so by scaling E N_k = c_{d,k} n. Let O' be the number of outer simplices of Del(X') (zero if |X'| ≤ d), and O the number of outer simplices of Del(η) with at least one vertex in K.

> **Claim.** |f_k(X') − N_k| ≤ 2^{d+1}(O + O' + 1[|X'| ≤ d]).

*Proof.* Let |X'| ≥ d+1.

- Let F be a k-face of Del(X') that lies in no outer simplex of Del(X'). It lies in some d-simplex of Del(X'), which is inner, hence a simplex of Del(η). So F is a k-face of Del(η) with all vertices in K, and it is counted in N_k. Therefore f_k(X') ≤ N_k + 2^{d+1}O'.
- Let F be counted in N_k and lie in no outer simplex of Del(η). It lies in some d-simplex of Del(η), which is inner, hence a simplex of Del(X'). So F is counted in f_k(X'). If F lies in an outer simplex of Del(η), that simplex has a vertex in K, namely the smallest vertex of F, and is counted in O. Therefore N_k ≤ f_k(X') + 2^{d+1}O.

Let |X'| ≤ d. Then f_k(X') ≤ 2^{d+1}. There is no inner simplex, so N_k ≤ 2^{d+1}O. ∎

By the multivariate Mecke formula, with P(no point of X' in the interior of B(x)) = e^{−nV(x)},

E O' = (n^{d+1}/(d+1)!) ∫_{K^{d+1}} 1[B(x) ⊄ int K] e^{−nV(x)} dx ≤ C n^{1−1/d} log n,

by Lemma 5(a) for z ∈ K and Corollary 4 for z ∉ K. Similarly E O ≤ C n^{1−1/d} by Lemma 5(b), because the probability for η is e^{−nωr^d}. Also P(|X'| ≤ d) ≤ C n^d e^{−n}. All of this is finite, so c_{d,k} < ∞: indeed N_k ≤ 2^{d+1}(O + number of simplices of Del(X')), which has finite mean by Lemma 5(c). This proves

(5.1) |E f_k(X'_n) − c_{d,k} n| ≤ C n^{1−1/d} log n (n ≥ 2).

**The constant.** The pairs (smallest vertex, circumcentre) of the d-simplices of the stationary mosaic at intensity one form a point process on R^d × R^d whose intensity measure is invariant under diagonal translations. It has the form dx ρ(dv) in the coordinates (x, v = centre − x), so its two marginals have equal intensity, and c_{d,d} is the mean number of circumcentres per unit volume. By Mecke, (1.4), and ∫_0^∞ r^{d²−1} e^{−ωr^d} dr = Γ(d)/(dω^d),

c_{d,d} = (1/(d+1)!) · d! · (dω)^{d+1} v_d · (d−1)!/(d ω^d) = d! d^{d−1} ω v_d/(d+1),

because (d−1)! d^d = d! d^{d−1}. This is C_d in (2.3), with μ_d = ω. ∎

## 6. Fixed n

Let g(m) = E f_k(X_m), and let Y be the next independent uniform point, so X_{m+1} = X_m ∪ {Y}.

> **Lemma 6.** |g(m+1) − g(m)| ≤ C for all m ≥ 0.

*Proof.* For m ≤ 2d+2 both terms are bounded. Let m > 2d+2.

*New faces.* Let F ⊂ X_m be a k-face of Del(X_{m+1}). A ball showing this also shows that F is a k-face of Del(X_m). So every k-face of Del(X_{m+1}) that is not one of Del(X_m) contains Y, and therefore lies in a d-simplex of Del(X_{m+1}) with vertex Y. By exchangeability the expected number of such d-simplices is (d+1)/(m+1) · E f_d(X_{m+1}).

*Lost faces.* Let F be a k-face of Del(X_m) but not of Del(X_{m+1}), and let T ∈ Del(X_m) be a d-simplex containing F. Then Y lies in the circumball of T, since otherwise T and hence F would survive. The expected number of such T is C(m,d+1) E[V(1−V)^{m−d−1}], where V = V(X_1,…,X_{d+1}).

*Bounds.* For M ≥ 2d+2 we have M−d−1 ≥ M/2, so (1−V)^{M−d−1} ≤ e^{−MV/2}, and by Lemma 5(c)

E f_d(X_M) = C(M,d+1) E(1−V)^{M−d−1} ≤ M^{d+1} ∫_{K^{d+1}} e^{−MV(x)/2} dx ≤ CM.

So the expected number of new simplices at Y is bounded. For the second quantity use V e^{−mV/2} ≤ (4/m) e^{−mV/4}, since y e^{−y} ≤ 1 for y = mV/4. By Lemma 5(c) it is at most (4/m)·Cm = C. Each d-simplex has at most 2^{d+1} faces. ∎

Let N be Poisson with mean n. Then E f_k(X'_n) = E g(N), and by Lemma 6

|E f_k(X'_n) − g(n)| ≤ C E|N−n| ≤ C√n ≤ C n^{1−1/d}, as d ≥ 2.

Together with (5.1) this gives E f_k(X_n) = c_{d,k} n + O(n^{1−1/d} log n). **The Theorem is proved.** ∎

**Remark (linear upper bound for bounded densities).** Let the points be independent with a density g on K, 0 < a ≤ g ≤ b. Then E f_d(X_n) ≤ C(n,d+1) b^{d+1} ∫_{K^{d+1}} (1 − aV(x))^{n−d−1} dx = O(n) by Lemma 5(c). So linear expected size holds for "quasi-uniform" samples in every convex body. Dwyer notes this for the ball (p. 365).

## 7. Where an error would most likely hide

1. **Lemma 1, Steps 3 and 4.** This replaces the usual economic cap covering. It must not use that the caps are minimal, and it does not: it uses only a point y in both half-size symmetric cores, that C is a halfspace section of the *same* convex set Q, and that the volumes are comparable.
2. **Proposition 3, Case 2.** The lifted caps must have comparable volumes within a class (hence the double dyadic splitting in V and H) and must lie in the set W of volume O(H_0 s^{1/d}). The number of classes must be finite for fixed s. This is why H > 2D² is treated separately, and why Lemma 2(a) is needed.
3. **Section 5, the Claim.** A face of Del(X') may lie on the hull of X' and still lie only in inner simplices. This does no harm, because the comparison uses only one simplex containing the face, not its full star.

## 8. What was checked

**Constants.** c_{d,d} equals (2.3) algebraically. For d = 3 the formula gives 6·9·(4π/3)·(24π/630)/4 = 24π²/35.

**Known cases.** For d = 2 the result agrees with f_2 = 2n − 2 − h. For the cube, Avis and Bhattacharya's empirical value 6.31 at n = 1000 (quoted by Dwyer) agrees with the simulation below, and it is explained by the boundary correction.

**Simulation (floating point; evidence only, not part of the proof).** Command: `python simulate.py` (numpy, scipy). The last column is the number of simplices with circumcentre outside K, divided by n^{1−1/d}. It stays bounded, in line with Corollary 4.

```
Part 1: mean of f_k/n; limits: {2: [1, 3, 2], 3: [1, 7.7677, 13.5355, 6.7677]}
last column: (# simplices with centre outside K) / n^(1-1/d)
square       n=  1000  f_k/n = [1.    2.979 1.98 ]   2.902
square       n=  8000  f_k/n = [1.    2.997 1.997]   3.344
square       n= 64000  f_k/n = [1. 3. 2.]   3.488
triangle     n=  1000  f_k/n = [1.    2.983 1.984]   3.773
triangle     n=  8000  f_k/n = [1.    2.997 1.997]   4.140
triangle     n= 64000  f_k/n = [1. 3. 2.]   4.216
cube         n=  1000  f_k/n = [ 1.     7.405 12.744  6.338]   11.638
cube         n=  8000  f_k/n = [ 1.     7.639 13.263  6.624]   13.700
cube         n= 64000  f_k/n = [ 1.     7.713 13.423  6.71 ]   14.556
tetrahedron  n=  1000  f_k/n = [ 1.     7.401 12.755  6.353]   15.709
tetrahedron  n=  8000  f_k/n = [ 1.     7.627 13.244  6.617]   18.001
tetrahedron  n= 64000  f_k/n = [ 1.     7.701 13.401  6.7  ]   18.901
```

The elementary facts of Section 3 for d = 2 (identity (3.1), Lemma 2 up to its constants, the bound ∫_A φ ≥ HV/(d+1)) were also tested on random polygons, by quadrature along rays from p:

```
Part 2: elementary facts of Section 3 on random polygons (d = 2)
1000 balls tested, 0 violations; smallest (integral of phi)/(HV/3) = 1.000005
```

The lower bound HV/(d+1) is attained in the limit (caps at a corner), so the ratio 1 is expected. A first version of this test used Monte Carlo volumes and reported 2 failures in 287 balls. A rerun showed that such failures concern only this inequality, by the sampling error near equality. The deterministic version above has none.

## 9. Literature

**Checked on 22 December 2026. No proof of the conjecture was found.**

- **Bienkowski, Damerow, Meyer auf der Heide, Sohler**, *Average case complexity of Voronoi diagrams of n sites from the unit cube* (EuroCG 2005): O(n) for the cube, without the constant. They write that linearity "has been conjectured … for any uniform distribution in a convex domain but until now no explicit proofs were given".
- **Har-Peled and Harb**, arXiv:2208.03829: a new proof of O(n) for the cube, without the constant.
- **Devillers, Glisse, Goaoc**, INRIA RR-8168 (2012; SoCG 2013): bounds up to logarithmic factors for the ball and for smooth convex bodies of bounded curvature.
- **Edelsbrunner, Nikitenko, Reitzner**, arXiv:1607.05915: expected numbers of simplices of every dimension in the stationary Poisson–Delaunay mosaic (explicit values for d ≤ 4).
- **Penrose and Yukich**, *Weak laws of large numbers in geometric probability*, arXiv:math/0107149. Theorem 2.1 gives the limit for stabilising functionals *provided* a uniform moment condition (their (2.5)) holds. They verify it for Voronoi and Delaunay graphs only for d = 2 and convex polygons (Theorem 2.5 and the remark after its proof). The moment condition near ∂K is exactly the point at issue here for d ≥ 3. **Penrose**, arXiv:0711.4486 (Bernoulli 2007), treats Voronoi set estimation in the unit cube, not Delaunay face counts.
- **This repository**, `research/major-open-problems-2026-12-16/probability/dwyer-delaunay-mean-sharp-surface-correction.md` (unrefereed): the leading and surface terms under a uniform supporting outer ball, which excludes flat facets. Nothing in the present proof relies on it.

**Not accessible, and should be looked at before any claim of priority.** R. A. Dwyer, *The expected number of k-faces of a Voronoi diagram*, Comput. Math. Appl. 26(5) (1993), 13–21 (also NCSU report TR-93-01). Both copies were blocked for automated access. Two papers indicate that it treats the unit ball: Erickson, arXiv:cs/0110030, p. 2, and Devillers–Glisse–Goaoc, Section 4. But Devillers' encyclopedia article "Delaunay Triangulation and Randomized Constructions" cites it for size Θ(n) for uniform points "in a compact convex of fixed volume, … with a constant exponential in d". The 2005 paper above, written later, still calls the linear bound for convex domains unproved, but its reference list contains only Dwyer's 1991 paper.

**Searches made.** Web searches (including "2026" and hexagonmath.org), the arXiv API, Zenodo, OpenAlex (all titles citing the 1991 and 1993 papers), Crossref, zbMATH Open, Semantic Scholar.

---

## Remarks added after the review

An independent AI referee rederived every step from (1.1) to Lemma 6, with all constants and exponents, and found no
gap ([report](../dwyer-review/REPORT.md)). Verdict: **(a) the leading term ES_n ~ C_d n for every convex body, d ≥ 2
(the conjecture), (b) the error term O(n^{1−1/d} log n), (c) the k-face statement and (d) the transfer between Poisson
input and fixed n are correct.** This is not human peer review. The following is part of this document and corrects
Section 9.

1. **Priority is open; make no novelty claim.** R. A. Dwyer, *The expected number of k-faces of a Voronoi diagram*,
   Comput. Math. Appl. 26(5) (1993), **13–19** (not 13–21), remains unread: the publisher's page, the NCSU repository
   copy and CiteSeerX all refused automated access (the coordinating session tried once more and was blocked as well).
   Section 9 understates the concern. Devillers, Glisse and Goaoc (INRIA RR-8168, p. 4) state their k-face bound for "a
   smooth convex body in R^d" and say it is weaker than the earlier bound proven by Dwyer, citing the 1993 paper; they
   are **not** evidence that the 1993 paper treats only the unit ball. O. Devillers's encyclopedia article cites the
   same paper for "a compact convex". On the other side, J. Erickson describes it as treating the unit ball, and
   Bienkowski et al. (2005) call the convex case unproved, citing only Dwyer 1991. A. Affentranger, "Random spheres in
   a convex body" (1990), cited there, is also unread. Until someone reads the 1993 paper this is "a proof", not "the
   first proof".
2. **The main danger is real and is handled.** K ∩ B of volume about s need not lie in a cap of K of volume O(s); the
   proof never uses such a cap. For H ≤ 2D² it covers halfspace sections of the epigraph {y ≥ |x|²} over K in R^{d+1}
   and projects; the factor H₀ cancels and there are O(1 + log 1/s) classes. Nearly flat spheres (H > 2D²) are
   sandwiched between two caps of K of comparable volume. Lemma 1 does not need minimal caps. No degree bound near
   facets is needed: the coupling uses only one d-simplex containing each face.
3. **The logarithm is probably not needed** (referee's numerics in d = 2: the measure of Proposition 3 divided by
   s^{5/2} levels off down to s = 2^{−16}).
4. **Numerics (evidence only).** The referee's d = 3 simulations (cube, tetrahedron, 1×1×0.01 box, 1×0.01×0.01 needle,
   cylinder, cone, ball, up to 10⁵ points): simplices per point rise towards 6.768, and the number of simplices with
   exterior circumcentre divided by n^{2/3} levels off for every body (from about 10 for the ball to 110 for the flat
   box).
5. **Not checked:** Section 9's descriptions of Penrose–Yukich, Har-Peled–Harb and Edelsbrunner–Nikitenko–Reitzner (the
   proof uses none of them); the covering in Lemma 1 was not tested numerically.
