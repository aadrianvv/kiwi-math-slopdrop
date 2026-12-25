# Maz'ya's Problem 44 (§5.23) in the strongly elliptic range ν > 1

*AI-generated research draft. Not peer reviewed.*

**Source.** V. Maz'ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*
(2018), [§5.23](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=24):

> Let Ω be a domain with compact closure and whose boundary ∂Ω is smooth outside one point. We assume that near this point ∂Ω coincides with a cone, not necessarily a Lipschitz graph.
> We consider the Dirichlet problem Δu + (1 − 2ν)^{-1}∇ div u = 0 in Ω, u = g on ∂Ω, where ν < 1. The case ν = 1/2 corresponds to the Stokes system, when the condition div u = 0 becomes explicit.
> By [81] for n = 3 (see also [33, Sections 3.6 and 5.5]) and [13] for n ≥ 3, the generalized maximum principle ‖u‖_{C(Ω)} ≤ C‖g‖_{C(∂Ω)} (5.19) holds provided ν ≤ 1/2. The proof fails for ν > 1/2, which gives rise to the following
> **Problem.** Prove (5.19) under the assumption 1/2 < ν < 1.

**What this note does and does not answer.** As printed, the statement is false ([../mazya44/PROOF.md](../mazya44/PROOF.md)). The operator is
strongly elliptic exactly for ν < 1/2 and for ν > 1, so the natural question left by "ν ≤ 1/2" is the range **ν > 1**. That this was
the intended range is a guess, not a documented fact. This note treats that range. **It does not solve the problem as printed.**

**Verdict.**
* **n = 3: (5.19) holds for every ν > 1 and every cone with smooth cross-section** (Theorem A). The same proof covers ν < 1/2, which was known.
* **n ≥ 4: (5.19) fails for 1 < ν < (n+1)/4**, already outside a thin circular cone (Theorem B; it rests on a published theorem of
  Maz'ya, Nazarov and Plamenevskii). For n ≥ 4 and ν ≥ (n+1)/4 nothing is claimed.

Notation: α = (1−2ν)^{-1}, k = 1+α = (2−2ν)/(1−2ν), Lu = Δu + α∇div u = −curl curl u + k∇div u (n = 3). Strong ellipticity is k > 0; ν > 1 is 0 < k < 1,
and ν < 1/2 is k > 1.

---

## 1. Statements

Let ω ⊂ S², ω̄ ≠ S², be a non-empty open set with smooth boundary, and K = {x ≠ 0 : x/|x| ∈ ω} ⊂ R³. A number λ ∈ C is an *eigenvalue* if there is a field
u = r^λψ(x/|x|), ψ ∈ H¹₀(ω)³, ψ ≠ 0, with Lu = 0 in K.

**Theorem 1.** For every k > 0 and every such ω, the closed strip −1 ≤ Re λ ≤ 0 contains no eigenvalue.

**Theorem A.** Let Ω ⊂ R³ be a bounded domain with ∂Ω smooth outside O, coinciding near O with a cone K as above. Let ν < 1/2 or ν > 1. Then there is C = C(Ω,ν)
such that for every g ∈ C(∂Ω)³ the Dirichlet problem has a solution u ∈ C^∞(Ω) ∩ C(Ω̄), the limit of the energy solutions with smooth data g_m → g (uniformly), and
sup_Ω|u| ≤ C max_{∂Ω}|g|.

**Theorem B.** Let n ≥ 4 and 1 < ν < (n+1)/4. If ε is small enough and Ω ⊂ R^n is a bounded domain, smooth outside O, that coincides near O with the exterior of the cone
{|x′| ≤ εx_n}, then there are smooth data g for which the energy solution is unbounded. So (5.19) fails. (Ω is even a Lipschitz graph domain near O.)

## 2. Equations on the sphere

Write u = r^λ(a e_r + v), a scalar and v tangential, both vanishing on ∂ω; they are smooth up to ∂ω. All operators below are on S². Put c = curl v (scalar), and
D = (λ+2)a + div v, so that div u = r^{λ−1}D. Then Lu = 0 is equivalent to

(R) −Δa − (λ+1)(λ+2)a = [k(λ−1) − (λ+1)] D,
(T) rot c + λ∇a − λ(λ+1)v = k∇D,

where rot is the adjoint of curl: ∫ rot c·v̄ = ∫|c|² for v = 0 on ∂ω. (Checked exactly in `check.py`.) Let all integrals be over ω and

A = ∫|a|², G = ∫|∇a|², V = ∫|v|², X = ∫Dā = x + iy.

Since div v = D − (λ+2)a, testing (T) with v̄ and (R) with ā gives

(E1) ∫|c|² + k∫|D|² + λ(λ̄+2)A − λ(λ+1)V − λX̄ − k(λ̄+2)X = 0,
(E2) G − (λ+1)(λ+2)A = [k(λ−1) − (λ+1)] X.

The boundary condition gives ∫∇a·v̄ = −∫a div v̄, hence by Cauchy–Schwarz

(C) |X − (λ+2)A|² ≤ G V,

and also |X|² ≤ A∫|D|².

## 3. No eigenvalue at λ = 0

Here (E1) and (E2) read ∫|c|² + k∫|D|² = 2k Re X and G − 2A = −(k+1)Re X. So

∫|c|² + k∫|D|² + (2k/(k+1))(G − 2A) = 0.  (3.1)

Extend a by zero to S². Its component of degree l ≥ 1 contributes l(l+1) − 2 ≥ 0 times its squared norm to G − 2A, and the mean contributes −2|∫a|²/(4π). So G − 2A ≥ −2|∫a|²/4π.
Since ∫div v = 0, ∫D = 2∫a and ∫|D|² ≥ 4|∫a|²/|ω| ≥ 4|∫a|²/4π. The left side of (3.1) is therefore at least

(k|∫a|²/4π)(4 − 4/(k+1)) = (4k²/(k+1))|∫a|²/4π ≥ 0.

Hence ∫a = 0. Then every term of (3.1) is non-negative, so c = 0, D = 0 and G = 2A. The extension of a is then a spherical harmonic of degree one; it vanishes on S²∖ω, which has interior points, so a = 0.
Now div v = 0 and curl v = 0, and v extended by zero is a harmonic H¹ field on S², so v = 0. ∎

## 4. No eigenvalue at λ = iτ, τ ≠ 0

**Reduction.** If a = 0 then A = G = X = 0 and Im(E1) gives τV = 0, so v = 0. So let a ≠ 0 and normalise A = 1. Put s = 1 − k < 1. The imaginary part of (E2), then the imaginary part of (E1) divided by τ,
then the real part of (E2), give

y = τ(3 − sx)/(2−s), V = (4s − 2 − s²x)/(2−s), G = 2 − (2−s)x + τ²V.  (4.1)

With these, a direct computation gives the identity (`check.py`)

(2−s)²/(1−s) · [ |X − (2+iτ)|² − GV ] = (2−s)Q(x) + τ²(3 − sx)(5s − 1 − s(1+s)x),  (4.2)
Q(x) = (2−s)(1+s)x² − 2(6−s)x + 12.

**Case 0 < s < 1 (that is, ν > 1).** V ≥ 0 means x ≤ x₀ := (4s−2)/s². Note 2 − x₀ = 2(1−s)²/s² > 0.
* Both factors multiplying τ² in (4.2) decrease in x. At x₀ they equal (2−s)/s > 0 and (1−s)(2−s)/s > 0. So the τ² term is positive for x ≤ x₀.
* Q is convex, Q(2) = −4(1−s)² < 0 and Q(x₀) = 4(2−s)(1−s)³/s⁴ > 0. If Q(z) ≤ 0 for some z < x₀ < 2, convexity would give Q(x₀) ≤ 0. So Q > 0 on (−∞, x₀].

Hence the right side of (4.2) is positive, |X − (2+iτ)A|² > GV, against (C).

**Case s = 0 (k = 1).** V = −1 < 0, impossible.

**Case s < 0 (ν < 1/2).** V ≥ 0 gives x ≤ (4s−2)/s² < 0, so −sx = |s|x ≤ −4 − 2/|s| and w := y/τ = (3−sx)/(2−s) < 0. The real part of (E1), after (4.1), is ∫|c|² + k∫|D|² = 2k(x + τy)
(`check.py`). With ∫|D|² ≥ x² + y² this gives (x² − 2x) + τ²w(w−2) ≤ 0; but both terms are positive. ∎

## 5. Proof of Theorem 1

For λ ∈ C define on H¹₀(ω)³ the form a_k(λ; ψ, φ) = ∫ curl_λψ · conj(curl_{−1−λ̄}φ) + k div_λψ conj(div_{−1−λ̄}φ), where curl(r^λψ) = r^{λ−1}curl_λψ and similarly for div. Let 𝔄_k(λ): H¹₀ → H^{−1} be its operator.

*Eigenvalues are the λ with ker 𝔄_k(λ) ≠ 0.* Integrate curl u·curl w̄ + k div u div w̄ over K ∩ {1<|x|<2} with u = r^λψ, w = r^{−1−λ̄}φ. The integrand is homogeneous of degree −3, and the fluxes through |x| = 1 and |x| = 2 cancel because they are
homogeneous of total degree 0. Also 𝔄_k(λ)* = 𝔄_k(−1−λ̄), so the spectrum is symmetric under λ → −1−λ̄.

*Bound on Im λ.* Let Re λ ∈ [−1,0], τ = Im λ, and k in a compact subset of (0,∞). Replacing λ and −1−λ̄ by iτ in the form changes it by O((‖∇ψ‖+(1+|τ|)‖ψ‖)‖ψ‖). For λ = iτ,

∫|curl_λψ|² + |div_λψ|² = ∫ |c|² + |∇a − (1+iτ)v|² + |(2+iτ)a + div v|²
 = ∫ |c|² + |div v|² + |∇a|² + τ²(|a|²+|v|²) + O((‖∇ψ‖+(1+|τ|)‖ψ‖)‖ψ‖),

since the cross terms 2Re iτ∫∇a·v̄ and 2Re iτ∫a div v̄ cancel. As ∫|c|²+|div v|² = ∫|∇v|²+|v|² on the unit sphere, Re a_k(λ;ψ,ψ) ≥ c₀(‖∇ψ‖²+τ²‖ψ‖²) − C‖ψ‖². So eigenvalues in the strip satisfy |Im λ| ≤ N with N uniform in k.
The same inequality shows that 𝔄_k(λ) is Fredholm of index 0 for each λ in the strip, and invertible for large |Im λ|; it is polynomial in λ and continuous in k.

*Continuation in k.* By Sections 3 and 4 no eigenvalue lies on Re λ = 0 for any k > 0, and by symmetry none on Re λ = −1. Hence no eigenvalue lies on the boundary of the rectangle −1 ≤ Re λ ≤ 0, |Im λ| ≤ N+1, for k between 1 and the given value. By the Gohberg–Sigal
theorem (operator Rouché theorem) the number of eigenvalues inside, with multiplicity, does not depend on k. For k = 1, L is the Laplacian acting on Cartesian components, so an eigenvalue satisfies λ(λ+1) = μ with μ > 0 an eigenvalue of the Dirichlet problem for −Δ on ω.
In the strip, λ(λ+1) is real only for λ ∈ [−1,0] or Re λ = −1/2, and then it is ≤ 0. So the number is zero. ∎

## 6. Theorem 1 implies Theorem A

This is the standard route (compare Maz'ya–Plamenevskii); it is included for completeness, and it uses standard local estimates and Kondrat'ev's theorem without proof. Eigenvalues are finite in number in vertical strips of finite width, so by Theorem 1 there is δ ∈ (0,1) such that −1/2 ≤ Re λ ≤ δ contains none.

**Energy.** ∫|curl u|² + k|div u|² ≥ min(1,k)∫|∇u|² on H¹₀(Ω), so the Dirichlet problem is uniquely solvable in H¹ and there is a Green matrix G(x,y) = G(y,x)^T.

**Decay lemma** (Kondrat'ev's theorem). If w ∈ H¹(K∩B_ρ) solves Lw = 0 and w = 0 on ∂K∩B_ρ, then |w(y)| ≤ C(|y|/ρ)^δ ρ^{−1/2}‖∇w‖_{L²(K∩B_ρ)} for |y| < ρ/2, with C = C(K,ν). Finite energy excludes exponents with Re λ ≤ −1/2.

**Green matrix.** Let K coincide with Ω in B_{r₀}, d(x) = dist(x,∂Ω).
* (i) Let s ≤ c|x| (or s ≤ c when |x| ≥ r₀/4). After dilation by 1/s the domain Ω∩B(x,s) is smooth with uniform bounds. If F ∈ L² vanishes in B(x,s) and Lw = div F, w ∈ H¹₀(Ω), then local estimates give |w(x)| ≤ C min(1,d(x)/s) s^{−1/2}‖∇w‖_{L²} ≤ C min(1,d(x)/s) s^{−1/2}‖F‖_{L²}.
 By duality ‖∇_yG(x,·)‖_{L²(Ω∖B(x,s))} ≤ C min(1,d(x)/s)s^{−1/2}.
* (ii) |y| ≤ |x|/2, |y| small: (i), the decay lemma and local estimates in y give |G(x,y)| ≤ C|x|^{−1}(|y|/|x|)^δ and |∇_yG(x,y)| ≤ C|y|^{−1}|x|^{−1}(|y|/|x|)^δ.
* (iii) |y| ≥ 2|x|: by symmetry |G(x,y)| ≤ C|y|^{−1}(|x|/|y|)^δ, and local estimates in y give |∇_yG(x,y)| ≤ C|y|^{−2}(|x|/|y|)^δ.
* (iv) |x|/2 ≤ |y| ≤ 2|x|, or both |x|,|y| bounded below: (i) with s = c|x−y| and local estimates in y give |∇_yG(x,y)| ≤ C min(1,d(x)/|x−y|)|x−y|^{−2} for y ∈ ∂Ω.

**Poisson integral.** For smooth g the energy solution is u(x) = ∫_{∂Ω}P(x,y)g(y)dS_y with |P| ≤ C|∇_yG|. (Near O, G(x,·) = O(|y|^δ), ∇_yG = O(|y|^{δ−1}), u = O(1), ∇u = O(|y|^{−1}), so the contribution of |y| = ε to Green's formula is O(ε^{1+δ}). Here u = O(1) follows from the decay lemma's inhomogeneous version for smooth g.)
The part of ∂Ω with |y| ~ R has area O(R²). By (ii) and (iii) its contribution to ∫|P|dS is at most C(R/|x|)^{1+δ} for R ≤ |x|/2 and C(|x|/R)^δ for R ≥ 2|x|; the sum over dyadic R is bounded. By (iv) the region |y| ~ |x| contributes at most
C∫min(1,d(x)/|x−y|)|x−y|^{−2}dS_y ≤ C, because |x−y| ≥ d(x). So sup_x∫|P(x,y)|dS_y < ∞, which is (5.19) for smooth g.

**Continuity.** Let g be smooth. Constants are solutions, so u(x) − g(O) = ∫P(x,y)(g(y)−g(O))dS_y; splitting at |y| = η and using (iii) for |y| > η, the limit as x → O is 0. So u ∈ C(Ω̄). For g ∈ C(∂Ω) take smooth g_m → g uniformly; by the bound, u_m converges uniformly. ∎

## 7. Proof of Theorem B

**Published input** (V. G. Maz'ya, S. A. Nazarov, B. A. Plamenevskii, *On the singularities of solutions of the Dirichlet problem in the exterior of a slender cone*, Mat. Sb. 122 (1983) 435–457; [Math. USSR Sb. 50 (1985)](https://doi.org/10.1070/SM1985v050n02ABEH002837); read in Russian).
Let P be a strongly elliptic homogeneous second-order T×T system in R^n, n ≥ 4, and let the cone have cross-section εσ, σ ⊂ R^{n−1}. The eigenvalues of the Dirichlet pencil outside the cone that are close to 0 are λ_j(ε) = ε^{n−3}(μ_j + o(1)), where μ_j are the eigenvalues of the product of the
capacity matrix of σ for P(D_y,0) and the fundamental matrix of P* at the point e = (0,…,0,1). (Their Theorems 3.1–3.3.) Their Theorem 4.1(b) adds that the maximum modulus estimate is violated if some Re μ_j < 0.

**Application.** P = −L, σ the unit ball of R^{n−1}. For functions of x′ only, the last component decouples from the others: P(D_y,0) acts on it as −Δ. By rotational symmetry e = e_n is an eigenvector of both matrices, with μ = cap(σ)·Γ_nn(e), cap(σ) > 0.
The symbol of Γ is |ξ|^{−2}(I − (α/(1+α))ξ⊗ξ/|ξ|²), hence with c_n > 0

Γ(x) = c_n[ |x|^{2−n}I − (α/(2(1+α)))(|x|^{2−n}I − (n−2)|x|^{−n}x⊗x) ], α/(1+α) = −1/(2(ν−1)),
Γ_nn(e) = c_n[ 1 − (n−3)/(4(ν−1)) ].

For ν > 1 this is negative exactly when ν < (n+1)/4.

*Multiplicity.* The written proof in that paper assumes that the eigenvalues μ_j are simple; the general case is stated there without proof. Here the other eigenvalue has multiplicity n−1. This should be harmless: the pencil leaves invariant the fields fixed by O(n−1), that is a(θ)e_r + q(θ)e_θ,
and the only constant vectors in that class are multiples of e_n. In this class there is a single, simple eigenvalue near 0, and the argument applies with T = 1. (I checked this reduction, not every line of their proof.) As the pencil is real, this eigenvalue λ₀(ε) is real. So λ₀(ε) < 0 for small ε, and λ₀(ε) > 1 − n/2.

**An unbounded solution.** Let u₀ = r^{λ₀}ψ be the corresponding solution and χ a cut-off, equal to 1 near O with support where Ω is conical. Then w = χu₀ has finite energy, vanishes on ∂Ω and is unbounded, and f = Lw is smooth up to ∂Ω and vanishes near O. Extend f to a function in C_0^∞(R^n) and let
z be a smooth solution of Lz = f in R^n (convolution with the fundamental matrix). Then w − z is an energy solution of the homogeneous system with smooth boundary data −z, and it is unbounded. ∎

## 8. Consistency checks

* `check.py`, exact part (sympy): (R) and (T) for general a, v; (4.1); the real part of (E1); (4.2); the values Q(x₀), Q(2) and of the two factors at x₀. All pass. (E1), (E2) themselves are hand derivations from (R), (T).
* `check.py`, floating point: axisymmetric cones in R³ with removed half-angle 0.05, 0.5, 1, 1.57, 2.3 and ν = 1.001, 1.01, 1.05, 1.2, 2, 10, 0.3: no computed eigenvalue has −1 ≤ Re λ ≤ 0. (Only axisymmetric fields are tested.)
* `cone_fem.py`, floating point: outside a thin cone in R⁴ the eigenvalue nearest 0 is negative for ν = 1.05, 1.15 and positive for ν = 1.35 (threshold 5/4); in R⁵ negative for ν = 1.1, 1.3 and positive for ν = 1.7 (threshold 3/2).

## 9. Relation to the literature

* Dindoš–Maz'ya ([arXiv:1007.5495](https://arxiv.org/abs/1007.5495), Theorem 2.1): a wider strip than Theorem 1, in every dimension, for ν ≤ 1/2 only. Kozlov–Maz'ya–Roßmann (Rostock. Math. Kolloq. 51 (1997), abstract): γ = 1−2ν "is a positive constant".
* For cones that are Lipschitz graphs, the strip −1 ≤ Re λ ≤ 0 in R³ should also follow, for strongly elliptic self-adjoint systems, from a general theorem in the Kozlov–Maz'ya–Roßmann book (from memory, not opened). The new part of Theorem 1 is then the case of non-graph cones, the one the problem asks about.
* Luo–Maz'ya (the list's [47]) prove an L^∞ inequality for −0.194… < α < 1.524… by weighted positivity. Formula (3.1) comes from testing with the operator's own fundamental matrix, and at frequency τ = 0 it works for every α > −1; for τ ≠ 0 it is replaced here by (C).
* Theorem B is an explicit evaluation of a published formula. The 1983 paper applies its formula to the Lamé system only for n = 3.
* Searches on 25 Dec 2026 (arXiv, OpenAlex, Crossref, zbMATH, general web, and web restricted to preprint servers and hexagonmath.org) found no treatment of ν > 1. **Not opened:** Maz'ya–Plamenevskii (the list's [81]); Maz'ya–Roßmann, Ann. Global Anal. Geom. 10 (1992) (doi:10.1007/BF00130916) and the book. Any of them could contain a related statement.

## 10. Not claimed

* Nothing new on the printed range 1/2 < ν < 1, where (5.19) is false in general.
* Nothing for n ≥ 4 and ν ≥ (n+1)/4, nor for cones with non-smooth ω, nor for arbitrary domains.
* The constant C(Ω,ν) is not estimated; no uniformity as ν ↓ 1 is claimed.

## Remarks added after the review

An independent AI referee found **the n = 3 theorem correct, and the n ≥ 4 theorem correct with a stated repair**
([report](../mazya44-strong-review/REPORT.md)). Not human peer review. The edits below have not been carried out
in the text above.

1. **Repair to Theorem B: name the solution class.** The proof shows that for n ≥ 4 and 1 < ν < (n+1)/4 some
   smooth data give an unbounded finite-energy solution. For solutions already in C(Ω̄), (5.19) is not refuted by
   these domains; the referee's sketch argument indicates it holds there. State this in the theorem and in the
   verdict.
2. **Theorem A (n = 3, every ν > 1, every smooth cross-section): correct**, every step rederived. An optional
   uniqueness sentence could be added.
3. **Source.** Quoted accurately. The list says nothing about ν > 1, so the n = 3 result is not the list's own
   background; the ν > 1 reading is this text's guess and is labelled as such.
4. **Checked.** (E1)/(E2), (4.1), (4.2) and §§3–5: correct by hand and in sympy. §6: the bookkeeping closes for any
   positive first exponent, however small; no Green-matrix estimate is quoted (they are derived from standard
   local estimates and Kondrat'ev's theorem). Exponent numerics for n = 3: exact Legendre solutions for circular
   cones, azimuthal modes 0, 1, 2, from thin cones to thin complements: no eigenvalue lies in the strip; first
   exponents are small but positive (e.g. 0.0019 at removed half-angle 10⁻⁸, ν = 1.001). §7: the 1983 theorem is
   cited correctly (read in a partly garbled Russian text); its formula was rederived at leading order from a 2×2
   determinant, which avoids the multiplicity issue; exact roots match it for n = 4, 5, 6 on both sides of
   (n+1)/4; at n = 3 the failure range is empty, as it should be.
5. **Novelty risk: moderate for n = 3, high for the mechanism of Theorem B.** The same 1983 paper, Theorem 4.1(a),
   already gives the n = 3 estimate outside sufficiently thin cones for all strongly elliptic systems; its Lamé
   example takes σ ∉ [1/2, 1], which includes ν > 1. **This must be credited** (with formula (4.4)). What seems new
   is arbitrary non-graph cones in R³ for ν > 1, and the explicit threshold. Not reached: Maz'ya–Plamenevskii
   [81], Maz'ya–Roßmann 1992, and the Kozlov–Maz'ya–Roßmann book beyond its contents page; its sections 11.3,
   11.5 and 11.9 are the first places to check for priority (flag them in §9).
6. **Not checked:** the 1983 proofs, remainder bounds in the referee's determinant derivation, full details of
   the C(Ω̄) sketch, non-circular cones numerically. `check.py` was rerun and passes; `cone_fem.py` was not.
