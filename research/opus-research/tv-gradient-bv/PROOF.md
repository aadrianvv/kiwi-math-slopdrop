# The gradient of the total variation (ROF) minimizer is in BV for 2 ≤ N ≤ 7

AI-generated research draft. It has not been peer reviewed.

**Source question.** H. Brezis, *Some of my favorite open problems*, Rend. Lincei Mat. Appl. 34 (2023), 307–335
([file](https://ems.press/content/serial-article-files/40170)), §8. Let Ω ⊂ ℝ^N, N ≥ 2, be a smooth bounded domain, f smooth
on Ω̄, and let U be the minimizer over BV ∩ L² of Φ(u) = ∫_Ω|∇u| + ½∫_Ω|u−f|².

> **Open Problem 8.1.** Does ∇U belong to BV(Ω)?

It is Open Problem 1 of Brezis, *Remarks on some minimization problems associated with BV norms*, DCDS 39 (2019)
([file](https://sites.math.rutgers.edu/~brezis/PUBlications/223.pdf)), which adds: "Can one prove at least that ΔU is a
measure?". Open Problem 2 there asks whether ∂U/∂n = 0 on ∂Ω "at least in some weak sense (to be determined)".

**Verdict: answered YES for 2 ≤ N ≤ 7. PARTIAL for the problem as printed, which allows every N ≥ 2: N ≥ 8 is not settled here.**

> **Theorem.** Let 2 ≤ N ≤ 7, Ω ⊂ ℝ^N bounded with C^∞ boundary, f ∈ C^∞(Ω̄), U the minimizer of Φ. Then ∇U ∈ BV(Ω;ℝ^N).
> More precisely D²U = H·𝓛^N + (jump part), with H ∈ L^∞(Ω), so ∇U ∈ SBV(Ω) and ΔU is a finite measure. The jump part is
> carried by countably many pieces of level hypersurfaces of U. Moreover the BV trace of ∇U on ∂Ω satisfies ∇U·n = 0
> 𝓗^{N−1}-a.e. on ∂Ω.

**Not claimed.** Nothing for N ≥ 8, where level sets may be singular (see §7). No explicit bound for |D²U|(Ω). The case N = 1
is due to Brezis (2019).

**Idea.** Near one level hypersurface M all level hypersurfaces are graphs over M. Label each by the volume σ between it and M.
Let T(σ) be the value of U on it. Subtracting two Euler–Lagrange equations gives a *bordered* linear system (second variation
plus volume constraint) for the pair (leaf difference, difference of T). Stability makes this system invertible, uniformly near
M. Hence the leaves and T are C^{1,1} functions of σ along the closed set of labels that occur. A flat band is a gap in the set
of labels; T takes the same value at its two ends, so |T'| at the ends is at most C·(width). The widths are summable.

---

## 1. Known facts used

Write u = U, P(E) = P(E;Ω), and for t ∈ ℝ
  F_t(E) = P(E) + ∫_E (t − f) dx, E ⊂ Ω.

**(F1)** u ∈ W^{1,∞}(Ω) (Caselles–Chambolle–Novaga 2011 for convex Ω, N ≤ 7; Porretta 2021, Theorem 1.2, for every smooth Ω).
So u is Lipschitz and extends continuously to Ω̄. Only this is used.

**(F2)** For every t, both {u>t} and {u≥t} minimize F_t among all subsets of Ω (coarea formula; Chambolle 2004,
Caselles–Chambolle–Novaga). For a.e. t this is standard; for all t it follows since L¹ limits of minimizers of F_{t_i}, t_i → t,
minimize F_t.

**(F3) Regularity up to the boundary.** Minimizers of F_t are (Λ,r₀)-minimizers of perimeter with free boundary on ∂Ω, with Λ, r₀
uniform for t in the range of u. For such sets the following is in G. De Philippis, F. Maggi, ARMA 216 (2015)
([arXiv:1402.0549](https://arxiv.org/abs/1402.0549)), after flattening ∂Ω:
 - (a) density (Lemma 2.8): if x ∈ Ω̄ and |E∩B_r(x)| > 0 for all r>0, then |E∩B_r(x)| ≥ c r^N for r ≤ r₁, with c, r₁ uniform. The
   same for Ω∖E;
 - (b) compactness (Theorem 2.9): L¹ limits are minimizers and supports of the boundaries converge locally in the Hausdorff sense;
 - (c) ε-regularity (Theorem 3.1), in the interior and at points of ∂Ω, with uniform C^{1,1/2} graph estimates.

 Let S(E) := {x ∈ Ω̄ : 0 < |E∩B_r(x)| < |Ω∩B_r(x)| for all r > 0}. *For N ≤ 7, S(E) is a compact C^∞ embedded hypersurface with
boundary, S(E)∩∂Ω = ∂S(E), and it meets ∂Ω orthogonally.* Interior points: classical (no singular minimizing cones in ℝ^N, N ≤ 7).
Boundary points: by (a),(b) a blow-up is a nontrivial set K minimizing perimeter in a half-space H, free on ∂H, and it can be taken
to be a cone (monotonicity formula for free boundaries, Grüter 1987; De Philippis–Maggi, Corollary 1.4 and its proof). The
union K' of K and its mirror image minimizes perimeter in ℝ^N: for a competitor G, one of the two halves of G has perimeter at
most P(G)/2, and P(K') = 2P(K;H). So K' is a half-space. It is mirror symmetric and nontrivial in H, so its boundary is
orthogonal to ∂H, and (c) applies. C^{1,1/2} improves to C^∞ by the regularity theory of quasilinear elliptic equations with
conormal boundary condition; bounds in C^{2} depend only on C^{1,1/2} bounds, f and Ω.

**(F4) Harnack up to a conormal boundary.** Let B(η,ζ) = ∫_M [A∇η·∇ζ + b·(η∇ζ+ζ∇η) + cηζ] with bounded coefficients and A
symmetric, uniformly elliptic, on a connected compact smooth manifold M with boundary (possibly empty). If η ∈ H¹(M), η ≥ 0 and
B(η,ζ) ≥ 0 for all 0 ≤ ζ ∈ H¹(M), then η ≡ 0 or ess inf η > 0. Proof: flatten ∂M and reflect evenly; the reflected function is a
supersolution of a divergence-form equation with bounded measurable coefficients, because the test functions ζ are not
required to vanish on ∂M. Apply the weak Harnack inequality (Gilbarg–Trudinger, Theorem 8.18) and connectedness. The same holds
locally.

**(F5) Schauder.** With coefficients in C^α, 0<α<1/2, and λ large, B+λ is an isomorphism from C^{1,α}(M̄) onto 𝒴, the space of
functionals ζ ↦ ∫ F·∇ζ + gζ, F ∈ C^α, g ∈ L^∞ with the natural norm (Lax–Milgram and C^{1,α} regularity for the conormal problem,
Lieberman 1988).

## 2. Facet points and leaves

Call x ∈ Ω̄ a *facet point* if u is constant in a relative neighbourhood of x in Ω̄.

**Lemma 1.** If x ∈ Ω̄ is not a facet point and T = u(x), then x ∈ S(E) for E = {u>T} or for E = {u≥T}.

*Proof.* Every neighbourhood of x contains points with u>T, or every neighbourhood contains points with u<T. Assume the first; the
second is the same with u, f replaced by −u, −f. By continuity |{u>T}∩B_r(x)| > 0 for all r. If |{u≤T}∩B_r(x)| > 0 for all r, then
x ∈ S({u>T}). Otherwise u > T a.e. in some B_r(x)∩Ω. For T' > T the set {u<T'} contains a neighbourhood of x, so (F3)(a),
applied to the complement of {u≥T'}, gives |{u<T'}∩B_ρ(x)| ≥ cρ^N for ρ ≤ r₁. Let T' ↓ T: |{u≤T}∩B_ρ(x)| ≥ cρ^N, a
contradiction. ∎

**Lemma 2 (touching).** Let E ⊂ E' both minimize F_t, let M be a connected component of one of S(E), S(E'), and suppose that M meets
the other one. Then M is a connected component of both.

*Proof.* At a common point x both hypersurfaces have the same tangent (half-)space, since the sets are nested, and at points of
∂Ω both are orthogonal to ∂Ω. So near x both are graphs ψ ≥ ψ' over the same piece, equal at x. The difference is a nonnegative
solution of a linear homogeneous equation as in (F4), with conormal condition on the part on ∂Ω. By (F4) it vanishes near x. So the
set of common points is relatively open in M, and closed; hence it is M. The local coincidence also shows that M is
open and closed in the other hypersurface. ∎

**Fix now** a non-facet point x₀ ∈ Ω̄, t = u(x₀), and let M ∋ x₀ be the component of S({u>t}) or S({u≥t}) given by Lemma 1. Let ν be the
unit normal of M pointing into the set. Choose a smooth vector field X near M in Ω̄, equal to ν on M and tangent to ∂Ω on ∂Ω
(possible since ν is tangent to ∂Ω along ∂M). Its flow gives coordinates (s,y) ∈ M×(−δ₁,δ₁) on a relatively open neighbourhood of M
in Ω̄, with M = {y=0} and ∂Ω = {s ∈ ∂M}. By Lemma 2 we can take δ₁ so small that each of S({u>t}), S({u≥t}) meets {|y| ≤ δ₁} in M or
not at all.

A **leaf** is a pair (ψ,T), ψ ∈ C^1(M̄), |ψ|<δ₁, such that for E = {u>T} or E = {u≥T} we have E∩{|y|<δ₁} = {y>ψ(s)} up to a null set. Then
by continuity u ≥ T above the graph, u ≤ T below it, u = T on it. In particular T is determined by ψ.

**Lemma 3.** Fix 0<α<1/2. For every ε>0 there is δ>0 such that every non-facet point with |y|<δ lies on the graph of a leaf (ψ,T) with
‖ψ‖_{C^{1,α}} ≤ ε, |T−t| ≤ ε.

*Proof.* If not, there are non-facet points x_i with y(x_i) → 0 violating it, and we may assume x_i → x ∈ M. Put t_i = u(x_i) → u(x) = t,
and let E_i be the set of Lemma 1 for x_i. After passing to a subsequence, E_i → E_∞ in L¹, where E_∞ is {u>t} or {u≥t} (if t_i ↓ t
strictly the limit is {u>t}; if t_i ↑ t strictly it is {u≥t}; if t_i = t it is one of them). By (F3)(b), x ∈ S(E_∞), and E_∞ is nested
with the set that has M as a boundary component, so by Lemma 2 M is a component of S(E_∞). By the choice of δ₁,
S(E_∞)∩{|y|≤δ₁} = M, and both {u>t} and {u≥t} lie on the side ν of M near M. By Hausdorff convergence and ε-regularity (F3)(c) at every point of M, for large i the set S(E_i)∩{|y|<δ₁} is a graph
y = ψ_i(s), with ψ_i bounded in C^{1,1/2} and ψ_i → 0 uniformly, hence in C^{1,α}; and E_i is {y>ψ_i} there by L¹ convergence. So
(ψ_i,t_i) is a leaf through x_i satisfying the requirements for large i, a contradiction. ∎

**Order.** Let (ψ₁,T₁), (ψ₂,T₂) be different leaves with sets E₁, E₂. If T₁<T₂ then E₂ ⊂ {u≥T₂} ⊂ {u>T₁} ⊂ E₁, so ψ₁ ≤ ψ₂, and the graphs
are disjoint because u differs on them. If T₁=T₂ the sets are nested, so ψ₁ ≤ ψ₂ or ψ₂ ≤ ψ₁. Thus leaves are totally ordered, and
T is nondecreasing in this order.

## 3. The Euler–Lagrange equation of a leaf

Let J(s,y)>0 be the volume density in the coordinates and dμ a smooth measure on M. For small ψ, up to a constant independent of ψ,
F_T({y>ψ} in the tube, E outside) = I_T(ψ), where

  I_T(ψ) = 𝓙(ψ) − T V(ψ), 𝓙(ψ) = ∫_M a(s,ψ,∇ψ) dμ + ∫_M∫_0^ψ f J dy dμ, V(ψ) = ∫_M∫_0^ψ J dy dμ.

Here a is smooth, and a(s,y,p) is a positive density times the Euclidean-type norm of the covector (−p,1), i.e. a norm restricted to
an affine hyperplane that misses the origin; so D_p²a is positive definite. The minimality of E gives, for every leaf,

  I_T'(ψ) = 0 on C^1(M̄) (natural boundary condition included), D²I_T(ψ) ≥ 0. (3.1)

D²I_T(ψ) is a symmetric form as in (F4), whose coefficients are smooth functions of (s,ψ,∇ψ,T). Hence, for ψ₁, ψ₂ in a fixed small ball of 𝒳 := C^{1,α}(M̄),

  ‖D²I_{T₁}(ψ₁) − D²I_{T₂}(ψ₂)‖_{𝒳→𝒴} + ‖V'(ψ₁) − V'(ψ₂)‖ ≤ C(‖ψ₁−ψ₂‖_𝒳 + |T₁−T₂|), (3.2)

where V'(ψ) = ∫_M J(·,ψ) · dμ is regarded both as an element of 𝒴 and as a functional on 𝒳.

**Lemma 4 (bordered operator).** Let B₀ = D²I_t(0), V₀' = V'(0). The map K₀ : 𝒳×ℝ → 𝒴×ℝ,
K₀(η,τ) = (B₀η − τV₀', V₀'η) is an isomorphism.

*Proof.* By (F5) B₀ = (B₀+λ) − λ is an isomorphism plus a compact operator, so it is Fredholm of index 0. K₀ is a finite rank
perturbation of (η,τ) ↦ (B₀η, 0), which has index 0. So injectivity suffices. Let B₀η = τV₀' and V₀'η = 0. Testing with η gives
B₀(η,η) = 0. Since B₀ ≥ 0 on H¹(M), Cauchy–Schwarz gives B₀η = 0, so τV₀' = 0 and τ = 0. If η ≠ 0 then |η| ∈ H¹ has
B₀(|η|,|η|) = B₀(η,η) = 0, so also B₀|η| = 0, and (F4) gives |η| > 0 on M̄. As M is connected and η continuous, η has one sign, and
V₀'η = ∫ J(·,0)η dμ ≠ 0, a contradiction. ∎

## 4. Leaves are C^{1,1} in the volume label

By Lemma 4 and (3.2) there are ε₀>0 and C such that every bounded operator K with ‖K−K₀‖ ≤ Cε₀ (this includes all operators occurring below, for
leaves with ‖ψ‖_𝒳 ≤ ε₀, |T−t| ≤ ε₀) is invertible with ‖K^{-1}‖ ≤ 2‖K₀^{-1}‖. Label the leaf (ψ,T) by σ = V(ψ).

For a leaf define (η_σ,G_σ) := K_σ^{-1}(0,1), where K_σ(η,τ) = (D²I_T(ψ)η − τV'(ψ), V'(ψ)η).

**Lemma 5.** For two such leaves (ψ₁,T₁), (ψ₂,T₂) with labels σ₁, σ₂, put v = ψ₂−ψ₁, τ = T₂−T₁, h = σ₂−σ₁. Then

 (4.1) ‖v‖_𝒳 + |τ| ≤ C|h|;
 (4.2) ‖v − hη_{σ₁}‖_𝒳 + |τ − hG_{σ₁}| ≤ Ch²; ‖η_{σ₂}−η_{σ₁}‖_𝒳 + |G_{σ₂}−G_{σ₁}| ≤ C|h|;
 (4.3) if T₁ = T₂ and h ≠ 0, then |G_{σ₁}| + |G_{σ₂}| ≤ C|h|.

*Proof.* Subtract I_{T₂}'(ψ₂) = 0 and I_{T₁}'(ψ₁) = 0. Since I_{T₂} = I_{T₁} − τV,
I_{T₁}'(ψ₂) − I_{T₁}'(ψ₁) = τV'(ψ₂). With B̄ = ∫₀¹ D²I_{T₁}(ψ₁+θv)dθ and V̄' = ∫₀¹ V'(ψ₁+θv)dθ this reads

  B̄v − τV'(ψ₂) = 0, V̄'v = h, i.e. K̄(v,τ) = (0,h).

K̄ is near K₀, so (4.1) holds. By (3.2) and (4.1), ‖K̄−K_{σ₁}‖ ≤ C‖v‖ ≤ C|h| and ‖K_{σ₂}−K_{σ₁}‖ ≤ C|h|; the identity
K̄^{-1}−K_{σ₁}^{-1} = K̄^{-1}(K_{σ₁}−K̄)K_{σ₁}^{-1} gives (4.2). If τ = 0 then (4.2) gives |hG_{σ₁}| ≤ Ch², and the same with the
roles exchanged. ∎

By (4.1) the label determines the leaf.

**Choice of the neighbourhood.** Let δ₀ be given by Lemma 3 for ε = ε₀, and δ₀' ≤ δ₀ by Lemma 3 for ε = min(ε₀,δ₀/2). Let S ⊂ ℝ be the set of
labels of the leaves with ‖ψ‖_𝒳 ≤ ε₀, |T−t| ≤ ε₀ and sup|ψ| ≤ δ₀/2. Every non-facet point with |y| < δ₀' lies on a leaf with
label in S. By (4.1), (4.2) the maps σ ↦ ψ_σ ∈ 𝒳, T(σ), η_σ, G_σ are Lipschitz on S; extend them to the closure S̄. All estimates of Lemma 5
persist on S̄, and by continuity u = T(σ) on the graph of ψ_σ for σ ∈ S̄.
By Schauder theory the ψ_σ are bounded in C²(M̄).

**Gaps.** Let (a,b) be a bounded component of the complement of S̄, with a,b ∈ S̄. The points strictly between the graphs of ψ_a and ψ_b satisfy
|y| < δ₀. A non-facet point there would lie on a leaf with ‖ψ‖ ≤ ε₀, |T−t| ≤ ε₀, which by the total order is between the two graphs, so has sup|ψ| ≤ δ₀/2, and its
label would be in S∩(a,b) (V is strictly monotone). Hence all these points are facet points, u is
locally constant there, and the region is connected once ψ_a<ψ_b (see (4.4)). So T(a) = T(b), and (4.3) gives

  |G_a| + |G_b| ≤ C(b−a).

**Positivity.** The label 0 (the leaf M) is not isolated in S̄. Otherwise, all points with 0<|y| small are facet points, u is
constant on each side of M near M, equal to t by continuity, and x₀ would be a facet point. Take σ_i ∈ S, σ_i → 0, σ_i ≠ 0. By the order,
ψ_{σ_i}/σ_i ≥ 0 and (T(σ_i)−t)/σ_i ≥ 0, so by (4.2) η₀ ≥ 0 and G₀ ≥ 0. Also B₀η₀ = G₀V₀' ≥ 0 and V₀'η₀ = 1, so by (F4) η₀ ≥ 2c₀ > 0 on
M̄. Since (v/h,τ/h) = K̄^{-1}(0,1) and (η_σ,G_σ) = K_σ^{-1}(0,1) with K̄, K_σ close to K₀, after decreasing ε₀ (before choosing δ₀, δ₀', S)

  η_σ ≥ c₀, v/h ≥ c₀ on M̄, for all leaves with labels in S̄. (4.4)

## 5. ∇u is BV near M

Let [σ₋,σ₊] be the convex hull of S̄, and I = (σ₋−κ,σ₊+κ) with κ > 0 small. Define Ψ_σ = ψ_σ on S̄, affine in σ on each gap, and
Ψ_σ = ψ_{σ±} + (σ−σ±)η_{σ±} outside the hull. By (4.1), (4.4), σ ↦ Ψ_σ ∈ C^{1,α}(M̄) is Lipschitz, and c₀(σ₂−σ₁) ≤ Ψ_{σ₂}−Ψ_{σ₁} for σ₁<σ₂.
Ψ_σ is bounded in C^{1,1}(M̄). So

  Θ : (s,σ) ↦ (s,y=Ψ_σ(s))

is bi-Lipschitz from M×I onto a relatively open set containing M. Let W be the intersection of this set with {|y|<δ₀'}, and let σ(x)
be the second component of Θ^{-1}. On W we have u = T(σ(x)), where T is extended to I by constants on gaps and outside the hull:
on gaps this was shown; outside the hull, points of W are facet points (S contains all labels occurring in |y|<δ₀'), so u is constant on each side, along the
segments s = const down to the graph of ψ_{σ±}.

Let η̂_σ, σ ∈ I, equal η_σ on S̄, be affine on gaps and constant outside the hull: it is Lipschitz in σ with values in C^{1,α}(M̄), and
η̂ ≥ c₀. Let G^♯ : I → ℝ be the function equal to G on S̄, affine on gaps, constant outside the hull; it is Lipschitz. Let

  Ĝ := G^♯·1_{S̄}.

**Claim.** In the coordinates (s,y), for a.e. point of W,

  ∂_y u = Ĝ(σ)/η̂_σ(s), ∇_s u = −Ĝ(σ)∇_sΨ_σ(s)/η̂_σ(s). (5.1)

*Proof.* On gaps and outside the hull both sides vanish. Almost every σ ∈ S̄ is an accumulation point of S̄ at which σ ↦ T(σ), and for a.e. s also
σ ↦ Ψ_σ(s), is differentiable. By (4.2) the derivatives are G_σ and η_σ(s). Now u∘Θ = T(σ), u is Lipschitz, Θ is bi-Lipschitz and so preserves null sets, so the chain rule holds a.e.:
∂_yu·η_σ = G_σ, ∇_su + ∂_yu∇_sΨ_σ = 0. ∎

**Ĝ ∈ SBV(I), with bounded absolutely continuous derivative.** Ĝ = G^♯ − Σ_{gaps} G^♯1_{(a,b)} − G^♯1_{I∖[σ₋,σ₊]}. On a gap |G^♯| ≤ C(b−a), so the total variation of
G^♯1_{(a,b)} is at most C'(b−a), and Σ(b−a) ≤ |I|. The series converges in BV(I). Each term is piecewise Lipschitz with uniformly
bounded derivative, so the limit has a bounded density, countably many jumps and no Cantor part.

The factors multiplying Ĝ(σ) in (5.1) are bounded Lipschitz functions of (s,σ): η̂ is Lipschitz in σ, C^1 in s and ≥ c₀; ∇_sΨ_σ(s) is
Lipschitz in s because of the C^{1,1} bound and in σ because σ ↦ Ψ_σ ∈ C^{1,α} is Lipschitz. The passage from (s,y) components to
Euclidean components multiplies by smooth functions of x. Hence on W

  ∇u(x) = Ĝ(σ(x))·Y(x), Y bounded and Lipschitz. (5.2)

(s,σ) ↦ Ĝ(σ) is in SBV(M×I), and BV functions, with their a.c., jump and Cantor parts, are preserved by bi-Lipschitz changes of
variables (Ambrosio–Fusco–Pallara, Theorem 3.16, and the coarea formula). So ∇u ∈ SBV(W∩Ω), the density of D²u is bounded, and the jump set is contained in the graphs of
ψ_a, ψ_b over the gaps (a,b), and of ψ_{σ±}.

**Trace.** For σ ∈ S̄, the vector Y at a point of the graph of ψ_σ is normal to this graph, because u = T(σ) on it when σ ∈ S̄ is as in the Claim, and in general by the
formula Y ∥ (−∇_sψ_σ,1) as a covector. The graph meets ∂Ω orthogonally (for σ ∈ S by (F3), for σ ∈ S̄ by passing to the limit). So Y·n = 0 at every point of
W∩∂Ω with σ(x) ∈ S̄, while Ĝ(σ(x)) = 0 in a neighbourhood of every other point of W∩∂Ω. With n extended smoothly, ∇u·n = Ĝ(σ)(Y·n), Ĝ bounded and Y·n
continuous; so |∇u·n| → 0 at every point of W∩∂Ω, and the trace of ∇u·n vanishes.

## 6. Conclusion

Every x ∈ Ω̄ has a relatively open neighbourhood in which ∇u is in SBV with bounded density of D²u: if x is a facet point, ∇u = 0 near
x; otherwise use the set W built from M ∋ x. Finitely many of these sets cover Ω̄. A smooth partition of unity (and ∇u ∈ L^∞)
gives ∇u ∈ SBV(Ω) with |D²u|(Ω) < ∞ and bounded density. The trace statement is local. ∎

## 7. Dimension N ≥ 8, and what is missing

The dimension enters only through (F3): S(E) may have singular points when N ≥ 8. Sections 2–5 use regularity of the single compact
component M through x₀ (nearby leaves are then regular by ε-regularity). So in every dimension D²u is a finite measure near each non-facet point whose component of
S({u>u(x₀)}) or S({u≥u(x₀)}) is a compact regular hypersurface, orthogonal to ∂Ω. Near a singular component two inputs fail: the
leaves are not graphs over M, and the constant in (4.2), which is a third variation of the type ∫|A|³η³ on the leaf (A the second
fundamental form, η the normalised speed of the leaves), is unbounded. What would be needed is that this constant is integrable in σ. Heuristically this holds near an isolated
singularity with a strictly stable, strictly minimizing cone (for the Simons cone in ℝ⁸ it behaves like |σ|^{−2/3}); no argument for
general singular sets was found, and no counterexample either.

## 8. Steps a referee should attack first

1. Lemma 3: that *all* level hypersurfaces near M (of every level, of both types {u>T}, {u≥T}) are single global graphs over M. It rests on Lemmas 1 and 2 and ε-regularity up to ∂Ω.
2. Lemma 4 and Lemma 5: the bordered operator, and the use of stability only at M.
3. The bound |G_a| ≤ C(b−a) at the ends of a flat band, and the formula (5.1).
4. (F3) at the boundary is quoted, except for the reflection argument, which is given.

**Consistency checks.** (i) Radial data: where ∇u ≠ 0, u = f ± (N−1)/r, a smooth function g, and on a thin band (a,b) bounded by radii with the same sign, g(a) = g(b),
so g' has a zero and |g'(a)| ≤ sup|g''|(b−a), in agreement with (4.3). (ii) `check_radial.py` solves the radial problem in the annulus 1<r<2 for
data of fixed C² size with increasing oscillation (floating point, illustration only): the ratio |u'(edge)|/width stays below 1500 and TV(u') stays bounded.
(iii) Heuristically (not proved) the estimate fails for purely local pieces of leaves: positivity of both neighbouring solutions on a short arc does not force small |∇u|.
The proof does use that M is a complete component (V₀'η = 0 against a sign on all of M).

Run: `python check_radial.py` (numpy, scipy; about one second). Expected bands: 4, 7, 9, 5, 0; largest ratio about 1450.

## 9. Literature search (25 December 2026)

No earlier solution was found. Searched: all works that OpenAlex lists as citing Brezis 2023 (about 45) and Brezis 2019; OpenAlex title/abstract queries on ROF regularity since June 2025; arXiv listing
for "Rudin–Osher–Fatemi"; general web; web restricted to hexagonmath.org, zenodo.org, researchgate.net. Nearest: Caselles–Chambolle–Novaga 2011,
Mercier, Porretta 2021 (Lipschitz and W^{1,p} bounds), Brezis 2019 (N = 1). Not reached: zbMATH (request failed), MathSciNet, Google Scholar.

## Remarks added after the review

An independent AI referee rederived every step looking for an error and concluded that **the main theorem
(2 ≤ N ≤ 7) appears correct**, with small omissions whose repairs are written out in its
[report](../tv-gradient-review/REPORT.md). One referee only; not human peer review. The repairs below have not been
carried out in the text above.

1. **Problem match.** Problem 8.1 (2023) asks exactly "Does ∇U belong to BV(Ω)?" for smooth Ω and f, N ≥ 2, with no
   boundary term. Open Problems 1 and 2 of the 2019 paper are also posed for N ≥ 2 (that paper solves N = 1). The
   theorem answers all three for 2 ≤ N ≤ 7; N ≥ 8 stays open.
2. **Lemmas 1–3:** correct; both types of level set are covered; one graph over all of M follows from touching,
   compactness and ε-regularity. **Lemmas 4–5:** correct; the bordered operator stays invertible when the Jacobi
   operator has a kernel, because the kernel function has one sign and volume detects it.
3. **Critical levels:** no gap. For N ≤ 7 no level boundary is singular, so components merge only across a facet
   with interior; finitely many neighbourhoods cover Ω̄, which also makes the band constant uniform.
4. **A shorter proof of Sections 4–5** (in the report): the implicit function theorem puts all leaves near M on
   one smooth curve (ψ*(σ), T*(σ)); stability alone makes this curve a foliation, so U = φ(w) near M with w of
   class C^{1,1} and ∇w ≠ 0; on a band T* has equal end values, so Rolle's theorem gives |T*′| ≤ C·width at the
   edges.
5. **Repairs.** (i) The quoted Lipschitz bound is not needed as an input; continuity of U follows from Harnack in a
   few lines. (ii) Boundary regularity should cite Grüter 1987 (singular dimension ≤ n − 7, so none for N ≤ 7);
   De Philippis–Maggi's Corollary 1.4 alone gives only N = 3. (iii) Lemma 3 at ∂M needs convergence of traces, so
   that nearby leaves actually reach ∂Ω. (iv) The C^{1,1} bound for Ψ_σ outside the hull needs one more line of
   Schauder theory.
6. **Numerics by the referee** (floating point, illustration only): check_radial.py reproduces its stated output;
   in a planar non-radial strip the predicted U matches a direct solution to about 0.1 maximum and 0.004–0.007 mean
   error over a range of 23; with double-peak data the computed |∇U| is 0 to four decimals near the merging point.
7. **Not checked:** the full texts of Grüter, Lieberman, Caselles–Chambolle–Novaga and Mercier; the proofs inside
   De Philippis–Maggi and Porretta; the N ≥ 8 heuristics of Section 7; Schauder theory up to ∂M.
8. **Literature.** No earlier answer found (works citing Brezis 2023 and Porretta by title; arXiv, zbMATH Open,
   Crossref, the web). Not reached: works citing Brezis 2019, MathSciNet, Google Scholar. Claim only "none found".
