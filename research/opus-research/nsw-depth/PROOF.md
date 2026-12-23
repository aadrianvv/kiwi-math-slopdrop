# Maximal halfspace depth of s-concave measures with s ≤ −1

*AI-generated research draft. Not peer reviewed.*

**Source.** S. Nagy, C. Schütt, E. M. Werner, *Halfspace depth and floating body*, Statistics Surveys 13 (2019), 52–118,
[arXiv:1809.10925](https://arxiv.org/abs/1809.10925), Section "Maximal depth of a point":

> **Problem 2.** Is there a non-trivial lower bound for Π(P) for all s-concave measures with s ≤ −1?

> **Problem 1.** Are the lower bounds in part (iii) of Theorem [on the maximal depth: Π(P) ≥ e^{-1} for s=0, Π(P) ≥ (1/(s+1))^{1/s} for other
> −1 < s ≤ 1] sharp? That is, does there exist an s-concave probability measure P with equality on the right hand side?

Here Π(P)=sup_x D(x;P), and D(x;P) is the infimum of P(H) over closed halfspaces H∋x. The survey does not define
"non-trivial". The bound valid for every P on ℝ^d is Π(P) ≥ 1/(d+1). (Square
brackets are ours; STATUS.md has the full verbatim text. The problem numbers are those produced by the arXiv LaTeX source.)

**Verdict. SOLVED (Problem 2); Problem 1 is answered as well.**

* For each finite s ≤ −1: **yes**. There is an explicit bound independent of the dimension, and in each dimension d ≥ 2 the
  best constant is strictly larger than 1/(d+1).
* For all s ≤ −1 at once (equivalently for s = −∞, which the survey's definition includes): **no**. In every dimension the
  constant 1/(d+1) cannot be improved.

## Results

Put α = 1/|s| for s<0 (α=0 for s=−∞), and κ(α) = α^α e^{−α}/Γ(α) for 0<α≤1. Then κ(1)=1/e and κ(α) ≥ α/e.

**Theorem 1.** Let P be an s-concave probability measure on ℝ^d, d ≥ 1.
(a) If −1 ≤ s ≤ 0, then Π(P) ≥ 1/e.
(b) If −∞ < s ≤ −1, then Π(P) ≥ κ(1/|s|) ≥ 1/(e|s|).
In (a) the constant 1/e is the best one independent of d, for every s∈[−1,0].

**Theorem 2.** Let d ≥ 2 and −∞ < s < 0. The minimum m_d(s) of Π(P) over all s-concave probability measures on ℝ^d is
attained, and m_d(s) > 1/(d+1).

**Theorem 3.** Let d ≥ 1. The infimum of Π(P) over all (−∞)-concave probability measures on ℝ^d is 1/(d+1); for d ≥ 2 it is
not attained. Moreover m_d(s) → 1/(d+1) as s → −∞. Hence inf_d m_d(s) → 0 as s → −∞.

**Corollary 4 (Problem 1).** Let −1 < s ≤ 1. An s-concave P with equality in part (iii) exists if and only if s = 1/m for an
integer m ≥ 1. (For s=1/m: the uniform measure on an m-simplex.) For −1<s<0 one even has Π(P) ≥ 1/e > (1/(1+s))^{1/s}.

**Not claimed.** The value of m_d(s) or of inf_d m_d(s) for −∞<s<−1; the correct rate of inf_d m_d(s) as s→−∞ (we only show
that it tends to 0 and is at least κ(1/|s|) ~ 1/|s|); an explicit gap m_d(s) − 1/(d+1) when κ(1/|s|) ≤ 1/(d+1) (Theorem 2 uses
compactness); the best constant for a given s∈(0,1) with 1/s not an integer; anything about uniqueness of the simplex in
Corollary 4.

## 0. Conventions

s-concavity is used in the standard sense, i.e. the defining inequality is required when P(A)P(B)>0. (For s ≤ 0 this agrees
with the survey's wording; for s>0 the inequality fails for P(A)=0 already for uniform measures.) If s′ ≤ s, every s-concave
measure is s′-concave.

*Borell's theorem.* An s-concave probability measure P is concentrated on its affine hull E, of dimension k say; if k ≥ 1 then
s ≤ 1/k and P has a density f with respect to Lebesgue measure on E, positive on a relatively open convex set and zero
outside, with f^{s_k} convex there when s<0, s_k = s/(1−ks) (= −1/k for s=−∞). Conversely such densities give s-concave
measures. For s<0, −1/s_k = k+α, so in dimension k=d

  f = g^{−(d+α)},  g: ℝ^d → (0,∞] convex.  (0.1)

For x∈E the depth of x is the same computed in E or in ℝ^d. So we may always replace ℝ^d by E. If k=0, Π(P)=1. We say P is
*full-dimensional* if E=ℝ^d.

**Lemma 0 (Grünbaum's inequality, log-concave case).** Let Q be a probability measure on ℝ^n with a log-concave density,
and W a non-constant affine function. Then W is Q-integrable and Q(W ≥ E_Q W) ≥ 1/e.

*Proof (known, by Jensen).* Integrable log-concave densities decay exponentially, so W is integrable. By Prékopa, W has a
log-concave density and F(w)=Q(W≥w) is log-concave, so −log F is convex with values in [0,∞]. F(W) is uniform on (0,1), so
E[−log F(W)]=1, and Jensen gives −log F(E W) ≤ 1. ∎

## 1. Proof of Theorem 1

**The lift.** Let P be full-dimensional with density (0.1), 0<α≤1. Put φ(t,y)=exp(−t g(y/t)) for t>0, y∈ℝ^d (φ=0 where
g=∞). The perspective t g(y/t) of a convex function is jointly convex, so φ is log-concave on (0,∞)×ℝ^d. Substituting y=tx,

  ∫∫ t^{α−1} φ(t,y) dy dt = ∫∫ t^{d+α−1} e^{−t g(x)} dt dx = Γ(d+α) ∫ g^{−(d+α)} = Γ(d+α),

and the same computation on subsets shows: if (T,Y) has law P̂ with density t^{α−1}φ(t,y)/Γ(d+α), then X=Y/T has law P.
For a closed halfspace H={x: ⟨x,u⟩ ≥ a}, u≠0, set W(t,y)=⟨y,u⟩−at, a non-constant *linear* function; then

  P(H) = P̂(W ≥ 0).  (1.1)

**The case α=1 (s=−1), which gives (a).** Here P̂ itself has a log-concave density. Let (t₀,y₀) be its mean, t₀>0, and
x₀=y₀/t₀. If H∋x₀, then W(t₀,y₀)=t₀(⟨x₀,u⟩−a) ≥ 0, so P(H)=P̂(W≥0) ≥ P̂(W ≥ E W) ≥ 1/e by Lemma 0. Thus D(x₀;P) ≥ 1/e.
Every s-concave measure with −1 ≤ s ≤ 0 is (−1)-concave, which proves (a).

*Sharpness in (a).* The uniform measure on a d-simplex is log-concave, hence s-concave for all s ≤ 0. The d+1 halfspaces
{β_i ≥ 1/(d+1)} (β_i the barycentric coordinates) cover ℝ^d and each has mass (d/(d+1))^d. So Π ≤ (d/(d+1))^d → 1/e.

**The case 0<α<1.** Put β=1−α∈(0,1) and L(t)=∫φ(t,y)dy, a log-concave function on (0,∞) (Prékopa) with
∫_0^∞ t^{α−1}L(t)dt=Γ(d+α)<∞.

*L is bounded and integrable.* L is finite a.e., hence everywhere by log-concavity (if L(t₁)=∞ at one point, then L=∞ between
t₁ and any point where L>0; L is positive on an interval of positive length). If L were nondecreasing on (0,∞), the integral of t^{α−1}L
would diverge at ∞. So L is strictly decreasing somewhere, and log-concavity makes it decay exponentially at ∞ (or vanish
eventually). A finite concave function on an interval is bounded above near a finite endpoint, so M:=sup L<∞. Hence ∫L<∞.

*Choice of the tilt.* Let Λ(λ)=∫_0^∞ e^{−λt}L(t)dt and N(λ)=λ^βΛ(λ), λ>0. N is positive and differentiable; N(λ) ≤ λ^β∫L → 0
as λ→0, and N(λ) ≤ λ^{β−1}M → 0 as λ→∞. So N has a maximum at some λ>0, where β/λ=−Λ′(λ)/Λ(λ). Fix this λ, and let Q be
the probability measure with density e^{−λt}φ(t,y)/Λ(λ) on (0,∞)×ℝ^d. It is log-concave, and

  τ := E_Q T = β/λ.  (1.2)

*Comparison of P̂ and Q.* The density of P̂ with respect to Q is h(T/τ)/E_Q[h(T/τ)], where, by λ=β/τ,

  h(r)=r^{−β}e^{βr}, r>0.

Since log h(r)=β(r−log r) is convex with minimum at r=1, h is convex and h ≥ h(1)=e^β.

*Claim: E_Q h(T/τ) ≤ Γ(α)α^{−α}.* Let S=T/τ under Q. S>0 has a log-concave density and E S=1. Let 𝓔 be standard exponential.
The survival function G(r)=P(S>r) is log-concave with G(0)=1, so log G(r)+r is concave on [0,∞) and vanishes at 0; hence there
is r₀∈[0,∞] with G(r) ≥ e^{−r} for r<r₀ and G(r) ≤ e^{−r} for r>r₀. As ∫_0^∞G=1=∫_0^∞e^{−r}dr, we get
E(S−x)_+ = ∫_x^∞G ≤ ∫_x^∞e^{−r}dr = E(𝓔−x)_+ for all x ≥ 0 (directly for x ≥ r₀; by passing to ∫_0^x for x<r₀). Since
(x−r)_+=(r−x)_+ + x − r and the means agree, also E(x−S)_+ ≤ E(x−𝓔)_+. Finally h′(1)=0, so for r>0

  h(r)=h(1)+∫_1^∞(r−x)_+h″(x)dx+∫_0^1(x−r)_+h″(x)dx, h″ ≥ 0,

and Tonelli gives E h(S) ≤ E h(𝓔)=∫_0^∞ r^{−β}e^{βr}e^{−r}dr=∫_0^∞ r^{α−1}e^{−αr}dr=Γ(α)α^{−α}.

*Conclusion.* Let (t₀,y₀) be the mean of Q, x₀=y₀/t₀. For a closed halfspace H∋x₀, W(t₀,y₀) ≥ 0 as before, so Lemma 0 gives
Q(W≥0) ≥ 1/e. By (1.1),

  P(H)=P̂(W≥0) ≥ Q(W≥0)·min h / E_Q h(T/τ) ≥ e^{−1}·e^{1−α}·α^α/Γ(α) = α^αe^{−α}/Γ(α)=κ(α).

So D(x₀;P) ≥ κ(α). For α=1 this is the bound already shown. Lastly, Γ(1+α) ≤ 1 for α∈[0,1] and (α/e)^α ≥ 1/e there (the
derivative of α log α−α is log α ≤ 0, so the minimum is at α=1), whence κ(α)=(α/e)^α·α/Γ(1+α) ≥ α/e. ∎

## 2. Points of maximal depth

**Lemma 5.** Let P have a density which is positive on an open convex set U⊂ℝ^d, d ≥ 1, and zero outside. Then Π(P) is attained.
If D(x;P)=Π(P)=:c, there are 1≤k≤d, unit vectors u_0,…,u_k any k of which are linearly independent, and λ_i>0 with
Σλ_iu_i=0 and P(⟨·−x,u_i⟩ ≥ 0)=c for all i.

*Proof (this is a form of the "ray basis theorem" of Donoho–Gasko and Rousseeuw–Ruts).* Hyperplanes are P-null, so
p(x,u)=P(⟨·−x,u⟩≥0) is continuous on ℝ^d×S^{d−1} and D(x)=min_u p(x,u) is continuous; D→0 at infinity, so the maximum is
attained; 0<c≤1/2. Let D(x)=c and 𝒰={u: p(x,u)=c}, compact. Suppose 0∉conv 𝒰. Then there is v with ⟨u,v⟩<0 on 𝒰. For ε>0
let x_ε=x+εv.
 - If ⟨u,v⟩<0, the halfspace {⟨·−x_ε,u⟩≥0} contains {⟨·−x,u⟩≥0} and p(x_ε,u)>c: either p(x,u)=1, and then p(x_ε,u)=1>c; or
   c ≤ p(x,u)<1, both open sides of the hyperplane ⟨·−x,u⟩=0 meet U, so the hyperplane meets the open convex set U, and the
   added slab has positive mass.
 - The set {u: ⟨u,v⟩≥0} is compact and disjoint from 𝒰, so p(x,·)≥c+η on it for some η>0, and p(x_ε,·)>c on it for small ε.

For such an ε, p(x_ε,·)>c on the compact sphere, so D(x_ε)>c, a contradiction. Hence 0∈conv 𝒰. Choose a representation
0=Σ_{i=0}^kλ_iu_i, λ_i>0, u_i∈𝒰, with k minimal; k≥1 as u_i≠0. The space of
linear relations among the u_i is one-dimensional: if (μ_i) were a relation not proportional to (λ_i), subtracting a
multiple of it (or of its negative) from (λ_i) would give a nonnegative nonzero relation with fewer terms. As
all λ_i≠0, any k of the u_i are independent; in particular k≤d. ∎

**Lemma 6.** For P as in Lemma 5 and d ≥ 2, Π(P)>1/(d+1).

*Proof.* Π(P) ≥ 1/(d+1) always. Suppose c=1/(d+1), and take x,u_i,λ_i from Lemma 5; let W_i(z)=λ_i⟨z−x,u_i⟩ and
H_i={W_i≥0}. Since ΣW_i=0, the H_i cover ℝ^d, so 1 ≤ (k+1)c, i.e. k=d, and Σ_iP(H_i)=1. Therefore P(H_i∩H_j)=0 for i≠j, and as
the density is positive on the open set U, U∩{W_i>0, W_j>0}=∅ for i≠j.
For each i, P(H_i)>0 gives p_i∈U with W_i(p_i)>0. For j≠i, W_j(p_i)≤0; and W_j(p_i)=0 is impossible, because u_i,u_j are
linearly independent (d ≥ 2) and a small move of p_i inside U would make W_j>0 while keeping W_i>0. So the matrix
A=(W_j(p_i))_{i,j} has positive diagonal, negative off-diagonal entries and zero row sums. Then I−δA, for small δ>0, is a
stochastic matrix with positive entries; it has a stationary probability vector π with all π_i>0, and πA=0. Thus the point
p=Σπ_ip_i∈U satisfies W_j(p)=0 for all j, and since u_1,…,u_d are independent, p=x. So x∈U, and U contains a ball around x. But
{W_0>0,W_1>0} is a nonempty open cone with apex x, hence it meets this ball: contradiction. ∎

## 3. Proof of Theorem 2

Fix d≥2 and s=−1/α, 0<α<∞. Measures P with affine hull of dimension k<d satisfy Π(P) ≥ 1/(k+1) ≥ 1/d. We show that the
infimum of Π over full-dimensional s-concave measures is attained by such a measure. With Lemma 6 this proves that the infimum
is >1/(d+1). (The minimum over all s-concave measures on ℝ^d is then attained too: it is the smallest of the minima over the
finitely many possible dimensions k of the affine hull; for k=0,1 every such P has Π=1, 1/2 respectively, and for
2≤k≤d the argument applies in dimension k.)

Let P_n be full-dimensional and s-concave with densities g_n^{−(d+α)} and Π(P_n)→inf.

*inf g_n>0.* Take a ball B(z,ρ) on which g_n≤M. If g_n(x)≤θM with 0<θ<1, then on (1−θ)x+θB(z,ρ), a set of volume
θ^d|B(z,ρ)|, g_n ≤ 2θM; so 1=∫g_n^{−(d+α)} ≥ (2M)^{−(d+α)}|B(z,ρ)|θ^{−α}. As α>0, θ is bounded below.

*Normalisation.* Write g_n=m_nG_n with inf G_n=1, and D_n={G_n≤2}. D_n is convex; it has nonempty interior (G_n is continuous
on the open convex set where it is finite, and takes values <2 there), and finite volume since
the density is bounded below on it, so it is bounded. Π is affine invariant, and an affine change of variables only changes the
constant m_n. So by John's theorem we may assume B⊂cl D_n⊂dB, where B is the closed unit ball. Then G_n≤2 on int B.

*Growth.* For all x, G_n(x) ≥ (|x|+d)/(2d). This is trivial for |x|≤d. Let |x|>d; then x∉cl D_n. Let η∈(0,1), and choose x₀∈D_n with
G_n(x₀)≤1+η. Points of [x₀,x] in cl D_n are at distance ≤2d from x₀, so there is p=x₀+θ(x−x₀), θ∈(0,1], with p∉D_n,
|p−x₀|≤2d+η. By convexity 2<G_n(p)≤(1−θ)G_n(x₀)+θG_n(x), so G_n(x) ≥ G_n(x₀)+(2−G_n(x₀))/θ ≥ 1+(1−η)|x−x₀|/(2d+η)
≥ 1+(1−η)(|x|−d)/(2d+η). Let η→0.

*Convergence.* For rational r>1 let K_{n,r}=cl{G_n≤r}, a nonempty compact convex set in the ball of radius 2dr. By Blaschke's
theorem and a diagonal argument we may assume that K_{n,r}→K_r in the Hausdorff metric for every rational r>1. The K_r increase
with r, and (1−θ)K_r+θK_{r′}⊂K_{(1−θ)r+θr′} for rational θ∈[0,1]. Put G(x)=inf{r: x∈K_r} (inf ∅=∞). G has closed convex sublevel sets
⋂_{r>ρ}K_r, so it is lower semicontinuous; the inclusion gives the convexity inequality for rational θ, and lower
semicontinuity extends it to all θ. So G is convex, G≥1, and G≤2 on B. The set 𝒩=⋃_r∂K_r is Lebesgue null (boundaries of convex
sets are null). If x∉𝒩, then G_n(x)→G(x): if x∈int K_r then x∈int K_{n,r}⊂{G_n≤r} for large n, and if x∉K_r then G_n(x)>r for
large n.
By the growth bound, G_n^{−(d+α)} ≤ min(1,(2d/(|x|+d))^{d+α}), which is integrable because α>0. So G_n^{−(d+α)}→G^{−(d+α)} in
L¹. The limit has integral ≥2^{−(d+α)}|B|>0, and therefore the normalised densities converge in L¹ to a density c·G^{−(d+α)}. It defines
a full-dimensional s-concave probability measure P by (0.1). As |Π(P)−Π(P_n)| ≤ sup_H|P(H)−P_n(H)| → 0,
Π(P) is the infimum. ∎

## 4. Proof of Theorem 3

For d=1 every P has Π(P)≥1/2 (a median), with equality for measures with a density. Let d≥2. Since Π≥1/(d+1) always, we have
to construct examples. That the infimum is not attained follows from Lemma 6 (dimension of the affine hull equal to d) and from
Π≥1/d (smaller dimension).

**Data.** Let Δ={θ∈ℝ^d: θ_i≥0, Σθ_i=1} with (d−1)-dimensional Lebesgue measure dθ. Fix A>0 and set for θ∈Δ

  f_j(θ)=jA+Aθ_j (1≤j≤d), f_{d+1}=f_{d+2}=f_d, b=(d+1)A.

These are affine, 0≤f_j≤b, and f_{j+1}−f_j=A(1+θ_{j+1}−θ_j)≥0 for j<d, so f_1≤f_2≤…≤f_{d+2}. Let ℓ_j=∫_Δe^{f_j}. For N>0 let t_1=0, t_2=1,
log(t_{j+1}/t_j)=N/ℓ_j (2≤j≤d+1), and log(1/ε)=N/ℓ_1. On [0,t_{d+2}]×Δ let F be the smallest concave function with F(t_j,·)≥f_j for all j:

  F(t,θ)=sup{Σ_kλ_kf_k(θ^k): λ_k≥0, Σλ_k=1, Σλ_kt_k=t, Σλ_kθ^k=θ, θ^k∈Δ}.

So F is concave, 0≤F≤b. Put I_1=[ε,t_2], I_j=[t_j,t_{j+1}] for 2≤j≤d+1 ("stages"); together they cover [ε,t_{d+2}].

**Estimate.** For t∈I_j: F(t,·)≥f_j (use slices j and j+1 at the same θ, and f_{j+1}≥f_j). If moreover t≤δt_{j+1}, 0<δ<1, then
F(t,·)≤f_j+δb. Indeed, in any admissible representation σ=Σ_{k>j}λ_k satisfies σt_{j+1}≤t, so σ≤δ; since f_k≤f_j for k≤j, and
f_k≤f_j+b for k>j, and f_j is affine, Σλ_kf_k(θ^k) ≤ Σλ_kf_j(θ^k)+σb ≤ f_j(θ)+δb.

**The measure.** For x∈ℝ^d with x_i≥0 let r=Σx_i, and for α≥0 let P_α be the probability measure with density

  c_α r^{−(d+α)}exp F(1/r,x/r) on {x_i≥0, 1/t_{d+2}≤r≤1/ε}, and 0 elsewhere.

It is (−1/α)-concave ((−∞)-concave for α=0): the density is a constant times g^{−(d+α)} with g(x)=r·E(1/r,x/r), E=exp(−F/(d+α)); E is
convex on the convex set [ε,t_{d+2}]×Δ as the exponential of a convex function; its perspective (r,z)↦r·E(z/r) is convex, and g is that function composed with the affine map x↦(r(x),(1,x)), hence convex on its domain, which is convex. (Changing g on the boundary is irrelevant.)
In the coordinates t=1/r, θ=x/r we have dx=const·r^{d−1}dr dθ, so the
law of (t,θ) under P_α has density proportional to t^{α−1}e^{F(t,θ)} on [ε,t_{d+2}]×Δ.

**Masses for α=0.** Let M_j=∫_{I_j}∫_Δe^Fdθ dt/t. By the estimate, and since each I_j has logarithmic length N/ℓ_j,

  N ≤ M_j ≤ e^{δb}N+log(1/δ)e^b|Δ|.

Let N→∞ and then δ→0: M_j/N→1 for each j=1,…,d+1. So for fixed A each stage has P_0-mass → 1/(d+1) as N→∞. In the same way, for i≤d and j≠i, the
part of stage i where θ_j>1/(2d) has mass at most (e^{δb}Na_A+log(1/δ)e^b|Δ|)/((d+1)N), with
a_A=∫_{θ_j>1/(2d)}e^{Aθ_i}dθ/∫_Δe^{Aθ_i}dθ (independent of i≠j by symmetry). Here θ_i≤1−1/(2d) on the first set, so a_A→0 as A→∞.

**The covering.** Let R=1/t_{d+1}, r(x)=Σx_i for all x∈ℝ^d, and

  H_0={r≤R}, H_j={x_j≥(r+R)/(2d)}, 1≤j≤d.

These closed halfspaces cover ℝ^d: if x∉H_j for all j≥1, then summing gives r<(r+R)/2, so r<R. Up to null sets:
 - H_0 is the stage d+1 (t≥t_{d+1}), of mass →1/(d+1).
 - H_j∩(stage i) for i≤d, i≠j: here r≥R, so x_j≥(r+R)/(2d) implies θ_j>1/(2d); the limsup of the mass is ≤a_A/(d+1) as N→∞.
 - H_j∩(stage d+1): x_j≤r, so x_j≥(r+R)/(2d) forces r>R/(2d), i.e. t<2d·t_{d+1}; the mass is at most
   log(2d)e^b|Δ|/((d+1)N) → 0.
 - H_j∩(stage j) has mass at most that of the stage, →1/(d+1).

So limsup_{N→∞}max_jP_0(H_j) ≤ (1+(d−1)a_A)/(d+1), which tends to 1/(d+1) as A→∞. Every x lies in some H_j, so Π(P_0)≤max_jP_0(H_j). Hence
inf Π=1/(d+1) for s=−∞.

**s→−∞.** Given η>0 fix A,N with Π(P_0)<1/(d+1)+η. As α→0, t^{α−1}e^F→t^{−1}e^F uniformly on the compact set
[ε,t_{d+2}]×Δ, so P_α→P_0 in total variation and Π(P_α)→Π(P_0). P_α is (−1/α)-concave, and m_d(s) is monotone in s, so
limsup_{s→−∞}m_d(s)≤1/(d+1)+η. Finally inf_dm_d(s)≤m_{d}(s)→1/(d+1) for each fixed d, so inf_dm_d(s)→0. ∎

## 5. Proof of Corollary 4

Let c_s=(1+s)^{−1/s} (s≠0), c_0=1/e; c_s<1. *Case −1<s<0.* log(1+s)<s<0, so log c_s=log(1+s)/|s|<−1, and c_s<1/e≤Π(P) by
Theorem 1(a). No equality.

*Case 0≤s≤1.* Suppose P is s-concave with Π(P)=c_s. P is not a Dirac mass (Π=1). Restrict to the affine hull, of dimension d≥1; then
s≤1/d. The mean μ exists. For a unit vector u let W=⟨X−μ,u⟩ and F(w)=P(W≥w), ψ=F^s if s>0 and ψ=log F if s=0. ψ is concave on
{F>0} by s-concavity, F(W) is uniform on (0,1), and Jensen's inequality ψ(0)≥Eψ(W) (=1/(1+s), resp. −1) gives F(0)≥c_s. (This is the known proof of
part (iii).) So D(μ)≥c_s=Π(P), and μ has maximal depth. Take k≤d, u_i, λ_i from Lemma 5 at x=μ and let W_i, F_i correspond to u_i. Then
F_i(0)=c_s: equality in Jensen. W_i has a density which is positive exactly (a.e.) on an open interval (−a_i,b_i)∋0. If l is
the affine function supporting ψ_i at 0, then l≥ψ_i and E(l−ψ_i)(W_i)=0, so ψ_i=l on (−a_i,b_i).

 - s=0: log F_i is affine and non-constant on (−a_i,b_i), with limits 0 at −a_i and −∞ at b_i. So a_i<∞ and b_i=∞. But
   Σλ_iW_i=0 and W_j≥−a_j bound W_i above, a contradiction. So there is no equality for s=0.
 - 0<s≤1: F_i^s is affine from 1 to 0, so a_i,b_i<∞ and Z_i=(W_i+a_i)/(a_i+b_i) satisfies P(Z_i≥z)=(1−z)^{1/s} on [0,1];
   E Z_i=s/(1+s). Let ω_i=λ_i(a_i+b_i)/Σ_jλ_j(a_j+b_j). As ΣλW=0, ΣωZ is a.s. constant, equal to its mean s/(1+s). Since Z_j≥0
   and ess sup Z_i=1, ω_i≤s/(1+s). Summing, 1≤(k+1)s/(1+s), i.e. k≥1/s≥d≥k. So s=1/d.

Conversely, for s=1/m the uniform measure on an m-simplex is 1/m-concave (Brunn–Minkowski), and by the covering in Section 1 Π≤(m/(m+1))^m=c_{1/m}; by
part (iii) there is equality. ∎

## Checks (floating point, not part of the proof)

* `check_lower_bound.py`: random search with hill climbing over two-dimensional marginals of the lift, comparing the halfspace mass at x₀ with κ(α). Smallest values found for α=0.2, 0.5, 0.8, 1: 0.214, 0.314, 0.351,
  0.366, against κ = 0.129, 0.242, 0.323, 0.368. The last value is below 1/e by 0.0015: this is grid
  error (with the grid refined from 260 to 520 points per axis the same search gives 0.3676 against 0.3679).
* `staged_example.py`: the example of Section 4 for d=2; P(H_0),P(H_1),P(H_2)=0.3333, 0.3333, 0.3334 for A=40, N=4000.
* `cone_measure.py`: the Lomax cone measure on the orthant (law of independent exponentials divided by an independent Gamma(α)). A
  covering shows Π ≤ values between 0.5 and 0.37 (limit d→∞: 0.462 for α=1/2, 0.446 for α=1). For α=1 this is above the sharp
  dimension-free constant 1/e, and for small α it is near 1/2, so this natural candidate is not extremal.

## Credits

The problems, and the known bounds (i)–(iii), are from the survey (Neumann, Grünbaum, Hammer, Caplin–Nalebuff, Bobkov). Theorem 1 combines
known tools: Borell's characterisation, Prékopa's theorem, the representation of g^{−β} as a mixture of e^{−tg} with the
perspective function (familiar from work on convex measures), Grünbaum's inequality for log-concave measures with its proof by Jensen's
inequality (this proof also appears in Fradelizi–Langharst–Liu–Marín Sola–Tang, arXiv:2507.06759, who characterise equality for a single hyperplane through the
barycenter and show that the barycenter inequality fails for s≤−1), and the comparison of log-concave with exponential variables in the convex order. Lemma 5
is a form of the ray basis theorem (Donoho–Gasko; Rousseeuw–Ruts; see also Laketa–Pokorný–Nagy).

## Remarks added after the review

An independent AI referee found **all five claims correct, with no error and no gap**
([report](../nsw-depth-review/REPORT.md)); one credit was missing. This is not human peer review.

1. **Credit to add.** S. Myroshnychenko, D. Ryabogin, K. Tatarko and V. Yaskin, *The spherical Grünbaum inequality*
   (arXiv:2607.16924, July 2026): after gnomonic projection it is a special case of s = −1, at the same point x₀ and
   with the better constant (d/(d+1))^d. It does not cover general g, or s < −1.
2. **A shorter proof and a better constant for claim 1 (the referee's; optional).** Applying the classical Grünbaum
   inequality to the convex body {t·g(y/t) ≤ 1} in ℝ^{d+1} gives Π ≥ ((d+1)/(d+2))^{d+1} > 1/e, and this constant is
   sharp at x₀. So claim 1 is only a few lines from a classical theorem; its novelty is the weakest part of the
   overall claim.
3. **A complement to Problem 1 (the referee's; optional).** For 0 < s < 1 with 1/s not an integer, the infimum of Π
   is strictly above the survey's bound (iii); so that bound is the true infimum only for s = 0 and s = 1/m.
4. **Readings.** "Best dimension-free constant 1/e" is justified because uniform measures on simplices are s-concave
   for every s ≤ 1/d, so no limit argument is needed. Claim 5 is correct under the usual convention P(A)P(B) > 0,
   which the text states. The survey does not define "non-trivial"; the text covers both readings. Bound (iii) of
   the survey matches the Caplin–Nalebuff formula with s = ρ/(1+nρ) and is a bound at the mean.
5. **Numerics by the referee** (own code, floating point). d = 1, 2, 3 with α = 1, 0.5, 0.2: every depth found at x₀
   was above the claimed bound; for s = −1 the minima were 4/9 (d = 1) and 27/64 (d = 2), matching the improved
   constant of item 2. Staged example: largest covering-halfspace mass 0.3334 for d = 2 and 0.2501 for d = 3. Early
   runs gave false alarms from grid and rounding errors, traced and fixed, as described in the report. The
   coordinating session reran the three scripts above and two of the referee's three (the third reached its time
   limit).
6. **Novelty.** No solution of either problem and no precursor of claims 2–4 was found. arXiv:2507.06759 has
   barycentre bounds only. Say "not found", not "new", until someone reads S. Bobkov's 2010 paper on convex bodies
   associated to convex measures (the construction behind item 2), which could not be opened, and Nagy's 2025 review.
   The Caplin–Nalebuff paper was compared only through the survey. Claims 3 and 5 were checked by reading only.
