# Floating bodies of all centrally symmetric s-concave measures exist

**Verdict: Problem 7 answered affirmatively, for every s ∈ [−∞, 1] and every dimension d ≥ 1.**
AI-generated research draft; not peer reviewed.

**Source question.** S. Nagy, C. Schütt, E. Werner, *Halfspace depth and floating body*, Statistics Surveys 13 (2019), [arXiv:1809.10925, p. 38](https://arxiv.org/pdf/1809.10925#page=38): "Problem 7. Do the floating bodies of all centrally symmetric s-concave measures with full-dimensional support exist?" The survey credits the range s ≥ −1 to Bobkov (its Theorem 30) and reports from Bobkov that "it is not known whether the restriction s ≥ −1 can be dropped". Verbatim definitions are in STATUS.md.

## Theorem

Let P be a Borel probability measure on ℝ^d with P(A) = P(−A), s-concave for some s ∈ [−∞, 1], whose support is not contained in a hyperplane. For u ∈ ℝ^d∖{0} and δ ∈ (0,1/2] let q_δ(u) be the number with P{x : u·x > q_δ(u)} = δ (it exists and is unique, Step 1), and put q_δ(0) = 0. Then **q_δ is a convex function on ℝ^d**. Consequently

  K_δ = {x : u·x ≤ q_δ(u) for all u}

is a nonempty compact convex set with support function q_δ, and every supporting hyperplane of K_δ cuts off mass exactly δ. That is, the (Dupin) floating body P_[δ] exists for every δ ∈ (0,1/2]. It has nonempty interior for δ < 1/2, and P_[1/2] = {0}.

By the survey's Theorem 34, condition (FB1) there holds for all these measures, so each of them is determined among all Borel probability measures on ℝ^d by its halfspace depth.

The proof treats all s at once and does not use the known case s ≥ −1. The one analytic point is the inequality Φ ≥ 0 of Step 5.

## Step 1. Reduction to the plane

*Weakest hypothesis.* A mean M_s(P(A),P(B)) is at least min(P(A),P(B)), so an s-concave P is −∞-concave:
P(λA+(1−λ)B) ≥ min(P(A),P(B)). We use only this.

*Consequence implies existence.* If q_δ is convex, positively homogeneous and finite, it is the support function of K_δ, which is therefore nonempty and compact. The supporting hyperplane of K_δ with outer normal u is {u·x = q_δ(u)}, which cuts off mass δ. For δ<1/2, q_δ>0 off the origin (below), so 0 is interior; for δ=1/2, q_δ=0.

*Case d = 1* is trivial once the quantiles are unique: q_δ(u) = |u| q_δ(1) by symmetry.

*Case d ≥ 2.* Convexity of q_δ need only be checked on each two-dimensional subspace span(u,w). Put Tx = (u·x, w·x) ∈ ℝ², and let Q be the law of T under P. Then q_δ^P(αu+βw) = q_δ^Q(α,β). The measure Q is symmetric. It is −∞-concave, because T^{-1}(λA+(1−λ)B) ⊇ λT^{-1}A+(1−λ)T^{-1}B. It is not concentrated on a line ℓ, since otherwise P would be concentrated on the hyperplane or smaller subspace T^{-1}ℓ, a closed set that would contain supp P.

By Borell's theorem (in the form quoted in the survey, with d = 2 and s = −∞, i.e. density exponent −1/2), Q has a density f that vanishes outside an open convex set U and equals **f = g^{−2} on U with g : U → (0,∞) convex**. Since cl U = supp Q is symmetric, U = −U; g is continuous and even a.e., hence even.

*Unique quantiles.* For ω ≠ 0, the line {ω·x = t} meets U exactly when |t| < sup_U ω·x, and f>0 on the open set U. So t ↦ Q{ω·x>t} is continuous and strictly decreasing on that interval and runs from 1 to 0. Hence q_δ(ω) is well defined for δ ∈ (0,1). It is 0 for δ=1/2 and positive for δ<1/2. The same holds for P if d = 1, whose law is by Borell's theorem absolutely continuous with positive density on an open interval, and for any density g^{−β} below.

So it suffices to prove:

**Proposition 1.** Let f = g^{−2} on U and 0 off U be a probability density on ℝ², U open convex symmetric, g : U → (0,∞) convex and even. Then q_δ is convex for every δ ∈ (0,1/2).

(For δ=1/2, q_δ = 0.) We set g = +∞ off U.

## Step 2. Reduction to smooth densities g^{−β}, β > 2

**Linear growth.** There is c>0 with g(x) ≥ c(1+|x|) on ℝ². Indeed g(0) = min g > 0 by evenness and convexity. The convex symmetric set S={g ≤ 2g(0)} contains a neighbourhood of 0, because g is continuous at 0 ∈ U. It has finite area because f ≥ (2g(0))^{−2} on S. A convex set with nonempty interior and finite area is bounded, so S ⊂ {|x|<R} for some R. If |x| ≥ R, x ∈ U, then with y = Rx/|x| we get 2g(0) ≤ g(y) ≤ (1−R/|x|)g(0) + (R/|x|)g(x), so g(x) ≥ g(0)(1+|x|/R). For |x|<R, g ≥ g(0). The claim follows.

**Continuity of quantiles.** If probability densities f_n → F in L¹(ℝ²), all symmetric with unique quantiles as in Step 1, then q_δ^{f_n}(u) → q_δ^F(u) for each u. This holds because for ε>0 the F-masses of {u·x>q±ε} lie strictly on either side of δ, and so do the f_n-masses for large n. Pointwise limits of convex functions are convex. So convexity of q_δ passes to L¹ limits, and normalising constants converge too, so they may be ignored.

(a) *From β=2 to β>2.* For β ∈ (2,3], g^{−β} ≤ g(0)^{2−β} g^{−2}, so g^{−β} → g^{−2} in L¹ as β ↓ 2 by dominated convergence. It suffices to treat g^{−β} with β>2.

(b) *Smoothing.* Fix β>2. Let g_n(x) = inf_{y∈U} (g(y)+n|x−y|). This is finite, convex, even and n-Lipschitz. For n ≥ c, g_n(x) ≥ inf_y [c(1+|y|)+c|x−y|] ≥ c(1+|x|). If x ∈ U and ξ is a subgradient of g at x, then g_n(x)=g(x) as soon as n ≥ |ξ|. If x ∉ cl U, then g_n(x) ≥ n·dist(x,U) → ∞. Let η_n be an even C^∞ mollifier supported in the disc of radius n^{−2}, and put
 H_n = g_n*η_n + |x|²/n.
By Jensen and evenness g_n ≤ g_n*η_n ≤ g_n + 1/n. Hence H_n → g off the null set ∂U, and H_n^{−β} ≤ c^{−β}(1+|x|)^{−β}, which is integrable since β>2. So H_n^{−β} → g^{−β} in L¹. Each H=H_n is C^∞, even, convex, and for suitable constants 0<c₁<C₁
 c₁(1+|x|²) ≤ H(x) ≤ C₁(1+|x|²), |∇H(x)| ≤ C₁(1+|x|). (1)

So Proposition 1 follows from:

**Proposition 2.** Let β>2, let H be C^∞, even and convex on ℝ² with (1), and let f=H^{−β} (total mass normalised to 1 by scaling H). Then q_δ is convex for δ ∈ (0,1/2).

By (1), f=O((1+|x|)^{−2β}) and |∇f| = O((1+|x|)^{−2β−1}). All integrals below converge absolutely and locally uniformly for this reason and 2β>4.

## Step 3. A formula for q+q″

Write ω=ω(φ)=(cos φ, sin φ), ω^⊥=(−sin φ, cos φ), q(φ)=q_δ(ω(φ))>0, and
ρ(φ,t)=∫_ℝ f(tω+rω^⊥)dr >0, M(φ,t)=∫_ℝ r f(tω+rω^⊥)dr. Both are C¹, by differentiating under the integral with the bounds just stated. Let N(φ,t)=∫_t^∞ρ(φ,τ)dτ be the mass of {ω·x>t}. Clearly ∂_tN=−ρ. Since ω′=ω^⊥ and (ω^⊥)′=−ω,

 ∂_φρ(φ,τ) = ∫ ∇f·(τω^⊥−rω) dr = −∂_τM(φ,τ),

because ∇f·ω^⊥=∂_r[f(τω+rω^⊥)] integrates to 0. As M(φ,τ)→0 for τ→∞, ∂_φN = M(φ,t). So N is C², and by the implicit function theorem (∂_tN<0) q is C². Differentiating N(φ,q(φ))=δ gives M = q′ρ, that is

 ∫ (r−q′) f(qω+rω^⊥) dr = 0. (2)

(The envelope point qω+q′ω^⊥ is the centroid of the chord.) Differentiate (2) in φ. The point qω+rω^⊥ has derivative q′ω+qω^⊥−rω, so

 −q″ρ + ∫ (r−q′)[ q ∂_rf − (r−q′) ∂_ωf ] dr = 0, where ∂_ωf=∇f·ω.

Integrating ∂_rf by parts gives −qρ, and ∂_ωf=−βH^{−β−1}∂_ωH, so

 **(q+q″) ρ = β ∫ (r−q′)² H^{−β−1} ∂_ωH (qω+rω^⊥) dr.** (3)

The homogeneous extension of q has, away from 0, Hessian with eigenvalues 0 and (q+q″)/|x|. It is therefore convex on ℝ² if and only if q+q″ ≥ 0 for all φ. (A segment through 0 is a limit of segments avoiding 0.) So we must show that the integral in (3) is ≥ 0.

## Step 4. Use of convexity and symmetry

Fix φ. Let X_s = qω+(q′+s)ω^⊥ and **a(s)=H(X_s)**, s∈ℝ. Then a is C^∞, convex, positive, and (2) says

 ∫_ℝ s a(s)^{−β} ds = 0. (4)

By evenness H(−X_{s′})=a(s′). The tangent inequality for H at X_s, evaluated at −X_{s′} = −qω−(q′+s′)ω^⊥, reads
a(s′) ≥ a(s) − 2q ∂_ωH(X_s) − (2q′+s+s′)a′(s), i.e.

 2q ∂_ωH(X_s) ≥ a(s) − a(s′) − (2q′+s+s′) a′(s) for all s, s′ ∈ ℝ. (5)

*Choice of s′ (transport).* For r,t ≥ 0 put b(t)=a(−t) and
m(r)=∫_0^r τa(τ)^{−β}dτ, m̃(t)=∫_0^t τb(τ)^{−β}dτ.
By (4) both increase from 0 to the same finite limit M₀. So m(r)=m̃(t) defines a bijection r↔t of (0,∞), smooth in both directions. For s=r>0 use (5) with s′=−t; for s=−t<0 use (5) with s′=r. The term with 2q′ contributes nothing after integration, because
∫ s²a^{−β−1}a′ds = −β^{−1}∫ s²(a^{−β})′ds = (2/β)∫ s a^{−β}ds = 0 (boundary terms are O(|s|^{2−2β})). With b′(t)=−a′(−t) we obtain

 2q ∫ s²a^{−β−1}∂_ωH(X_s)ds ≥ J, where

 J = ∫_0^∞ r²a(r)^{−β−1}[a−b−(r−t)a′(r)]dr + ∫_0^∞ t²b(t)^{−β−1}[b−a+(r−t)b′(t)]dt, (6)

with a=a(r), b=b(t) at matched points. (Convergence: from (1), a(r) and b(t) are bounded above and below by multiples of 1+r² and 1+t². So M₀−m is comparable to r^{2−2β} and to t^{2−2β} for large r, and r/t stays between positive constants as r→∞. As r→0, r/t→1. Thus the brackets are O(1+r²), and the integrands are O(r²(1+r²)^{−β}).)

Since q>0, it remains to prove **J ≥ 0**.

## Step 5. J ≥ 0

Use m∈(0,M₀) as the variable; a dot is d/dm. Then dm = r a^{−β}dr = t b^{−β}dt, so ṙ=a^β/r, ṫ=b^β/t, and

 J=∫_0^{M₀} { (r/a)[a−b−(r−t)a′] + (t/b)[b−a+(r−t)b′] } dm. (7)

Let E(m)=(r−t)(r²a^{−β}−t²b^{−β}) and κ=b/a>0. We have

 d/dm (r²a^{−β}) = 2 − β r a′/a, d/dm (t²b^{−β}) = 2 − β t b′/b,

so the constants 2 cancel in the difference, and

 Ė = (ṙ−ṫ)(r²a^{−β}−t²b^{−β}) − β(r−t)(ra′/a − tb′/b),

 (ṙ−ṫ)(r²a^{−β}−t²b^{−β}) = r + t − (t²/r)κ^{−β} − (r²/t)κ^{β}.

Also β[(r/a)(a−b)+(t/b)(b−a)] = β[r+t−rκ−t/κ]. Hence β times the integrand of (7) equals Ė + Φ with

 **Φ = (β−1)(r+t) − β(rκ + t/κ) + (r²/t)κ^{β} + (t²/r)κ^{−β}.** (8)

*Boundary terms.* As m→0, r,t→0 and E→0. As m→M₀, r and t tend to infinity and are comparable, so E=O(r·r^{2−2β})=O(r^{3−2β})→0, since β>2. Therefore βJ=∫_0^{M₀}Φ dm.

*Φ ≥ 0.* Put θ=1/(β−1). **Since β>2, 0<θ<1.** Weighted arithmetic–geometric means with weights 1/β and (β−1)/β give

 β rκ ≤ (r²/t)κ^{β} + (β−1) r^{1−θ}t^{θ}, β t/κ ≤ (t²/r)κ^{−β} + (β−1) t^{1−θ}r^{θ}.

For the first, the weighted geometric mean of the two quantities is r^{2/β}t^{−1/β}κ · r^{(β−2)/β}t^{1/β} = rκ, because (1−θ)(β−1)=β−2 and θ(β−1)=1. The second is the same with r↔t and κ↔1/κ. Adding,

 Φ ≥ (β−1)[r + t − r^{1−θ}t^{θ} − t^{1−θ}r^{θ}] = (β−1)(r^{θ}−t^{θ})(r^{1−θ}−t^{1−θ}) ≥ 0,

because both exponents are positive, so the two factors have the same sign. Hence J ≥ 0, q+q″ ≥ 0, and Propositions 2 and 1 and the Theorem are proved. ∎

## Remarks

1. *Where β>2 enters.* For −∞<s<0 a planar s-concave density is g^{−β} with β=2+1/|s| (Borell). So s ≥ −1 is β ≥ 3 and the previously open range −∞<s<−1 is 2<β<3. For these s the approximation 2(a) is unnecessary: start from f=g^{−β} with this β. The factor 1−θ=(β−2)/(β−1) is positive for all β>2 and vanishes at β=2. No special role is played by β=3.
2. *Why the suggested counterexamples fail.* For s<−1 the measure can lack a first moment. The proof uses only first moments along chords, i.e. centroids of f restricted to a line, and these are finite for every β>2.
3. *Consistency check (not used).* Applying the theorem to (1+N)^{−β} with N a planar norm with unit ball K, and letting δ→0, gives convexity of u ↦ (∫_K|u·x|^p dx)^{1/p} with p=β−2. For 0<p<1 this agrees with G. Berck's theorem on L_p-intersection bodies (Adv. Math. 222 (2009)).

## Not claimed

Nothing is claimed about non-symmetric measures, about measures supported in a hyperplane, about strict convexity or smoothness of P_[δ], or about densities that are only quasi-concave (Problem 8). (There "−∞-concave measure" is stronger: it forces f^{−1/d} to be convex.) Priority is claimed only relative to the search recorded in STATUS.md. Bobkov's 2010 paper could not be opened; its content is quoted from the survey only.

## Credits

Question: Nagy–Schütt–Werner, after S. G. Bobkov, *Convex bodies and norms associated to convex measures*, PTRF 147 (2010), who has the case s ≥ −1. The convex-body case is due to M. Meyer and S. Reisner (Geom. Dedicata 39 (1991)). The concavity characterisation is C. Borell's. That the envelope point is the centroid of the section is Dupin's observation. Matching the two half-chords by mass transport is the classical device from proofs of Busemann's theorem and its extensions (Busemann, Ball).

## Numerical checks (illustration only)

`python3 verify.py` (numpy, scipy; about 90 s, floating point) checks: (A) Φ≥0 at 2·10⁶ random points; (B) βJ=∫Φdm+boundary term for a non-even a and β=2.1, 2.5, 2.9; (C) nonnegativity of the optimal bound (5), integrated, for 7500 random piecewise-linear a with β between 2.02 and 3.5; (D) q+q″ ≥ 0 for quantile functions computed directly from halfplane masses of (1+N)^{−β}, for N with a square, a 1:5 rectangle and a hexagon as unit ball, β=2.05, 2.3, 2.7 and δ=.45, .25, .05, .001, without using any formula of the proof; (E) a negative control: with a nonconvex star-shaped N the same code finds q+q″<0. Output is in `verify.out`.

## Remarks added after the review

An independent AI referee rederived every step and found **no mathematical gap**
([report](../nsw7-review/REPORT.md)). This is not human peer review. The coordinating session had also rederived
Steps 1–5 by hand before the referee reported, and found no error.

1. **Repairs to the wording (none affects the argument; not carried out in the text above).**
   - *δ = 1/2.* The survey's class K^d requires non-empty interior, so P_[1/2] = {0} is degenerate. For δ = 1/2 we
     use, as the survey's Theorem 30 does, the degenerate body {0}. For δ < 1/2 the body has 0 in its interior.
   - *Borell at s = −∞.* Read literally, the survey's density display gives only quasi-concavity at s = −∞. Cite
     Borell directly: a −∞-concave probability measure on ℝ^d not carried by a hyperplane is absolutely continuous
     with density g^{−d}, g convex on an open convex set. (Given absolute continuity, the report gives a short proof
     of the density statement by comparing small balls of equal mass.)
   - *Where β > 2 is used.* After smoothing, the integrals and the boundary term need only β > 3/2. β > 2 enters in
     exactly two places: the domination by (1 + |x|)^{−β} in Step 2(b), and θ = 1/(β − 1) < 1 in Step 5.
2. **Sharpness of the method.** The lower bound for Φ in Step 5 is its exact minimum over κ; it is ≥ 0 for β ≥ 2 and
   negative for β < 2, so the argument covers exactly the planar convex measures.
3. **Why s = −1 was a barrier (the referee's inference, not checked in Bobkov's paper).** The natural older tool, a
   Ball/Bobkov-type function with p = 2, needs β ≥ 3, i.e. s ≥ −1; the referee's search found it non-convex at
   β = 2.1, 2.5, 2.9 and found no failure at 3.0 or 3.3. The proof above never uses that function.
4. **The referee's numerics (floating point; support, not proof).** A convexity test on quantiles computed from
   half-plane masses, 81 cases with β from 2.05 to 2.8 and δ from 0.49 down to 10⁻⁴: worst value −9.5·10⁻¹²
   (rounding level). An adversarial search over polygonal gauges for β from 2.001 to 3.5: no violation; all 21
   minimisers are ≥ 0 when recomputed with 30-digit arithmetic. A non-symmetric triangle control fails clearly
   (−1.87), as it should. The corner β = 2.02, δ = 10⁻⁴ overflows double precision and has no numerical check. The
   coordinating session reran the referee's third script (formula (3) against half-plane masses, the bound of
   Step 4 and the identity of Step 5 on smooth examples).
5. **Weakest point.** Steps 4–5 (the pairing of the two half-chords and Φ ≥ 0): nothing wrong was found, but all
   the novelty is there and a specialist should read those two pages before any announcement.
6. **Priority is not established.** Bobkov's 2010 paper was not reachable (HTTP 503); its Section 6 should be read
   before any novelty claim. Nagy's 2025 review *Halfspace depth* was not read in full. Works citing the survey (64)
   and Bobkov's paper (46) were screened by title only.

## Remark added on 25 December 2026

S. Bobkov's 2010 paper (Section 6) has now been read by the referee of [floatsmooth](../floatsmooth/PROOF.md):
Theorem 6.1 there proves existence only for κ ≥ −1, and the paper says "We do not know whether any restriction on κ
may be removed." So the range s < −1 treated above is what that paper leaves open. This removes the caveat about
that paper; no systematic search for later papers covering s < −1 was made.
