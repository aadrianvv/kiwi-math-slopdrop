# The span set of linear Brownian motion on [0,1] has infinitely many components

*AI-generated research draft. It has not been peer reviewed.*

**Source questions.** S. N. Evans, J. Pitman, W. Tang, *The spans in Brownian motion*, Ann. Inst. H. Poincaré Probab. Statist. 53 (2017), 1108–1135
([arXiv:1506.02021](https://arxiv.org/abs/1506.02021)). With Span = {t − s : 0 ≤ s ≤ t ≤ 1, B_s = B_t} for linear Brownian motion B:

> Open problem 3.8 (2): Is the random set Span_{[0,1]}(1) a disjoint union of finitely many closed intervals almost surely?
>
> Open problem 3.10 (1): Is the random set [0,1] \ Span_{[0,1]}(1) a disjoint union of finitely many open intervals almost surely or infinitely many open intervals almost surely?

**Verdict: SOLVED.** 3.8(2): no. 3.10(1): infinitely many, almost surely.

**Theorem.** Let H = max Span. Almost surely 0 < H < 1, and for every δ > 0 the interval (H−δ,H) meets both Span and its complement. In particular Span and [0,1] \ Span
both have infinitely many connected components almost surely.

**Not claimed.** Nothing about 3.9, 3.10(2),(3) or the size of the gaps. 3.8(1) (closure of the interior) is treated in an earlier note of this repository and is not used.

**Idea.** All lags h > H are gaps. At h = H the path t ↦ B_{t+H} touches t ↦ B_t from above, at one point. Near that point the statement "all larger lags are gaps" splits into two
independent copies of "one Brownian motion stays above the running maximum of another one", a planar reflected Brownian motion with exponent 3/2. The expected number of
ε-cells where this happens is O(1). At each scale there is in addition a conditional probability bounded below to have a gap at a slightly smaller lag. So the
expected number of cells without such gaps is o(1).

## 0. Notation and deterministic facts

f_h(a) = B_{a+h} − B_a for 0 ≤ a ≤ 1−h. h ∈ Span iff f_h has a zero. Span is closed. 1 ∉ Span since B_1 ≠ 0, and Span contains positive lags since zeros of B accumulate at 0. So 0 < H < 1 a.s.
By the symmetry B → −B it is enough to work on {B_1 > 0}. There f_h > 0 on [0,1−h] for every h ∈ (H,1] (the sign of f_h(0) is constant on (H,1] by continuity),
hence f_H ≥ 0, and f_H has a zero.

If the theorem's second statement holds, then Span ∩ (H−δ,H) ≠ ∅ and (H−δ,H) \ Span ≠ ∅ for all δ, which is impossible if Span is a finite union of closed intervals (points allowed), or if its complement
is a finite union of intervals. So only that statement has to be shown.

## 1. Three facts from absolute continuity

**(1a) f_H has only one zero, a.s. on {B_1>0}.** Suppose a₁ < a₂ are zeros. There are rationals p₁ < a₁ < p₁′ < c < p₂ < a₂ < p₂′ and h₀ < H with p₁ + h₀ ≥ c. Fix these rationals. Let ψ be 0 on
[0,p₁′], 1 on [c,1] and linear between. The law of B+ξψ, with ξ standard normal independent of B, is equivalent to that of B (Cameron–Martin and Fubini). So it is enough to show that for
fixed B the event (for the path B+ξψ and these rationals) holds for at most one ξ. For h ≥ h₀ the shift changes f_h by the constant ξ on I₁ = [p₁,p₁′], and
not at all on I₂ = [p₂,p₂′]. On the event, H is the largest h ∈ [h₀,1] for which f_h has a zero in I₂, so it does not depend on ξ, and
min_{I₁∩[0,1−H]} f_H + ξ = 0 (f_H for the path B). This determines ξ.

**(1b) H is not isolated in Span, a.s. on {B_1>0}.** Apply the same argument to B^κ = B + κt, κ standard normal. Put g(h) = min_a f_h(a)/h, a continuous function on (0,1]. For B^κ the minimum of f_h/h is g(h)+κ.
On {B^κ_1 > 0}, H^κ = max{h : g(h) ≤ −κ} and g(H^κ) = −κ. By (1a) f^κ_{H^κ} is positive somewhere, so for h near H^κ, h ∉ Span^κ means g(h) > −κ. If H^κ is isolated,
it is a strict local minimum of g. A function has at most countably many strict local minimum values, so this happens for countably many κ only.

**(1c) The zero a\* of f_H is not 0 or 1−H, a.s. on {B_1>0}.** By the time reversal B̃_t = B_1 − B_{1−t}, for which f̃_h(a) = f_h(1−h−a), it is enough to exclude 0. If a\* = 0 then B_H = 0,
and B_h = f_h(0) > 0 for h > H, so H is the last zero of B in [0,1], and B_{H+v} ≥ B_v for small v. Given H, the pieces before and after H are, up to scaling, an independent Brownian bridge
and Brownian meander. Near their starting points they are absolutely continuous with respect to a Brownian motion W and an independent Bes(3) process R from 0. By scaling, P(R_v < W_v) = p > 0 does not depend on v,
so R_v < W_v for arbitrarily small v with probability ≥ p, hence 1 (Blumenthal). So B_{H+v} ≥ B_v fails for arbitrarily small v.

## 2. Reduction to a local event

By (1b) it remains to show that a.s. on {B_1>0} no interval (H−δ,H) is contained in Span. Suppose this fails with positive probability. By (1a), (1c) there are rational r, δ > 0 (δ < r) such that with positive probability the
following event 𝒜 holds:

* B_1 > 0, H ≥ 4r, the zero a\* lies in [2r, 1−H−2r], (H−δ,H) ⊂ Span, and
* for |h−H| < δ, f_h(a) > 0 for all a ∈ [0,1−h] with |a − a\*| ≥ r/8.

(The last item holds for small δ because f_H has a positive minimum over |a−a\*| ≥ r/8, by uniform continuity.)

Let ε > 0 be small with R = r/ε an integer. For integers i, j consider the cell 𝒜_{ij} = 𝒜 ∩ {iε ≤ a\* < (i+1)ε, jε ≤ H < (j+1)ε}. At most ε^{−2} cells matter. For t ∈ [−R,R] put

 X(t) = ε^{−1/2}(B_{(i+t)ε} − B_{iε}), Y(t) = ε^{−1/2}(B_{(i+j+t)ε} − B_{(i+j)ε}), D = ε^{−1/2}(B_{(i+j)ε} − B_{iε}).

For relevant cells the two time windows lie in [0,1] and are separated by a gap of length ≥ r (small ε). So X and Y are independent two-sided Brownian motions, and D is a function of (X,Y) plus an independent
normal variable of variance ≥ r/ε. Hence, given (X,Y), D has a density ≤ C_r √ε. Let

 K = 1 + max( max_{[−3,2]}|X|, max_{[−2,3]}|Y| ).

*Touching.* f_H(a\*) = 0 reads D + Y(t\*) = X(v\*) with v\* ∈ [0,1), t\* ∈ [0,2). So |D| ≤ 2K.

*Larger lags.* B_b ≥ B_a whenever b−a ≥ H. If a = (i+v)ε, b = (i+j+t)ε then b−a ≥ H as soon as t ≥ v+1. So Y(t) ≥ X(v) − 2K for t ≥ v+1. Define four processes on [0,T], T = R−3:

 x⁺(t) = X(2+t) − X(2), y⁺(t) = Y(3+t) − Y(3), x⁻(t) = Y(−2) − Y(−2−t), y⁻(t) = X(−3) − X(−3−t).

They are independent Brownian motions from 0, independent of the σ-field 𝒢 generated by X on [−3,2] and Y on [−2,3] (K is 𝒢-measurable). The inequality gives the event S = S⁺ ∩ S⁻, where

 S^±: y^±(t) ≥ max_{v≤t} x^±(v) − 4K for all t ≤ T.  (2.1)

(For S⁺ use the pair (2+v, 3+t); for S⁻ the pair (−3−t, −2−v), v ≤ t.)

*Smaller lags.* Let w ≥ 2 be an integer with (w+1)ε < δ and w ≤ R/10. Then h = (j−w)ε ∈ (H−δ,H) ⊂ Span, so f_h(a) = 0 for some a, and |a−a\*| < r/8. With a = (i+v)ε, |v| ≤ R/8+1 and t = v−w: D + Y(t) = X(t+w). Call w **good** if

 Y(t) > X(t+w) + 2K for all t with −T/4 ≤ t and t + w ≤ T/4.

(Here |v|, |v−w| ≤ T/4 for large R.) So on 𝒜_{ij} no integer w ∈ [2, ρR] is good, where ρ = min(δ/(2r), 1/10).

**Proposition.** (i) P(S | 𝒢) ≤ C K³ T^{−3/2}. (ii) For each k₀, on {K ≤ k₀}, P(S, no integer w ∈ [2,ρR] is good | 𝒢) ≤ θ(R) T^{−3/2}, with θ(R) → 0 deterministic (depending on k₀, ρ).

*Conclusion from the Proposition.* Since P(|D| ≤ 2K | X,Y) ≤ 4C_r√ε K,

 P(𝒜) ≤ ε^{−2}·4C_r√ε·( C E[K⁴; K > k₀] + k₀ θ(R) ) T^{−3/2} ≤ C′_r ( E[K⁴; K>k₀] + k₀θ(R) ).

Let ε → 0 and then k₀ → ∞ (K has all moments). So P(𝒜) = 0, a contradiction. The theorem follows. ∎

It remains to prove the Proposition. C, c denote universal positive constants that may change.

## 3. The reflected process in the quadrant

Fix one side and omit ±. Let x̄(t) = max_{v≤t}x(v), U = x̄ − x ≥ 0, V = V₀ + y − x̄, Z = (U,V). Then d(U,V) = (−dx,dy) + (1,−1)dx̄, and x̄ grows only when U = 0. So Z is a Markov process: planar Brownian motion in {u ≥ 0},
reflected at u = 0 in direction (1,−1). Kill it at κ = first time V < 0, and write S_s = {κ > s}. P_z denotes start at z = (u₀,v₀) with v₀ > 0. In (2.1) z = (0,4K). Note that S_s forces y ≥ −v₀ on [0,s].

Let h(u,v) = Im (u+iv)^{3/2} = |z|^{3/2} sin(3θ/2), θ ∈ [0,π/2] the angle from the axis v = 0. Then h is harmonic, h = 0 on v = 0, c v|z|^{1/2} ≤ h ≤ C v|z|^{1/2}, and (∂_u−∂_v)h = 0 on u = 0
(there ∂_uh = (3/2)Im ζ^{1/2}, ∂_vh = (3/2)Re ζ^{1/2}, and ζ^{1/2} has argument π/4). So h(Z_{s∧κ}) is a martingale:

 E_z[h(Z_s); S_s] = h(z).  (3.0)

**(3.1)** P_z(S_s) ≤ C h(z) s^{−3/4} for all z, s.

*Proof.* By scaling s = 1. Always P_z(S_s) ≤ P(y ≥ −v₀ on [0,s]) ≤ C v₀/√s. If |z| ≥ ¼ this is ≤ C h(z). Let 2^{−J−1} ≤ |z| < 2^{−J}, J ≥ 1 (the range |z|≥¼ is done), ρ_m = 2^{−m}, σ_m the first time |Z| ≥ ρ_m, and σ_{J+1} = 0.
On {κ > 1, σ_1 < ½}: use the strong Markov property at σ_1; the probability is ≤ E_z[C V_{σ_1}; κ > σ_1] ≤ C E_z[h(Z_{σ_1});κ>σ_1] ≤ C h(z), by optional stopping (h is bounded up to σ_1).
On {κ > 1, σ_1 ≥ ½} put σ′_m = min(σ_m,½). The differences σ′_m − σ′_{m+1}, 1 ≤ m ≤ J, add up to ½, so if c is so small that Σ_m c2^{−m/2} ≤ ½, some m has σ′_m − σ′_{m+1} ≥ c2^{−m/2}. For this m, σ_{m+1} < ½, |Z| < ρ_m on [σ_{m+1}, σ_{m+1} + c2^{−m/2}), and κ > σ_{m+1} + c2^{−m/2}. From z′ = Z_{σ_{m+1}}, |z′| ≥ ρ_{m+1}, the probability to survive for time ρ_m² is ≤ C v′/ρ_m ≤ C h(z′)ρ_m^{−3/2}, and afterwards the
probability to stay in |Z| < ρ_m for time c2^{−m/2} − ρ_m² is ≤ C exp(−c 2^{3m/2}), as in each time unit ρ_m² there is a fixed probability to leave. (If c2^{−m/2} < 2ρ_m² the exponential factor is just bounded by C.)
Since E_z[h(Z_{σ_{m+1}}); κ > σ_{m+1}] = h(z), the sum over m is ≤ C h(z) Σ_m 2^{3m/2} exp(−c2^{3m/2}) ≤ C h(z). ∎

**(3.2)** P_z(S_s) ≥ c h(z) s^{−3/4} if |z| ≤ √s.

*Proof.* ½Δ(h|z|²) = 2h + 2z·∇h = 5h, and (∂_u−∂_v)(h|z|²) = h(2u−2v) ≤ 0 on u = 0. So for every bounded stopping time σ ≤ s

 E_z[h(Z_σ)|Z_σ|²; κ>σ] ≤ h(z)(|z|² + 5s) ≤ 6s h(z).  (3.3)

With G² = 12, E[h(Z_s); S_s, |Z_s| ≤ G√s] ≥ h(z)/2. There h ≤ (G√s)^{3/2}. ∎

**(3.4)** E_z[|Z_s|^{1/2}; S_s] ≤ C h(z) s^{−1/2} if |z| ≤ √s.

*Proof.* First, for any z′: E_{z′}[|Z_{s/2}|^{1/2}; S_{s/2}] ≤ C (v′/√s)(|z′|^{1/2} + s^{1/4}). Indeed |Z_{s/2}| ≤ |z′| + 3(max|x| + max|y|), S_{s/2} ⊂ {min y ≥ −v′}, x is independent of y, and on this event |y| ≤ v′ + max y,
where P(min y ≥ −v′, max y ≥ λ√s) ≤ min(C v′/√s, v′/(λ√s)), which gives E[(max y)^{1/2}; min y ≥ −v′] ≤ C (v′/√s) s^{1/4}. Now use the Markov property at s/2, with Z′ = Z_{s/2}: the terms V′|Z′|^{1/2}s^{−1/2}, and V′s^{−1/4} when |Z′| ≥ √s,
are ≤ C h(Z′)s^{−1/2}, of expectation ≤ C h(z)s^{−1/2} by (3.0). When |Z′| < √s, V′s^{−1/4} ≤ s^{1/4}, contributing ≤ s^{1/4}P_z(S_{s/2}) ≤ C h(z)s^{−1/2} by (3.1). ∎

**(3.5)** For z = (0,v₀), v₀ ≤ √τ: E_z[h(Z_τ) x̄(τ); S_τ] ≤ C√τ h(z).

*Proof.* As h(Z) is a martingale up to κ and x̄ is increasing, the left side equals E∫₀^{τ∧κ}h(Z)dx̄. Apply Itô to hV: ½Δ(hv) = ∂_vh and (∂_u−∂_v)(hv) = −h on u = 0. So
E∫₀^{τ∧κ}h dx̄ ≤ h(z)v₀ + E∫₀^{τ∧κ}∂_vh(Z_s)ds, with ∂_vh ≤ (3/2)|Z|^{1/2}. For s ≥ v₀² use (3.4): ∫₀^τ C h(z)s^{−1/2}ds = C√τ h(z). For s < v₀², E|Z_s|^{1/2} ≤ C v₀^{1/2}, contributing C v₀^{5/2} ≤ C v₀h(z). ∎

Part (i) of the Proposition is (3.1) for both sides, since h(0,4K) = C K^{3/2}.

## 4. Regular scales

From now on K ≤ k₀, z = (0,4K), h₀ = h(z), and P, E are conditional on 𝒢. All constants are uniform. P̃ = P(· | S). By (3.1), (3.2), for T large

 c h₀² T^{−3/2} ≤ P(S) ≤ C h₀² T^{−3/2}.  (4.1)

Let L ≥ 20 be an integer, t_k = L^k, and use the n = n(R) indices k with t_k ≥ C(k₀,L,…) (large) and t_{k+1} ≤ ρR/10. For fixed parameters n → ∞ as R → ∞. For 0 < a ≤ 1 ≤ A call k **regular** if on both sides

 V(t_k) ≥ a√t_k and max_{s≤t_k}(|x(s)|, |y(s)|) ≤ A√t_k.

**Lemma 1.** P̃(k is not regular) ≤ η(A,a), with η → 0 as A → ∞, a → 0, uniformly in k, T and L.

*Proof.* Put τ = t_k ≤ T/2, 4K ≤ √τ. The other side costs a factor C h₀T^{−3/4} by independence. On the bad side, by (3.1) at time τ, P(S^±, bad) ≤ C T^{−3/4} E[h(Z_τ); S_τ, bad].
If V(τ) < a√τ, h(Z_τ) ≤ C a√τ|Z_τ|^{1/2}, and (3.4) gives E[…] ≤ C a h₀. Next, for σ the first time |Z| ≥ G√τ, optional stopping and (3.3) give E[h(Z_τ);S_τ,σ≤τ] = E[h(Z_σ);σ≤τ, κ>σ] ≤ 6h₀/G². By (3.5),
E[h(Z_τ);S_τ, x̄(τ)>G√τ] ≤ C h₀/G. Outside these two events |x| ≤ x̄+U and |y| ≤ V+4K+x̄ are ≤ 3G√τ on [0,τ]. Divide by (4.1). ∎

## 5. A gap at each regular scale

Fix k, τ = t_k, and the lag w = 3τ (an integer ≥ 2, ≤ ρR). Say that there is a **violation** at t on the positive side if t ≥ 0 and Y(t) ≤ X(t+w)+2K; on the negative side, if s = −t−w ≥ 0 and the same inequality holds at t (we call s its position; the
position on the positive side is t itself). The map (X,Y)(t) → (−Y,−X)(−t) exchanges x⁺,y⁺ with x⁻,y⁻, preserves S, and sends t to −t−w; so the two sides are symmetric.
w is good iff there is no violation at positions ≤ T/4 − w on either side and the inequality Y(t) > X(t+w)+2K holds for −w < t < 0. (We will exclude violations at all positions ≤ T/4.)

**The design Δ_k.** Let a′ = a/8. Δ_k is the event that for both signs and all s ∈ [τ,5τ]

 |x(s) − x(τ) − √τ φ(s/τ)| ≤ a′√τ, |y(s) − y(τ) − √τ χ(s/τ)| ≤ a′√τ,

where φ, χ are linear on [1,2], φ(1)=χ(1)=0, φ = −4A and χ = 8A on [2,5]. Its probability given ℱ_{τ} is ≥ c₁(A,a) > 0 (scaling, positive probability of tubes). ℱ_s is the filtration of the four processes (and 𝒢).

Suppose S up to time τ, k regular, and Δ_k. On [τ,5τ], x̄ increases by at most a′√τ, so V ≥ (a − 2a′)√τ > 0: survival up to 5τ is automatic. At time 5τ, on both sides,

 U ∈ [3A,7A]√τ, V ∈ [7A,11A]√τ, x ≤ (−3A+a′)√τ.  (5.1)

(τ is so large that K and time shifts by ≤ 3 change the quantities below by less than a′√τ.) In units of √τ, up to that error:

* X(pτ) ≤ A + a′ on 0≤p≤1; ≤ A − 4A(p−1) + a′ on 1≤p≤2; ≤ −3A + a′ on 2≤p≤5. As Y(−pτ) corresponds to −x⁻: Y(−pτ) ≥ −A−a′; ≥ −A+4A(p−1)−a′; ≥ 3A−a′ on the same ranges.
* *Middle, −3τ < t < 0*, t = −pτ, t+w = (3−p)τ. For p ≤ 1: Y−X ≥ (−A−a′) − (−3A+a′) = 2A−2a′. For 1 ≤ p ≤ 2: Y−X ≥ −A+4A(p−1) − A+4A(2−p) − 2a′ = 2A−2a′. For p ≥ 2: ≥ 3A−a′−A−a′. All exceed the errors, since a′ ≤ A/8.
* *Positive side, 0 ≤ t ≤ 2τ.* t+w ∈ [3τ,5τ], X(t+w) ≤ −3A+a′, while Y(t) ≥ −5K by S. No violation. Same on the negative side.

So after Δ_k only violations at positions ≥ 2τ matter.

**Lemma 2 (late violations).** Let s₀ ≥ 5τ, and let the side process be at time s₀′ ∈ {0, 5τ} in state z₁ with |z₁|² ≥ 0 arbitrary, alive, s₀′ ≤ s₀, |z₁| ≤ √T/2, 8K ≤ √τ. The probability that it survives to T and has a
violation at a position in [s₀+3, T/4] is at most

 C T^{−3/4} Σ_{i≥0, s_i=2^i s₀ ≤ T/4} √(τ(1+i+log(s₀/τ))) · E[ 1{alive at s_i} (|Z_{s_i}|^{1/2} + s_i^{1/4}) ].

*Proof.* A violation at position t = t′+3 on the positive side means Y(3) + y(t′) ≤ X(2) + x(t′+3τ+1) + 2K, so V(t′) = 4K + y(t′) − x̄(t′) ≤ 8K + x(t′+3τ+1) − x(t′). Cut the block [s_i,2s_i] into intervals [s_q,s_q+3τ],
and let O_q = 8K + 2·(sum of the oscillations of x and y on [s_q,s_q+7τ]). If t′ is in this interval then V(t′) ≤ O_q, so V(s_q+7τ) ≤ 2O_q (x̄ is nondecreasing), and |Z(s_q+7τ)| ≤ |Z(s_q)|+2O_q. Let q be the first interval of the block for which such
a t′ exists while alive. This is known at time s_q+7τ ≤ T/2. By the Markov property and (3.1), the probability to survive from then to T is ≤ C T^{−3/4}h(Z(s_q+7τ)) ≤ C T^{−3/4}O_q(|Z(s_q)|+O_q)^{1/2}. Bound O_q and |Z(s_q)| by
O^* = max_q O_q and |Z_{s_i}| + (oscillations on [s_i,3s_i+7τ]). These increments are independent of the past at s_i, O^* has moments of the order of the powers of √(τ(1+log(s_i/τ))), and Hölder gives the claim. By symmetry the same holds on the negative side. ∎

**Lemma 3.** There is A₀ such that for A ≥ A₀, a ≤ 1 there is c₂ = c₂(A,a) > 0, independent of L, T, k, with: on {alive at τ on both sides, k regular},

 P(S ∩ Δ_k ∩ {no violation at positions ≤ T/4 on either side, and none in −w<t<0} | ℱ_τ) ≥ c₂ P(S | ℱ_τ).

*Proof.* P(S|ℱ_τ) ≤ C h(Z⁺_τ)h(Z⁻_τ)T^{−3/2} ≤ C_A τ^{3/2}T^{−3/2} by (3.1) and regularity. Given Δ_k, let z₁^± be the states at 5τ. By (5.1) |z₁| ≍ A√τ, h(z₁) ≍ (A√τ)^{3/2} with universal constants, and by (3.2) each side survives to T with
probability ≥ c h(z₁)T^{−3/4}, c universal (T ≥ CA²τ if the constant in the choice of k is large, because t_{k+1} ≤ ρR/10 and L ≥ 20 alone give only T ≥ 1000τ; we discard finitely many k, their number depending on A only). We show that for each side

 P(survival to T and a violation at a position in [2τ,T/4] | Δ_k, ℱ_{5τ}) ≤ ζ(A) h(z₁)T^{−3/4}, ζ(A) → 0.  (5.2)

*Positions 2τ ≤ t ≤ 5τ+3.* Here Y(t) ≥ 7A√τ − (errors), because y(τ) ≥ −4K by S and χ = 8A. X(t+w) is at most (−3A+a′)√τ while t+w ≤ 5τ, so a violation requires x to increase by at least 9A√τ in the time interval [5τ,8τ+3]. This event E has
probability ≤ Ce^{−cA²}; by (3.1) at time 8τ+3 and Cauchy–Schwarz the probability of E and survival is ≤ C T^{−3/4}E[1_E h(Z_{8τ+3})] ≤ C e^{−cA²}T^{−3/4}(A√τ)^{3/2}.
*Positions ≥ 5τ+3.* Use Lemma 2 with s₀ = s₀′ = 5τ. For s_i ≤ CA²τ bound the indicator by 1: the expectation is ≤ C(A√τ)^{1/2}, and relative to h(z₁) ≍ (A√τ)^{3/2} each of these at most C(1+log A) terms contributes ≤ C(1+log A)^{1/2}/A. For larger s_i, (3.4) and (3.1)
bound the expectation by C h(z₁)s_i^{−1/2}, and Σ √(τ(1+log(s_i/τ))/s_i) ≤ C(1+log A)^{1/2}/A. This proves (5.2).

Given Δ_k the two sides are independent after 5τ, so the conditional probability of "both survive, no violation" is ≥ [c² − 2Cζ(A)] h(z₁⁺)h(z₁⁻)T^{−3/2} ≥ ½c²h(z₁⁺)h(z₁⁻)T^{−3/2} for A ≥ A₀. Multiply by P(Δ_k|ℱ_τ) ≥ c₁(A,a). ∎

## 6. End of the proof of the Proposition

Let θ ∈ (0,1/10). Choose A ≥ A₀, a with η(A,a) ≤ θ² (Lemma 1). Then c₂ = c₂(A,a) is fixed. L is chosen last. Let

* G_k = {alive up to t_{k+1}} ∩ {k regular} ∩ Δ_k ∩ {no violation of lag 3t_k at positions ≤ t_{k+1}/2 on either side, or in −3t_k<t<0}. For L ≥ 20 this is ℱ_{t_{k+1}}-measurable. By Lemma 3, P̃(G_k | ℱ_{t_k}) ≥ c₂ on {k regular} (note P̃(·|ℱ) = P(·∩S|ℱ)/P(S|ℱ)).
* Λ_k = {there is a violation of lag 3t_k at a position in [t_{k+1}/2, T/4]}.

If G_k \ Λ_k holds for some k, then w = 3t_k is a good lag in [2,ρR].

*Λ_k is rare.* Lemma 2 with s₀′ = 0, z₁ = z, s₀ = t_{k+1}/2 − 3, (3.4), (3.1), and (3.1) for the other side give P(S∩Λ_k) ≤ C h₀²T^{−3/2} Σ_i √(t_k(1+log(s_i/t_k))/s_i) ≤ C h₀²T^{−3/2}√((1+log L)/L). So by (4.1) P̃(Λ_k) ≤ η′(L) → 0. Choose L with η′(L) ≤ θ c₂/16.

*Counting.* The expected number of irregular k under P̃ is ≤ θ²n, so with P̃-probability ≥ 1−2θ² at least n/2 of the k are regular. The variables 1_{G_k} − P̃(G_k|ℱ_{t_k}) are bounded and orthogonal, so with P̃-probability 1−o(1),
#{k : G_k} ≥ c₂n/2 − c₂n/4 = c₂n/4 on that event. The expected number of k with Λ_k is ≤ θc₂n/16, so with P̃-probability ≥ 1−θ it is < c₂n/8. Hence P̃(no good lag) ≤ 2θ² + θ + o(1) as R → ∞, uniformly in K ≤ k₀. As θ is arbitrary, P̃(no good lag) → 0, and with (4.1)
this is part (ii). ∎

## 7. Checks and remarks

* `simulate.py` (numpy, floating point, exploration only; the proof does not use it) counts the gaps for Gaussian walks with N = 1000, 3000, 9000 (40 samples each) and 27000 steps (12 samples). One run gave mean numbers of gaps 4.4, 5.3, 10.4, 16.7, and mean numbers within 0.1 to the left of H 2.0, 2.9, 7.7, 12.8.
  The growth agrees with the theorem. (Heuristically the zero set of h ↦ min f_h has dimension ½, which would predict growth like √N; the data are too few to test this.)
* The exponent 3/2 for the quadrant: h = r^α sin(αθ) with the boundary condition (∂_u−∂_v)h = 0 at θ = π/2 gives tan(απ/2) = −1, α = 3/2. Two sides give ε^{3/2}, D gives ε^{1/2}, and there are ε^{−2} cells: O(1) in total, as it must be for the single cell of (a\*,H).

## 8. Literature search (25 December 2026)

Web searches (general, and restricted to hexagonmath.org and zenodo.org), OpenAlex (one citing work, on self-intersection local times of fractional Brownian motion), Crossref, Zenodo, zbMATH Open (the paper itself only). No solution was found.
Not reached: MathSciNet, Google Scholar, and a full title search of hexagonmath.org (its sitemaps list paper numbers without titles, so only the site-restricted web search covers it). One Crossref query failed.

## Remarks added after the review

An independent AI referee rederived every step, assuming an error, and found **no gap; no repair is needed**
([report](../spangaps-review/REPORT.md)): gaps accumulate at H, so the answer to Open Problem 3.8(2) is no and to
3.10(1) is infinitely many, almost surely. This is not human peer review. The edits below have not been carried
out in the text above.

1. **Attribution (main edit).** "H is not isolated in Span" is already known: Proposition 3.3 of the source says
   the span set on [0,1] is almost surely perfect. Cite it; the new content is the gaps. The report lists five
   further remarks on exposition.
2. **Lemma 2:** only one interval per dyadic block is used, so there is just a √log factor; its Markov step needs
   τ ≤ T/28, and in fact τ ≤ T/200 is used. **Lemma 3:** c₂ is independent of L because the design lives on
   [τ, 5τ]; every piece of the design was checked by hand, including the ± symmetry. **Constants:** the order
   θ → (A, a) → c₂ → L → R is consistent. Displays (3.1), (3.4), (3.5) are correct.
3. **Reduction:** the cell cover is exact and the four processes are exactly independent. The second condition in
   𝒜 controls zeros away from the touching point, so a "good" lag is a true gap. Components are counted correctly,
   degenerate intervals included.
4. **First moment:** conditioning on survival is handled by a filtration and martingale argument, not by assuming
   independence across scales.
5. **Exponent:** h = r^{3/2} sin(3θ/2) is right; the domain is the quadrant with an oblique condition on one side
   (2π/3 is only the matching Dirichlet wedge); survival is T^{−3/4} per side.
6. **Source.** Read from the arXiv LaTeX: lag 0 and the endpoints are included; the theorem answers both questions
   as posed. The published version was not compared (numbering computed from the LaTeX).
7. **Simulation by the referee** (its own code): survival exponents rise from 0.68 to 0.75; mean numbers of gaps
   below H are 3.2, 5.4, 10.7, 19.1 for N = 1000, 3000, 9000, 27000 (the author's counts also include the gap
   above H); dyadic shells below H contain a gap with frequency 0.33, 0.45, 0.47, 0.57, with no decay.
8. **Literature.** No earlier answer found (web incl. hexagonmath.org and zenodo.org, arXiv, OpenAlex, Semantic
   Scholar, Crossref, zbMATH Open, the Zenodo API). A December 2026 Zenodo record (25025465) concerns problems 4.3
   and 4.4 of the same paper; only a search summary of it was seen. Not reached: MathSciNet, Google Scholar.
