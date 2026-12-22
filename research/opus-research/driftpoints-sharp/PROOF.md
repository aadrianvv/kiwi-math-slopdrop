# Drift and double points of Brownian motion in R⁴: the integral test without regularity hypotheses, and the test for two independent paths

AI-generated research draft. It has not been peer reviewed.

This continues [driftpoints/PROOF.md](../driftpoints/PROOF.md), cited below as **[D]**; "Lemma n", "Proposition n", "(3.n)" with a plain number n
refer to that file; new statements are numbered S1–S5. Its source question is Mörters–Peres, *Brownian Motion*, Selected Open Problem 1(d), p. 383
(<https://www.mi.uni-koeln.de/~moerters/book/book.pdf>).

## 0. Results

B is Brownian motion in R⁴, L : (0,1] → (0,∞) is nonincreasing, and f : [0,1] → R⁴ *has modulus C√h L(h)* if
|f(t)−f(s)| ≤ C√|t−s| L(|t−s|) for all s≠t. Drifts are deterministic (fixed before the Brownian path) and continuous.

**Theorem 1 (exact dichotomy, no regularity of L).** Let L be any nonincreasing function.

* (A) If ∫₀¹ L(h)^{-5} dh/h < ∞, then for every C>0 there is a drift f of modulus C√h L(h) such that B+f a.s. has infinitely many double points.
* (B) If ∫₀¹ L(h)^{-5} dh/h = ∞, then for every C and every f of modulus C√h L(h), B+f a.s. has no double points.

(A) is part (A) of [D], unchanged. (B) was proved in [D] under two extra hypotheses: √h L(h) nondecreasing near 0, and L(h²) ≤ C₀L(h). Neither is needed.
(B) follows from a statement about one arbitrary continuous f. Put

  ω_f(h) = sup{|f(t)−f(s)| : |t−s| ≤ h},  ℓ_f(r) = max(1, ω_f(r²)/r)  (0<r≤1).

**Theorem 2 (one drift, no hypothesis).** There is an absolute dyadic constant K with the following property. Let f : [0,1]→R⁴ be continuous, and for dyadic r₁ let R(r₁) be the
dyadic number in [Kℓ_f(r₁)r₁, 2Kℓ_f(r₁)r₁). If

  Σ_{r₁ dyadic, R(r₁) ≤ 1/16} ℓ_f(r₁)^{-1} ℓ_f(2R(r₁))^{-4} = ∞,                              (0.1)

then B+f a.s. has no double points.

**Theorem 3 (two independent paths, drift on one of them).** Let B, B' be independent Brownian motions in R⁴ with arbitrary fixed starting points, L nonincreasing.

* (A) If ∫₀¹ L(h)^{-2} dh/h < ∞, then for every C>0 there is f of modulus C√h L(h), f(0)=0, such that, if B and B' start at the same point, the paths of B+f and B' a.s. meet at infinitely
  many distinct points, at arbitrarily small times.
* (B) If ∫₀¹ L(h)^{-2} dh/h = ∞, then for every C and every f of modulus C√h L(h), a.s. there are no s,t∈(0,1] with B_s+f(s)=B'_t.

So for L(h) = (log(e/h))^p the critical exponent is p=1/2 for one drifted path against an independent undrifted one, and p=1/5 for double points of B+f; the
critical value itself is harmless in both cases. For individual f there is an exact criterion with a one-parameter energy (Proposition S5).

**Not claimed.** An explicit characterisation of the individual f for which B+f has double points (Theorem 2 is only sufficient for their absence); other dimensions; triple points
(Section 6 has a heuristic only).

**Reading guide.** Section 1: where [D] used the hypotheses, and a verdict on the referee's sketch. Sections 2–4: Theorems 2 and 1(B). Section 5: Theorem 3.

## 1. Where the hypotheses entered

In [D], Section 3, they are used at exactly these places:

| place in [D] | what is used |
|---|---|
| (3.1) | ω nondecreasing (to pass from \|u−u'\|, \|v−v'\| to the maximum) |
| lower bound A' ≥ cL_*^{-4} | (3.1) at time scale 4R², and L(4R²) ≤ L_*. As 4R² ≥ r₁², monotonicity of L suffices |
| R ≤ 1/16 | growth of L (from doubling) |
| (3.7) | doubling, to have L ≤ L_* down to r₀² |
| last display of Prop. 11 | ω nondecreasing, and L(Δ*) ≤ L_* by (3.7); this is the only use of (3.7) below r₁² |

Lemmas 2, 3, 4, 5, 6 and Proposition 1 concern an arbitrary continuous g and never use a modulus. Lemmas 7, 8, 9, 10 use only the dyadic numbers r₀<r₁<R, the
thresholds ε_r and the costs; no modulus and no relation between r₀,r₁,R and L.

**The referee's sketch** ([driftpoints-review/REPORT.md](../driftpoints-review/REPORT.md), Section 4) **is correct.** The third-point argument is Lemma S1 below. For the skipping of scales: the argument at each
r₁ is self-contained (its own base measure, thresholds, stopping rule), so discarding some r₁ affects nothing except which terms are summed at the end; and the count is right. In a block {i : 2^k ≤ L(4^{-i}) < 2^{k+1}}
only the last k+C indices can fail, however long the block is, so flat stretches do no harm, and a jump of L costs at most k+C indices of size 2^{-5k}.

**It is also unnecessary.** In [D] the time shift along the segment is Δ* ≤ C₂ηR²/L_*², and R²/L_*² is *comparable to r₁²*. The proof therefore only needs the oscillation of f at time scale about r₁², not at
r₀² ≈ r₁²/L_*². If the ratio R/(L_*r₁) is taken to be a large constant K, and η is chosen after K, then Δ* ≤ r₁² and nothing about f below time scale r₁² is ever used. No scale has to be skipped except those
with R>1/16, whose total contribution is finite. This also gives Theorem 2, which has no hypothesis on f.

## 2. The modulus

**Lemma S1.** Let f have modulus C√h L(h), L nonincreasing. Then ω_f(h) ≤ (1+√2)C√h L(h) for 0<h≤1/3.

*Proof.* Let s<t, t−s ≤ h ≤ 1/3. If both t+h>1 and s−h<0, then t−s>1−2h≥h, a contradiction. Say q=t+h ≤ 1 (the case q=s−h≥0 is symmetric). Then |f(q)−f(t)| ≤ C√h L(h), and
q−s=h+(t−s)∈[h,2h], so |f(q)−f(s)| ≤ C√(2h) L(h) because L is nonincreasing. Add. ∎

## 3. Proof of Theorem 2

Suppose B+f has double points with positive probability. By Proposition 1(ii) (and the remark after its proof) there are intervals I=[a,b], J=[c,d], b<c, with rational end points, and a probability μ on
K₀=[0,b−a]×[0,d−c] with E:=E(μ)<∞, where g(u,v)=f(b−u)−f(c+v). (K₀ is the rectangle called K in [D].) We show that the sum in (0.1) is then at most C·E, with C absolute. Write ω=ω_f, ℓ=ℓ_f. Since ω is nondecreasing by definition,

  |g(z)−g(z')| ≤ 2ω(|z−z'|_∞),  z,z'∈K₀.                                                    (3.1')

All of Sections 3.1 and 3.2 of [D] is used unchanged: the costs Λ_r, X_r and c_r=Λ_{r/2}+Σ_{i≤4}X_{2^ir}, the absolute dyadic constant κ≤1/8, and Lemmas 2–6. In particular

  Σ_{r≤1/16 dyadic} c_r ≤ C E   (Lemma 4 of [D]).                                              (3.2')

**Constants.** κ is fixed. Put K=16/κ (dyadic, ≥128). Then ε is the absolute constant of Lemmas 8–10. Finally η is a small dyadic number depending only on κ,K,ε, fixed in Proposition S3. Constants C,c below are absolute; *they
do not depend on η until η is fixed*.

**Set-up at r₁** (replaces 3.3 of [D] up to "Top density"). Let r₁ be dyadic, ℓ:=ℓ(r₁) ≥ 1. Let R and r₀ be the dyadic numbers with

  Kℓr₁ ≤ R < 2Kℓr₁,  ηr₁/(2ℓ) < r₀ ≤ ηr₁/ℓ,                                                  (3.3')

and assume R ≤ 1/16. So r₀<r₁<R/2. No relation between ω at different scales is assumed.

**Lemma S2 (top density).** A':=Σ_{a∈R²Z²}∫p_R(x,a)²dx ≥ c ℓ(2R)^{-4}.

*Proof.* Let n_a be the image under g of ζ((·−a)/R²)μ, and M_a its mass. The times involved are within 2R² of a, hence pairwise within 4R² ≤ 1; by (3.1') n_a lives in a ball of radius
2ω(4R²) ≤ 2·2R·ℓ(2R). As p_R(·,a)=φ_{κ²R²/2}*n_a and ℓ(2R)≥1, at least half of M_a=∫p_R(x,a)dx comes from a ball of radius CRℓ(2R). By Cauchy–Schwarz ∫p_R(x,a)²dx ≥ cM_a²(Rℓ(2R))^{-4}. At most
CR^{-4} indices a have M_a>0, because K₀⊂[0,1]² and R≤1; and ΣM_a ≥ 1, since ζ=1 on |w|_∞≤1. So ΣM_a² ≥ cR⁴. ∎

The remaining objects are defined as in [D], 3.3, with the present r₀,r₁,R: the vector w₀ with |w₀|=κR/2, the point sets N_r on the segment from x₀ to x₀+w₀ (spacing κr), the maps π, the random base (x₀,a_R) with density
p_R(x₀,a_R)²/A', D=p_R(x₀,a_R), the times a_r(y), the thresholds ε_r=ε min(r/r₁,r₁/r)^{1/8}, and good and bad steps. A' is finite and positive, so D>0 almost surely. (The choice of a(x',a') in Lemma 6 is made measurable by taking the lexicographically least admissible a.)

**Lemmas 7, 8, 9, 10 hold verbatim.** Their proofs use only: Lemmas 4–6; the inclusion |a_r(y)−a_R|_∞ ≤ 3R²; Σ_{r} ε_r ≤ Cε over all dyadic r, which holds however large R/r₀ is; and ε_r ≤ ε. For the reader's convenience, what they say:

* (L7) **P**(step r at the j-th point of N_{2r} is bad) ≤ Cc_r/(ε_r²A') for r₀≤r≤R/2.
* (L8) If all steps in the chain of y are good, the density at (y,a_r(y)) is ≥ D/2.
* (L9) If x',x'' are neighbours in N_{2r} with good chains and good steps r, and their times at level 2r differ by ≤10(2r)², then their new times differ by ≤10r².
* (L10) If y∈N_r has a chain of good steps, some z∈K₀ has |z−a_r(y)|_∞≤2r² and |g(z)−y|≤4κr.

**Proposition S3** (replaces Proposition 11). Let S=Σ_{r₀≤r≤R/2}W_rc_r/A', W_r=min(r/r₁,r₁/r)^{3/4}. If η is a small enough absolute constant, then S>η/ℓ(r₁) for *every* dyadic r₁ with R≤1/16.

*Proof.* Suppose S≤η/ℓ. Call [y,y⁺], with y,y⁺ adjacent points of N_r, an interval of level r; the whole segment has level R/2.

*Stopping rule.* Start with the whole segment. An interval of level 2r, r≥r₀, that has been reached is stopped if step r is bad at one of its end points; otherwise it is halved into two intervals of level r, which are reached. Intervals of level r₀ are stopped. The stopped intervals tile
the segment.

*Invariant.* Assume step R/2 at x₀ is good. Then every reached interval [y,y⁺] of level r has end points with chains of good steps and |a_r(y)−a_r(y⁺)|_∞ ≤ 10r². At level R/2 both end points have π-image x₀, so they have the same time, and their chain is the one step R/2 at x₀. Suppose it holds for
[x',x''] of level 2r, which is halved at y. The steps r at x',x'' are good, π(y)=x', so all three points x',y,x'' have good chains at level r; a_r(x')=a_r(y); and |a_r(y)−a_r(x'')|_∞=|a_r(x')−a_r(x'')|_∞≤10r² by (L9).

*(i) No bad step at r≥r₁.* |N_{2r}| ≤ 2R/r. By (L7) and ε_r^{-2}=ε^{-2}max(r/r₁,r₁/r)^{1/4}, the probability that some step r∈[r₁,R/2] is bad (at any point of N_{2r}) is at most

  Σ_{r₁≤r≤R/2}(2R/r)Cε^{-2}(r/r₁)^{1/4}c_r/A' = C(R/r₁)Σ_{r₁≤r≤R/2}(r₁/r)^{3/4}c_r/A' ≤ C(R/r₁)S ≤ C·2Kℓ·η/ℓ = CKη.

*(ii) Bad steps at r<r₁.* Let T=Σ(2r)² over the stopped intervals of level 2r, r₀≤r<r₁, with a bad step r at an end point. A point of N_{2r} is an end point of at most two of them, so

  **E**T ≤ Σ_{r₀≤r<r₁}8r²(2R/r)Cε^{-2}(r₁/r)^{1/4}c_r/A' = CRr₁Σ_{r<r₁}(r/r₁)^{3/4}c_r/A' ≤ CRr₁S ≤ C·2Kℓr₁²·η/ℓ = CKηr₁².

*(iii) Finest intervals.* There are at most R/(2r₀) intervals of level r₀, so Σr₀² over them is ≤ Rr₀/2 ≤ Kℓr₁·ηr₁/ℓ = Kηr₁².

Take η so small that the probability in (i) is ≤1/4. As **P**(T>4**E**T)≤1/4, with positive probability no step r≥r₁ is bad (in particular step R/2 at x₀ is good) and T≤4**E**T. Fix such an outcome. The stopped intervals J₁,…,J_k, numbered from x₀ to x₀+w₀, have levels ρ_i≤r₁: either ρ_i=2r with r<r₁, or ρ_i=r₀. By (ii), (iii)

  Σρ_i² ≤ 4**E**T+Kηr₁² ≤ CKηr₁².

Along J_i the time a_{ρ_i} changes by ≤10ρ_i². At the common end point y of J_i and J_{i+1}, the times a_{ρ_i}(y), a_{ρ_{i+1}}(y) differ by ≤3max(ρ_i,ρ_{i+1})², since y stays its own ancestor between the two levels and Σ_{r≤ρ/2}9r²≤3ρ². So
|a_{ρ₁}(x₀)−a_{ρ_k}(x₀+w₀)|_∞ ≤ 16Σρ_i². By (L10) there are z₁,z₂∈K₀ with |z₁−a_{ρ₁}(x₀)|_∞≤2ρ₁², |z₂−a_{ρ_k}(x₀+w₀)|_∞≤2ρ_k², |g(z₁)−x₀|≤4κr₁, |g(z₂)−x₀−w₀|≤4κr₁. Therefore

  |z₁−z₂|_∞ ≤ 20Σρ_i² ≤ C₂Kηr₁² ≤ r₁²,

if η≤1/(C₂K). Now fix η. By (3.1'), |g(z₁)−g(z₂)| ≤ 2ω(r₁²) ≤ 2ℓr₁. On the other hand R≥Kr₁≥32r₁, so

  |g(z₁)−g(z₂)| ≥ κR/2−8κr₁ ≥ κR/4 ≥ κKℓr₁/4 = 4ℓr₁ > 2ℓr₁,

a contradiction. ∎

**End of the proof of Theorem 2.** With η fixed, Proposition S3 and Lemma S2 give, for every dyadic r₁ with R(r₁)≤1/16,

  Σ_{r₀≤r≤R/2} min(r/r₁,r₁/r)^{3/4}c_r ≥ ηA'/ℓ(r₁) ≥ c ℓ(r₁)^{-1}ℓ(2R(r₁))^{-4}.                       (3.4')

All r here are ≤1/32. Sum over these r₁ and exchange the sums; for fixed r, Σ_{r₁ dyadic}min(r/r₁,r₁/r)^{3/4}≤C. (Extending the range of r₁ for a given r only increases the bound, so it does not matter that r₀ and R depend on r₁ irregularly.) By (3.2')

  Σ_{R(r₁)≤1/16} ℓ(r₁)^{-1}ℓ(2R(r₁))^{-4} ≤ CΣ_{r≤1/32}c_r ≤ C E(μ) < ∞.                             (3.5')

This contradicts (0.1). ∎

## 4. Proof of Theorem 1(B)

Let f have modulus C√h L(h) with L nonincreasing and ∫₀¹L^{-5}dh/h=∞. Put Λ(h)=max(1,(1+√2)C L(h)), a nonincreasing function.

*Divergence is kept.* If L is bounded, Λ is bounded and ∫₀¹Λ^{-5}dh/h=∞. Otherwise L→∞ at 0, so Λ=(1+√2)CL near 0 and again ∫Λ^{-5}dh/h=∞ (the part of the integral away from 0 is finite, as L^{-5} is bounded there). On [4^{-i-1},4^{-i}] we have Λ≥Λ(4^{-i}), so with λ_i:=Λ(4^{-i})
the integral over this interval is ≤ (log 4)λ_i^{-5}; hence Σ_iλ_i^{-5}=∞.

*Comparison.* Let r₁=2^{-i} with R(r₁)≤1/16 (so r₁²≤1/3 and 4R²≤1/3). By Lemma S1, ℓ_f(r₁)≤Λ(r₁²)=λ_i. Also ℓ_f(2R)≤Λ(4R²)≤Λ(r₁²)=λ_i, since 4R²≥r₁². So the term of (0.1) with r₁=2^{-i} is ≥λ_i^{-5}.

*Discarded scales.* If R(r₁)>1/16, then 2Kλ_i2^{-i} > 1/16, i.e. λ_i^{-5} < (32K)^5 2^{-5i}. These i contribute a finite amount to Σλ_i^{-5}.

Hence (0.1) holds, and Theorem 2 applies. ∎

**Remarks.**

1. *Intrinsic form.* For continuous f put M_f(h)=max(1, sup{|f(t)−f(s)|/√|t−s| : |t−s|≥h}), h∈(0,1]. M_f is finite and nonincreasing, and f has modulus √h M_f(h). So *if ∫₀M_f(h)^{-5}dh/h=∞, then B+f a.s. has no double points.* By (A) the condition is optimal among conditions on M_f.
2. *Quantitative form.* In the situation of Theorem 1(B) without the divergence assumption, any probability μ on a rectangle K₀ as in Section 3 satisfies Σ_iλ_i^{-5} ≤ C(1+E(μ)), C absolute, for every nonincreasing L.
3. *Two independent paths, both with drift.* Let B, B' be independent and f₁,f₂ both of modulus C√h L(h). Then g(u,v)=f₂(c+v)−f₁(b+u) satisfies (3.1') with ω=max(ω_{f₁},ω_{f₂}), and the energy criterion holds (Section 5.1). So the test for
   {∃s,t∈(0,1]: B_s+f₁(s)=B'_t+f₂(t)} is again ∫L^{-5}dh/h: divergence excludes intersections, and under convergence the construction of [D], 2.2–2.5, with f₁ and f₂ in complementary planes, produces them with positive probability. Theorem 3 shows that with drift on one path only, the exponent 5 becomes 2.

## 5. Two independent paths, drift on one of them: proof of Theorem 3

### 5.1 The energy criterion reduces to one parameter

Let B_0=x, B'_0=x', I=[b,b+α], J=[c,c+β]⊂(0,1], b,c>0, α,β>0, K₀=[0,α]×[0,β], and let f:[0,1]→R⁴ be continuous. For a finite positive measure σ on I put, with 1/0:=∞,

  𝓘(σ)=∬ σ(ds)σ(ds') / (|s−s'|+|f(s)−f(s')|²).

With s=b+u, t=c+v the event B_s+f(s)=B'_t reads X₁(u)+X₂(v)+Z=g(u,v), where X₁(u)=B_{b+u}−B_b, X₂(v)=−(B'_{c+v}−B'_c), Z=B_b−B'_c, g(u,v)=−f(b+u). These are independent, X₁,X₂ are Brownian motions, and Z is Gaussian with covariance (b+c)I₄.
Its mean x−x' may be nonzero, which changes nothing: the proof of Proposition 1 uses only that Z is independent of X₁,X₂ and has a density which is bounded and is bounded below on compact sets. So Proposition 1 holds here:
*the paths meet with positive probability for some (s,t)∈I×J iff some probability μ on K₀ has finite energy*

  E(μ)=lim_{ε↓0}E_ε(μ), E_ε(μ)=∬k_ε dμdμ, k_ε(z,z')=φ_{ε+|u−u'|+|v−v'|}(f(b+u)−f(b+u')).

Recall from (1.1) that k_ε is a bounded positive semidefinite kernel. Now g depends on u only.

**Proposition S4.** There are constants 0<c₁≤C₁, depending only on β and sup|f|, such that for every probability μ on K₀ with u-marginal μ₁ (viewed on I): E(μ) ≥ c₁𝓘(μ₁), and E(μ₁⊗β^{-1}dv) ≤ C₁𝓘(μ₁).

*Proof.* Put G_ε(u,u')=1/(ε+|u−u'|+|f(b+u)−f(b+u')|²), 0<ε≤1. *Claim:* for all u,u' and all v∈[0,β],

  c G_ε(u,u') ≤ ∫₀^β k_ε((u,v),(u',v'))dv' ≤ C G_ε(u,u').                                          (5.1)

Let τ=ε+|u−u'|∈(0,2], y=f(b+u)−f(b+u'), q=τ+|y|² ≤ q₀:=2+4sup|f|². Upper bound: the integral is ≤2∫₀^∞φ_{τ+s}(y)ds, which is at most 2∫₀^∞(2π(τ+s))^{-2}ds=C/τ and also at most 2∫₀^∞φ_s(y)ds=C/|y|²; hence it is ≤C/q. Lower bound: one of
[v,v+β/2], [v−β/2,v] lies in [0,β], so the integral is ≥∫₀^{β/2}φ_{τ+s}(y)ds. Let c₀=min(1,β/(2q₀)). For s∈[c₀q/2,c₀q]⊂[0,β/2] we have c₀q/2≤τ+s≤2q, so φ_{τ+s}(y) ≥ (4πq)^{-2}e^{−1/c₀}; integrating over a length c₀q/2 gives ≥c/q. This proves (5.1).

Let ν=μ₁⊗dv and 𝓘_ε=∬G_ε dμ₁dμ₁ ∈ (0,1/ε]. By (5.1), E_ε(ν)≤Cβ𝓘_ε, which gives the second statement as ε↓0. Also by (5.1), integrating first over v',

  ∬k_ε dμdν ≥ c∬G_ε(u,u')μ(du,dv)μ₁(du') = c𝓘_ε.

As k_ε is positive semidefinite, Cauchy–Schwarz gives (∬k_ε dμdν)² ≤ E_ε(μ)E_ε(ν), so E_ε(μ) ≥ c²𝓘_ε²/(Cβ𝓘_ε) = c₁𝓘_ε. Let ε↓0 by monotone convergence. ∎

**Proposition S5 (criterion for individual f).** P(∃s∈I,t∈J: B_s+f(s)=B'_t)>0 iff some probability σ on I has 𝓘(σ)<∞. In particular the answer does not depend on J. ∎

(Only "hitting ⇒ finite energy" uses the Khoshnevisan–Xiao theorem, as in [D].)

### 5.2 Proof of (B)

Let f have modulus C√h L(h), Λ=max(1,(1+√2)CL), l_i=Λ(2^{-i}). As in Section 4, ∫Λ^{-2}dh/h=∞ and Σ_il_i^{-2}=∞. By Lemma S1, if i≥2 and |s−s'|≤2^{-i} then |f(s)−f(s')|²≤2^{-i}l_i², so the integrand G of 𝓘 satisfies

  G(s,s') ≥ b_i := 2^i/(2l_i²)  whenever |s−s'|≤2^{-i}.

Let b*_i=max_{2≤j≤i}b_j and b*_1=0. Since |s−s'|≤2^{-i} implies |s−s'|≤2^{-j} for j≤i, G≥b*_i there, and therefore G ≥ Σ_{i=2}^N(b*_i−b*_{i−1})1{|s−s'|≤2^{-i}} for every N. Let σ be a probability on I. Cut I into at most 2^{i+1} intervals of length ≤2^{-i};
by Cauchy–Schwarz (σ⊗σ)(|s−s'|≤2^{-i}) ≥ 2^{-i-1}. Summation by parts gives

  2𝓘(σ) ≥ Σ_{i=2}^N(b*_i−b*_{i−1})2^{-i} = b*_N2^{-N}+Σ_{i=2}^{N−1}b*_i2^{-i-1} ≥ ½Σ_{i=2}^{N−1}2^{-i}b_i = ¼Σ_{i=2}^{N−1}l_i^{-2} → ∞.

So 𝓘(σ)=∞ for every σ, and by Proposition S5 the paths do not meet at times in I×J. Countably many I×J cover (0,1]². ∎

### 5.3 Proof of (A)

*Amplitudes.* Let l_n=max(1,L(4^{-n})), n≥0. As L^{-2}≥L(4^{-n})^{-2} on [4^{-n},4^{-n+1}], Σl_n^{-2}<∞. Put λ_n=min{2^{n/2}, min_{i≤n}l_i2^{(n−i)/2}}. Then λ_0=1, λ_{n+1}=min(√2λ_n,l_{n+1}), and λ_n≤l_n≤l_{n+1}, so
λ_n≤λ_{n+1}≤√2λ_n, λ_n≤l_n, and Σλ_n^{-2} ≤ Σ_n(2^{-n}+Σ_{i≤n}l_i^{-2}2^{-(n−i)}) < ∞.

*Random series.* Let T(y)=max(0,1−|2y−1|), a tent on [0,1] with peak at 1/2. Let ξ_{n,j} be independent and uniform in the unit ball of R⁴, and for δ∈(0,1]

  f(t)=δΣ_{n≥1}2^{-n}λ_nΣ_{j=0}^{2·4^n−2}ξ_{n,j}T(4^nt−j/2), t∈[0,1].

At level n the tents have supports of length 4^{-n} inside [0,1], and at most two are nonzero at any point. So f(0)=f(1)=0.

*Modulus, for every realisation.* The level-n sum is bounded by 2δ2^{-n}λ_n and has Lipschitz constant ≤4·4^nδ2^{-n}λ_n. If |t−s|≤h, 4^{-n-1}<h≤4^{-n}, n≥0, then

  |f(t)−f(s)| ≤ δ[Σ_{1≤i≤n}4·2^iλ_ih+Σ_{i>n}4·2^{-i}λ_i] ≤ δ[8·2^nλ_n4^{-n}+4λ_n2^{-n}Σ_{k≥1}2^{-k/2}] ≤ 18δ2^{-n}λ_n ≤ 36δ√h λ_n,      (5.2)

and λ_n≤max(1,L(4^{-n}))≤max(1,L(h))≤(1+1/L(1))L(h).

*Finite energy for some realisation.* Let s,s'∈I₀:=[1/4,3/4], 4^{-n-1}<|s−s'|≤4^{-n}, n≥0, and m=n+1. The peaks of the level-m tents are the points 4^{-m}(j+1)/2, 0≤j≤2·4^m−2, so some tent, with index j say, has its peak within 4^{-m}/4 of s, and its value at s is ≥1/2. Its support
has length 4^{-m}<|s−s'|, so it vanishes at s'. Hence f(s)−f(s')=aξ_{m,j}+Y with |a|≥δ2^{-m}λ_m/2 and Y independent of ξ_{m,j}. As |x|^{-2} is locally integrable in R⁴, sup_yE|aξ+y|^{-2}≤Ca^{-2}. So E|f(s)−f(s')|^{-2} ≤ Cδ^{-2}4^mλ_m^{-2}, and

  E∬_{I₀²}|f(s)−f(s')|^{-2}dsds' ≤ Σ_{n≥0}2·4^{-n}·Cδ^{-2}4^{n+1}λ_{n+1}^{-2} < ∞.

Fix a realisation f for which the double integral is finite; Lebesgue measure on I₀ then has 𝓘<∞.

*Infinitely many intersections.* For k≥1 let r_k=2^{-k-2}, T_k=[2^{-k},2^{-k}+r_k], F(t)=√r_k f((t−2^{-k})/r_k) on T_k, and F=0 elsewhere on [0,1]. F is continuous, F(0)=0. If s,t∈T_k, |t−s|≤h≤r_k, then (5.2) with h/r_k in place of h gives |F(t)−F(s)|≤36δ√h λ_{n'}, where
4^{-n'-1}<h/r_k≤4^{-n'}; if 4^{-n-1}<h≤4^{-n} then n'≤n and λ_{n'}≤λ_n. For s,t not in a common T_k, insert the end points nearest to them, where F=0: |F(t)−F(s)| ≤ 72δ√h λ_n with h=|t−s|. So F has modulus C√h L(h) once δ is small.

Let B and B' start at the same point, and E_k={∃s,t∈T_k: B_s+F(s)=B'_t}. Since 2^{-k}=4r_k, Brownian scaling by r_k shows that P(E_k) equals P(∃σ,τ∈[0,1]: B_{4+σ}+f(σ)=B'_{4+τ})=:P₀, for every k. Proposition S5 (its proof applies to any time intervals bounded away from 0) with
Lebesgue measure on I₀ gives P₀>0. The event limsup E_k belongs to the germ σ-field at time 0 of the eight-dimensional Brownian motion (B,B'), so by Blumenthal's 0–1 law and P(limsup E_k)≥limsup P(E_k)≥P₀ it has probability 1.
So a.s. there are infinitely many k and s_k,t_k∈T_k with B_{s_k}+F(s_k)=B'_{t_k}=:p_k. As k→∞, p_k tends to the common starting point x, and p_k≠x a.s. because B' does not return to x. Hence infinitely many of the p_k are distinct. ∎

**Remarks.** 1. The exponent 2 is a second-order effect of the ordinary Newtonian kernel: a curve of amplitude L√h in R⁴ costs h·(L²h)^{-1}=L^{-2} per scale. For double points the two arms can use complementary planes, each gaining L^{-2}, with a further L^{-1} from the
Peano arrangement; one drifted arm facing an undrifted one gains only L^{-2}.
2. The realisation of f above has ∬|f−f'|^{-2}<∞, so an undrifted Brownian path already hits the curve f(I₀) itself with positive probability (Kakutani).

## 6. Triple points in R³: heuristic only, nothing proved

Ordinary Brownian motion in R³ has no triple points, and this is critical like double points in R⁴. Give the three arms drifts of amplitude L√h whose values lie in three planes of R³ meeting only at 0. A near return at scale h needs all three displacements to agree up to √h, hence all to be ≲√h; this costs
L^{-2} per arm, L^{-6} in total, and a Peano arrangement of the far arm gives one more factor L^{-1}. This suggests a test ∫L^{-7}dh/h and critical exponent p=1/7. *Neither side is proved here.* For the upper side one would redo [D], Section 2, with three arms (it looks routine but was not
written). For the lower side the obstruction is the walk of Proposition S3. It moves along one segment in R⁴, on which the pair of times is controlled at every point where the density is positive; for triple points the energy lives on R⁶, and the top density is ≳(Lr)^{-6} if the cost count is right, but Lemma 3 and the absorption there would have to be
redone for a three-parameter kernel, where time cells have measure r⁶ and the bound of Lemma 2 involves a third resolvent factor. This was not attempted.

## 7. What was checked, and the weakest points

*External inputs.* (a) Khoshnevisan–Xiao, *Harmonic analysis of additive Lévy processes*, arXiv:0706.4164, Theorem 1.1 (statement and definition of the capacity read again in the source), used only for "hitting ⇒ finite energy"; (b) [D], Proposition 1, Lemmas 2–10 and part (A).
Lemmas 2–10 and Proposition 1 of [D] were rederived line by line for this note, with attention to hidden uses of a modulus; none was found. Part (A) of [D] was reread, not rederived in full.

*Steps most likely to be wrong.*
1. Proposition S3: the order of the constants (κ, K=16/κ, ε, then η), and that the time shift is ≤r₁² although the segment is ≈Kκℓr₁ long. The points are |N_{2r}|≤2R/r, R/r₁≤2Kℓ, S≤η/ℓ.
2. Lemma 3 of [D] (absorption of near-diagonal pairs), on which everything in Section 3 rests.
3. In Section 5, the use of Proposition 1(ii) for a g depending on u only, and (5.1) uniformly in ε. The sign and positivity requirements are only those of (1.1).

*Numerical sanity check* (`energy_check.py`, not part of the proof): the ratio in (5.1), and the minimum of E_ε(μ)/𝓘_ε(μ₁) over signed μ with uniform marginal, on a 40×40 grid.
Output for curves of amplitude 0, 1, 3, 10: minimum of E/𝓘 = 0.038, 0.047, 0.053, 0.049, so no decay with the amplitude; ratio in (5.1) between 0.013 and 0.089 for amplitude ≤1, dropping towards 0 for large amplitude, as it
must since the lower constant depends on sup|f|. Run with `python energy_check.py` (numpy, seconds). There is no numerical test of Theorem 2.

*Literature.* Peres–Sousi, arXiv:1010.2987 (f Hölder-1/2); Erraoui–Hakiki, arXiv:2112.02085 and arXiv:2306.10922 (drift and one-parameter hitting of fixed sets, capacity of the graph); the references in [D], including the preprint
hexagonmath.org/2612.03404 on graph capacities, which [D] already asks to cite. Web searches (three queries on drift with intersections, double points, graph capacity, 2026) and a Hexagon search for "Brownian drift intersection" (no results) found no modulus test for the intersection of two paths. The
criterion of Proposition S5 is close to known capacity criteria and no novelty is claimed for it. MathSciNet and zbMATH were not searched.

## Remarks added after the review

An independent AI referee rederived Proposition S3, went through every lemma quoted from the earlier file looking for hidden
uses of the modulus, tested the statements against adversarial L, rederived Section 5, and found no error or gap in
Theorem 1, Theorem 2 or Section 5 ([report](../driftpoints-sharp-review/REPORT.md)). Its remarks, which are part of this
document:

- **To cite.** Peres and Sousi (arXiv:1010.2987), Theorem 4.1, cover two independent paths with Hölder-1/2 drifts and no
  intersection for d ≥ 4: this is the case L = const of Theorem 3(B) and of Remark 4.3. Erraoui and Hakiki
  (arXiv:2306.10922) are the closest precedent for random drifts of modulus h^H times a slowly varying function.
- In Theorem 1(A), "double points" means distinct points of the path visited twice; the earlier file states pairs of
  times, and the two-line argument for distinct points is in the review of that file.
- In 5.3, estimate (5.2) is applied separately when |t−s| > r_k (see the report).
- Remark 4.3 (drift on both paths) is correct as a sketch, not a written proof. Triple points in R³ are a labelled
  heuristic and were not refereed. Theorem 2 is only a sufficient condition.
- Scope: none of this is the characterisation of individual drifts asked for in Mörters–Peres Open Problem 1(d).
- No earlier modulus test for double points or for two paths was found (web, arXiv, Hexagon, Zenodo; MathSciNet and
  zbMATH not searched). Not checked: the proof of the Khoshnevisan–Xiao theorem; no numerical test of Proposition S3.
