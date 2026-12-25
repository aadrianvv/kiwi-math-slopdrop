# Referee report on `spangaps/PROOF.md`

*AI-generated independent check, 25 December 2026. Not a journal peer review.*

## Verdict

| Claim | Verdict |
|---|---|
| H = max Span is not isolated in Span | **Correct**, and already known: it is contained in Proposition 3.3 of the source paper (Span is a.s. perfect). The note does not say so and should. |
| Gaps accumulate at H from the left | **Correct** |
| Open Problem 3.8(2) (finitely many closed intervals?) | **Correct: no**, almost surely not |
| Open Problem 3.10(1) (finitely or infinitely many gaps?) | **Correct: infinitely many**, almost surely |

I rederived every display and lemma by hand, assuming an error, and found no gap. The remarks at the end concern attribution and exposition only.

## 6. The source (read from the arXiv LaTeX of 1506.02021, last version, July 2017)

Definition: "Span(d) := {t−s; B^d_t = B^d_s for some 0 ≤ s ≤ t}. … Note that we allow loops to have zero duration", and Span^{[0,u]}(d) is the same with t ≤ u.
So lag 0 belongs to the set, and the endpoints s = 0, t = 1 are allowed. The note uses the same definition.

> Open problem 3.8. (1) Is the random set Span^{[0,1]}(1) the closure of its interior almost surely? (2) Is the random set Span^{[0,1]}(1) a disjoint union of finitely many closed intervals almost surely?

> Open problem 3.10. (1) Is the random set [0,1] \ Span^{[0,1]}(1) a disjoint union of finitely many open intervals almost surely or infinitely many open intervals almost surely? (2) What is the distribution of the longest of the intervals (O_k)? (3) More generally, what is the distribution of the ranked lengths of the intervals (O_k)?

Already in the source: compactness (Prop. 2.1); Span contains [0,R], R the longest complete excursion at any level (Lemma 3.1 and the display opening Subsection 3.2); [0,ε] ⊂ Span for some ε > 0 a.s. (Cor. 3.2);
Span^{[0,1]}(1) is a.s. **perfect** (Prop. 3.3); for each k, at least k nondegenerate components with positive probability (after Example 3.7). The last fact does not give infinitely many components.
H < 1 is immediate from B_1 ≠ 0. The theorem answers 3.8(2) and 3.10(1) as posed. "Intervals" there may be degenerate; the argument allows this (point 8).

The repository note `brownian-spans-invariance-occupation.md` claims 3.8(1) (yes) and says in its §5 that it does not assert a finite or infinite number of components. There is no conflict, and the text under review does not use it.

## 7. The structure at the maximal lag

On {B_1 > 0}: for h > H, f_h has no zero, so it has one sign on [0,1−h]; f_h(0) = B_h is continuous and nonzero on (H,1] and positive at h = 1. So f_h > 0 for h > H, hence f_H ≥ 0, and f_H has a zero since Span is closed.
"Touches from above" is therefore right on {B_1 > 0}; {B_1 < 0} follows by B → −B.
Zeros far from a\*: f_H has a positive minimum on {|a−a\*| ≥ r/8}. For h slightly below H the domain grows to [0,1−h]; the new points a ∈ (1−H,1−h] lie within H−h of 1−H, which is at distance ≥ 2r from a\*, so uniform continuity covers them.
The second bullet in the definition of 𝒜 records this, and it is used exactly where it is needed: every zero of f_h, h ∈ (H−δ,H), lies within r/8 of a\*, hence in the window |v| ≤ R/8+1. Then t = v−w ≥ −(0.225R+1) > −T/4 for large R. So a local "good" lag is a true gap. **Correct.**

## 8. Counting components

If Span were a finite union of closed intervals, the component of H would be {H} (then H is isolated) or [c,H] with c < H (then (c,H) ⊂ Span). Both are excluded. If [0,1] \ Span were a finite union of intervals, so would be Span. **Correct.** It holds with probability one, so the "a.s. finite or a.s. infinite" alternative is settled.

## §1 (facts from absolute continuity)

* **(1a)** The Cameron–Martin function is 0 on [0,p₁′] and 1 on [c,1]. For h ≥ h₀ and a ∈ I₁, a+h ≥ p₁+h₀ ≥ c, so the shift is exactly ξ; on I₂ it is 0. Rationals with c−p₁ ≤ h₀ < H exist because c can be taken close to a₁ (p₁ < 0 is harmless if a₁ = 0).
  On the event, H is the largest h ≥ h₀ with a zero in I₂, so it does not depend on ξ, and ξ = −min_{I₁∩[0,1−H]} f_H. At most one ξ for each B. Correct.
* **(1b)** f^κ_h = f_h + κh; H^κ is the largest h with g(h) ≤ −κ; g(H^κ) = −κ. As f^κ_{H^κ} ≥ 0 has one zero on a nondegenerate interval, max f^κ_h > 0 for h near H^κ, so non-span means g(h) > −κ. An isolated H^κ is a strict local minimum of g; these have countably many values. Correct. (Also Prop. 3.3 of the source.)
* **(1c)** If a\* = 0 then H is the last zero of B, and the pre-H bridge and the post-H meander are independent given H. Near their starts they are absolutely continuous with respect to W and Bes(3). The pair (W,R) is a Feller process from (0,0), so the 0–1 law applies. The time reversal is right: f̃_h(a) = f_h(1−h−a). Correct.

## 5. The reduction in §2

* Windows: iε ≥ 2r−ε, (i+j)ε ≤ 1−2r, and the two windows [iε±r], [(i+j)ε±r] are at distance ≥ 2r−ε ≥ r. So X and Y are independent two-sided Brownian motions, and D = X(R) − Y(−R) + N with N independent of (X,Y), Var N ≥ r/ε. The conditional density of D is ≤ (2πr/ε)^{−1/2}.
* a\* = (i+v\*)ε, a\*+H = (i+j+t\*)ε with v\* ∈ [0,1), t\* ∈ [0,2). So |D| ≤ 2K.
* b−a ≥ H as soon as t ≥ v+1, because H < (j+1)ε. S⁺ uses the pair (2+v,3+t); S⁻ uses the pair (−3−t,−2−v), for which the time difference is 1+t−v ≥ 1. Both give the constant 4K after replacing X(2)−Y(3), respectively X(−3)−Y(−2), by 2K. The range T = R−3 is right.
* x⁺, y⁺, x⁻, y⁻ are increments of X on [2,R], Y on [3,R], Y on [−R,−2], X on [−R,−3]; 𝒢 uses X on [−3,2] and Y on [−2,3]. All disjoint. **The independence is exact**, for the four processes and from 𝒢.
* S, K and "w is good" are functions of (X,Y), so integrating out D first is legitimate.
* Lags: h = (j−w)ε satisfies H−δ < H−(w+1)ε < h ≤ H−wε. If w is good then f_h has no zero near a\* and h is a gap in (H−δ,H).

## 9. The first moment

For fixed (r,δ) the event 𝒜 is covered exactly by ≤ (1/ε+1)² cells (one per value of (⌊a\*/ε⌋,⌊H/ε⌋)), and 𝒜_{ij} ⊂ {|D| ≤ 2K} ∩ S ∩ {no good w ∈ [2,ρR]}. So
P(𝒜) ≤ C ε^{−2} · ε^{1/2} · E[K·P(S, no good w | 𝒢)] with T^{−3/2} ≈ (ε/r)^{3/2}: total C_r(E[K⁴;K>k₀] + k₀θ(R)). P(𝒜) does not depend on ε. Let ε → 0, then k₀ → ∞. Only countably many pairs (r,δ) are needed. **Correct**; no independence between cells is used or needed.

Conditioning on survival: P̃ = P(·|S) is not a product measure across scales, and the text does not claim it is. It uses P̃(G_k | ℱ_{t_k}) ≥ c₂ on {k regular}, with G_k ∈ ℱ_{t_{k+1}}, and orthogonality of the martingale differences 1_{G_k} − P̃(G_k|ℱ_{t_k}). This is valid for any probability measure on the filtration.

## 10. The exponent, and §3

U = x̄−x, V = v₀+y−x̄ is planar Brownian motion in the quadrant (angle π/2), reflected on u = 0 in direction (1,−1) and killed on v = 0. For h = r^α sin(αθ), (∂_u−∂_v)h = 0 at θ = π/2 gives tan(απ/2) = −1, so α = 3/2, and h > 0 on 0 < θ ≤ π/2.
The coordinator's "angle 2π/3" is the Dirichlet wedge in which r^{3/2}sin(3θ/2) is the positive harmonic function, but the domain here is the quadrant with an oblique condition on one side; no linear change of variables is involved. Survival is of order h(z)T^{−3/4} per side, T^{−3/2} for two sides.

* **(3.0)** ∂_uh = (3/2)Im ζ^{1/2}, ∂_vh = (3/2)Re ζ^{1/2} (from ∂_v = i d/dζ), equal at arg ζ = π/2. ∇h grows like |z|^{1/2}, so the stochastic integral is a true martingale. The second derivatives of h are singular only at the corner, which is approached only at the killing time.
* **(3.1)** Correct. h(z) ≥ c v|z|^{1/2} settles |z| ≥ ¼. After σ_1 < ½ the strong Markov property costs C V ≤ C h. If σ_1 ≥ ½, one dyadic level lasts c2^{−m/2}, which is c2^{3m/2} units ρ_m²; the bound Σ 2^{3m/2}exp(−c2^{3m/2}) < ∞ is right. If c2^{−m/2} < 2ρ_m² only boundedly many m occur, and survival for a further time ≥ ½ ≥ ρ_m² is still available, so the first factor remains valid.
* **(3.2), (3.3)** ½Δ(h|z|²) = 2h + 2z·∇h = 5h (Euler, degree 3/2), and (∂_u−∂_v)(h|z|²) = −2vh ≤ 0 on u = 0. Correct.
* **(3.4)** Correct. min y ≥ −v′ is independent of x, and P(min y ≥ −v′, max y ≥ λ√s) ≤ v′/(λ√s) is gambler's ruin. The split |Z′| ≷ √s and (3.0), (3.1) give s^{−1/2}. The hypothesis |z| ≤ √s is not even needed.
* **(3.5)** E[h(Z_τ)x̄(τ);S_τ] = E∫h dx̄ by the product rule. ½Δ(hv) = ∂_vh and (∂_u−∂_v)(hv) = −h on u = 0. The part s < v₀² gives v₀^{5/2} = C v₀h(0,v₀) ≤ C√τ h. Correct.

## 1. Lemma 2 (late violations)

Correct. A violation at t = t′+3 reads y(t′) ≤ x(t′+3τ+1) + X(2) − Y(3) + 2K, hence V(t′) ≤ 8K + x(t′+3τ+1) − x̄(t′) ≤ O_q. Because x̄ is nondecreasing, V(s_q+7τ) ≤ 2O_q; the state change over the interval is ≤ 2O_q.
"First such interval while alive" is decided at time s_q+7τ, which is ≤ T/4+7τ ≤ T/2 because τ ≤ T/200. So the Markov property and (3.1) give survival cost C T^{−3/4}h(Z) ≤ C T^{−3/4}O_q(|Z(s_q)|+O_q)^{1/2}.
Only one interval per block is used, so there is no sum over ~s_i/τ intervals, only the factor (1+log(s_i/τ))^{1/2} from the maximum O\*. The increments after s_i are independent of 1{alive at s_i}Z_{s_i}. Expanding, O\*(|Z_{s_i}|+osc+O\*)^{1/2} has expectation ≤ C√(τ(1+log(s_i/τ)))·E[1_alive(|Z_{s_i}|^{1/2}+s_i^{1/4})], since O\* has moments ≤ C√(τ(1+log)) ≤ C√s_i. The hypothesis |z₁| ≤ √T/2 is not used.
The heuristic reason it works: staying alive forces V ~ √s_i at time s_i, a violation needs V ≲ √τ, and re-survival costs h, linear in V. So the relative cost is √(τ/s_i).

## 2. Lemma 3 (c₂ independent of L)

Correct. c₂ = c₁(A,a)·½c²·(universal constants): the numerator h(z₁⁺)h(z₁⁻) ≍ (A√τ)³ and the denominator h(Z_τ⁺)h(Z_τ⁻) ≤ C(A√τ)³ do not see L. The block after τ is [τ,5τ], not [t_k,t_{k+1}].
L enters only through "L ≥ 20" and through which k are used. In (5.2) the violations are excluded up to T/4, again without L.

I checked the design in units of √τ, a′ = a/8 ≤ 1/8:
* x̄ grows by ≤ a′ on [τ,5τ], so V ≥ a−2a′ > 0: survival is deterministic. (5.1) holds: U ∈ [4A−a′,6A+2a′], V ∈ [8A−2a′,9A+a′] up to small errors.
* Middle: for 1 ≤ p ≤ 2, −A+4A(p−1) − [A−4A(2−p)] = 2A; the other two ranges also give at least 2A, minus 2a′. At p = 1 and p = 2 the bounds match.
* Positions 0..2τ: X(t+w) ≤ −3A+a′ against Y ≥ −5K. The same for the negative side: I checked that (X,Y)(t) → (−Y,−X)(−t) swaps the ± processes, preserves S and maps t to −t−w.
* Positions 2τ..5τ+3: Y ≥ 7A, so x must rise by ≥ 9A in time ≤ 3τ+3; Cauchy–Schwarz with E[h²] ≤ C(A√τ)³ is right.
* Positions ≥ 5τ+3: the total relative contribution is ≤ C(1+log A)^{3/2}/A (at most C(1+log A) early blocks of size (1+log A)^{1/2}/A each, plus a convergent tail). This is ζ(A) → 0 with universal constants, so A₀ is universal.
* Applying (3.2) from z₁ needs T ≥ CA²τ. The number of discarded k depends on A only, as stated.

## 3. Order of constants in §6

θ → (A,a) with η(A,a) ≤ θ² → c₂(A,a) → L with η′(L) ≤ θc₂/16 → R → ∞. This is consistent: η is uniform in k, T, L (Lemma 1 uses only time t_k ≤ T/2); c₂ does not depend on L; η′(L) = C((1+log L)/L)^{1/2} has a universal C.
P̃(≥ n/2 regular) ≥ 1−2θ²; the martingale fluctuation is ≤ c₂n/4 with probability 1−O(1/(c₂²n)); #Λ_k < c₂n/8 with probability ≥ 1−θ/2. So some G_k \ Λ_k occurs with probability ≥ 1−2θ²−θ−o(1). G_k ∈ ℱ_{t_{k+1}} holds since t_{k+1}/2+3t_k+1 ≤ t_{k+1} for L ≥ 20. All lower bounds on t_k depend on (k₀,A,a,L) only, so the result is uniform on K ≤ k₀.

## 4. Displays (3.1), (3.4), (3.5)

Rederived above; all correct.

## 11. Numerics (floating point, sanity only)

`check_exponent.py` (100000 paths, V₀ = 20, exact step maxima of x; seconds):
local survival exponents 0.679, 0.713, 0.731, 0.725, 0.743, 0.750 at s = 800,…,25600; P(S_s)s^{3/4}/h₀ → 0.59; E[h(Z_s);S_s]/h₀ = 1.02–1.06 (killing is tested at integer times only, which biases it upward); the ratios in (3.4) and (3.5) stay bounded (0.66–0.73 and 0.41–0.27).

`check_gaps.py` (own code and seed; seconds):

| N | samples | mean gaps below H | median | within 0.1 of H | length ≥ 0.001 | dyadic shells below H with a gap |
|---|---|---|---|---|---|---|
| 1000 | 60 | 3.2 | 2 | 1.8 | 3.2 | 59/180 |
| 3000 | 60 | 5.4 | 4 | 4.3 | 3.1 | 135/300 |
| 9000 | 40 | 10.7 | 6 | 7.8 | 3.2 | 113/240 |
| 27000 | 12 | 19.1 | 17 | 14.8 | 2.8 | 55/96 |

The author's means are 4.4, 5.3, 10.4, 16.7 (they also count the gap above H, so subtract about 1). The totals grow with N, gaps of a fixed length do not, and a dyadic shell (H−2m,H−m] contains a gap with frequency about ½, not decaying. All of this agrees with the theorem. Run: `python check_exponent.py; python check_gaps.py` (numpy).

## Remarks for the author (none affects correctness)

1. Cite Proposition 3.3 of the source for "H is not isolated"; keep (1b) as an alternative proof. The new content is the accumulation of gaps.
2. S^± is {V ≥ 0 on [0,T]}, while S_s = {κ > s}; they agree up to a null set. Say so.
3. In (5.2) state the total (1+log A)^{3/2}/A explicitly.
4. Drop the unused hypotheses |z₁| ≤ √T/2 in Lemma 2 and |z| ≤ √s in (3.4), or say that they are not needed. In Lemma 2 say explicitly that s_q+7τ ≤ T/2 because τ ≤ T/200.
5. In (3.1) say that for the exceptional m the time ρ_m² is still available because survival continues for at least ½.
6. The "dimension ½" remark in §7 is a heuristic. It is labelled so and must not be quoted as a result.

## Literature (25 December 2026)

No earlier answer found. Searched: general web; web restricted to hexagonmath.org, zenodo.org and arXiv; arXiv API (span set, spans in, horizontal chord, chord set, with Brownian); OpenAlex and Semantic Scholar (one citing work each, the same paper on self-intersection local times of fractional Brownian motion); Crossref; zbMATH Open (only the paper itself); Zenodo API.
Neighbours, not answers: a December 2026 Zenodo record (25025465, "All projections of Brownian double times have the full dimension") on Conjecture 4.3 and Open Problem 4.4 of the same paper, known to me only from a search summary; Pitman–Tang on patterns in Brownian motion (1411.0041); deterministic chord sets (Hopf; arXiv:2303.12820, 1507.00871, 2601.14120).
Not reached or not possible: MathSciNet, Google Scholar, a full-text search of hexagonmath.org (its search page is closed to automated use). The Zenodo API has only coarse full-text search. Absence of a hit is not proof of priority.

## Not checked

The published Annales version against the arXiv source (numbering 3.8, 3.10 was computed from the arXiv LaTeX); the proofs in the earlier repository note on 3.8(1); numerical values of any constants; a direct simulation of the Proposition (ii) under the two-sided conditioning.
