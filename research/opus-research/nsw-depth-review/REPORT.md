# Referee report on `nsw-depth/PROOF.md`

*AI-generated review of an AI-generated draft. Not peer reviewed.* Nothing in `nsw-depth/` was changed.

## Verdict

| Claim | Verdict |
|---|---|
| 1. Π ≥ 1/e for −1 ≤ s ≤ 0, best dimension-free constant | **Correct.** Not optimal in fixed dimension: Π ≥ ((d+1)/(d+2))^{d+1} > 1/e by a shorter argument (R1) |
| 2. Π ≥ (α/e)^α/Γ(α) ≥ 1/(e\|s\|) for −∞ < s ≤ −1 | **Correct** |
| 3. m_d(s) attained and > 1/(d+1) for −∞ < s < 0, d ≥ 2 | **Correct** (no explicit gap, as stated) |
| 4. inf Π = 1/(d+1) for s = −∞, not attained for d ≥ 2; m_d(s) → 1/(d+1) | **Correct** |
| 5. Equality in (iii) iff s = 1/m | **Correct** under the usual convention P(A)P(B) > 0; can be sharpened (R2) |

I found no error and no gap in the proof. The only required change is to the credits (R3).

**Problem 2 as printed: answered.** The survey does not define "non-trivial"; the trivial bound is 1/(d+1). For each fixed finite
s ≤ −1 the answer is yes. For one bound covering all s ≤ −1, or s = −∞ (which the survey's definition allows), it is no. Both readings
of "for all s-concave measures with s ≤ −1" are covered. Exact constants stay open, and Problem 2 does not ask for them.

**Problem 1 as printed: answered** (is there a P with equality? iff s = 1/m). With R2 the reading "is the bound the infimum?" is answered too.

**Novelty.** I found neither the statements nor the problem's solution elsewhere, but Claim 1 is close to known work.
* arXiv:2607.16924 (Myroshnychenko, Ryabogin, Tatarko, Yaskin, *The Spherical Grünbaum Inequality*, July 2026) is, after gnomonic projection, a
  special case of s = −1, at **the same point x₀** and with a **better constant**. The draft does not cite it.
* Claim 1 is also a few lines from Grünbaum's theorem (R1). Its novelty is the observation, not the difficulty.
* Claim 2 (tilt and convex-order comparison), Claim 3 and above all Claim 4 (staged measure) are the more substantial parts; no precursor found.
* Two sources behind bound (iii), Bobkov 2010 and Caplin–Nalebuff 1991, could **not be read** (see "Literature"). Novelty is therefore "not found", not "established".

## Source, verbatim (arXiv LaTeX source of 1809.10925, macros expanded)

> **Definition.** We say that P ∈ Prob is an s-concave measure for −∞ ≤ s < ∞, if P(λA + (1−λ)B) ≥ { min{P(A), P(B)} for s = −∞; P(A)^λ P(B)^{1−λ} for s = 0;
> (λP(A)^s + (1−λ)P(B)^s)^{1/s} otherwise }, for all non-empty Borel sets A, B ⊆ ℝ^d and λ ∈ [0,1].

> As noted by Bobkov (2010), if P is not a Dirac measure, then s ≤ 1. Further, a measure P ∈ Prob is s-concave with s ≤ 1/d if and only if P has a density f that is supported on
> an open convex subset U of ℝ^d and that is s_d = s/(1−ds)-concave […]

> **Theorem.** The following inequalities hold true:
> (i) For any P ∈ Prob, (1 + sup_{x∈ℝ^d} P({x}))/2 ≥ Π(P) ≥ 1/(d+1).
> (ii) For P ∈ Prob uniformly distributed on a convex body, 1/2 ≥ Π(P) ≥ (d/(d+1))^d > e^{−1} > 0.367.
> (iii) For an s-concave measure P ∈ Prob with −1 < s ≤ 1, 1/2 ≥ Π(P) ≥ { e^{−1} for s = 0; (1/(s+1))^{1/s} otherwise }.

> As noted by Grünbaum (1960, Section 4), the lower bounds in parts (i) and (ii) are sharp. In part (i) it is enough to take the uniform distribution in the vertices of a simplex in ℝ^d. For part (ii) one takes the uniform distribution on the simplex in ℝ^d.

> **Problem.** Are the lower bounds in part (iii) of Theorem [maximum] sharp? That is, does there exist an s-concave probability measure P with equality on the right hand side of [(iii)]?

> The lower bounds in parts (i) and (ii) […] were proved by Neumann (1945) for d=2. In full generality, part (ii) was proved independently by Grünbaum (1960), and Hammer (1960). Part (iii) can be found in Caplin and Nalebuff
> (1991, Proposition 3), see also Bobkov (2010, Theorem 5.2). As discussed by Bobkov (2010), the condition s > −1 implies the existence of the expectation E X of X ∼ P. Actually, in all three parts of Theorem [maximum] in the proofs it is
> shown that D(E X; P) is never smaller than the given lower bounds.

> **Problem.** Is there a non-trivial lower bound for Π(P) for all s-concave measures with s ≤ −1?

The draft quotes these faithfully. Read literally, the definition fails for s > 0 whenever P(A) = 0 < P(B), even for uniform measures; the draft
says so and uses the standard convention. For s ≤ 0 there is no difference.

## Recommended changes, in full

**R1. Shorter proof and better constant in Claim 1.** *For −1 ≤ s ≤ 0 and affine hull of dimension at most d: Π(P) ≥ ((d+1)/(d+2))^{d+1} > 1/e.*

*Proof.* P is (−1)-concave; let its hull have dimension k ≥ 1 (Π = 1 if k = 0), with density g^{−(k+1)}, g convex. Let K = {(t,y) ∈ (0,∞)×ℝ^k : t g(y/t) ≤ 1}. The perspective of g is
convex, so K is convex. Substituting y = tx, |K| = ∫∫_{t ≤ 1/g(x)} t^k dt dx = 1/(k+1), and for a convex A the part of K over A has volume P(A)/(k+1). A convex set of
finite positive volume is bounded, so K has a centroid (t₀,y₀) with t₀ > 0. Put x₀ = y₀/t₀. A halfspace {⟨x,u⟩ ≥ a} ∋ x₀ corresponds to {⟨y,u⟩ − at ≥ 0}, which contains the centroid, so
Grünbaum's inequality in ℝ^{k+1} gives P(H) ≥ ((k+1)/(k+2))^{k+1}. This decreases in k, and (1+1/n)^{−n} > 1/e. ∎

* It gives an explicit gap in Claim 3 for s ≥ −1: in d = 2, 27/64 ≈ 0.422 against 1/3.
* At the point x₀ the constant is sharp in every d. Take the equality cone of Grünbaum's inequality in ℝ^{d+1}, put the origin on the relative boundary of its critical section, and let {t = 0} be a
  supporting hyperplane there. My searches reach exactly these values at x₀: 0.4444 = 4/9 for d = 1 and 0.4219 = 27/64 for d = 2.
* It is probably not sharp for Π. For s = −1, d = 2 the smallest Π found was 0.4445 ≈ (d/(d+1))^d. Small search, evidence only.

**R2. Complement to Claim 5.** Let c_s = (1+s)^{−1/s}. *If 0 < s < 1 and 1/s is not an integer, then inf Π(P) over all s-concave P in all dimensions is attained and strictly larger than c_s.*

*Proof.* The affine hull has dimension k ≤ 1/s, so finitely many k occur. For each, take a minimising sequence. The measures are (−1)-concave, so Section 3 of PROOF.md gives, after affine maps, L¹ convergence and a.e. convergence
(along a subsequence) to a full-dimensional density. Concavity of f_n^{s_k}, s_k = s/(1−ks) > 0, on the support passes to the limit (for s = 1/k the densities are normalised indicators, and so is the limit). So the minimum is attained, and by Corollary 4 it is not c_s. ∎

Together with Claim 1, c_s is the infimum over all dimensions exactly for s = 0 (not attained) and s = 1/m (attained by the m-simplex).

**R3. Credits (needed).** Cite arXiv:2607.16924. Its Theorem 1.1 says σ(K∩u⁺) ≥ (1−1/n)^{n−1}σ(K) for u ⊥ the centroid of a spherically convex body K ⊂ S^{n−1}. By its equations for the gnomonic projection, with d = n−1, σ becomes the density
(1+|x|²)^{−(d+1)/2} on a convex set, i.e. s = −1 with g = (1+|x|²)^{1/2}, and the centroid becomes ∫x g^{−(d+2)}/∫g^{−(d+2)}, which is the x₀ of Claim 1. Its constant (d/(d+1))^d is better than 1/e and than R1 for this subclass.
Its proof uses the solid cone over K, so the lift is already there in this case. It does not treat general g, 1/e for all s ≥ −1, or s < −1.
Also mention Brunel–Ohta–Serres (arXiv:2408.15030), who prove the barycentre bound for negative N < −1 (N = 1/s) and note the link with Tukey depth.

**R4. Cosmetic.** Say after Theorem 1 that the point x₀ is not the barycentre, which need not exist. In x-space x₀ is the barycentre of (g+λ)^{−(d+2)}, with λ = 0 for α = 1; this
explains why there is no conflict with the failure of the barycentre inequality for s ≤ −1.

## Step-by-step verification

**(a) Lift and Claim 1.**
* For s = −1/α, s_d = s/(1−ds) = −1/(d+α), so f = g^{−(d+α)} with g convex: agrees with the survey's density criterion. For s = −∞ the exponent is −1/d.
* ∫₀^∞ t^{d+α−1}e^{−tg}dt = Γ(d+α)g^{−(d+α)}, and dy = t^d dx gives the joint density t^{α−1}e^{−tg(y/t)}/Γ(d+α), total mass 1. ✓
* t g(y/t) is jointly convex on t > 0 with value ∞ outside the cone over dom g; φ extended by 0 to t ≤ 0 is log-concave. ✓
* Means: for α = 1 the lifted density is integrable and log-concave on ℝ^{d+1}, hence exponentially decaying, so E T and E|Y| are finite. X itself may have no mean; that is harmless. For α < 1 only the mean of the tilted Q is used. ✓
* {⟨x,u⟩ ≥ a} ↔ {W = ⟨y,u⟩ − at ≥ 0}, and W(t₀,y₀) = t₀(⟨x₀,u⟩ − a) ≥ 0, so {W ≥ E W} ⊂ {W ≥ 0}. ✓
* Lemma 0: F(W) is uniform since W has a density; Jensen for −log F with values in [0,∞] is legitimate. ✓
* s ∈ [−1,0] reduces to s = −1 by monotonicity of the classes, so the case α > 1 is never needed. s = 0 is included; lower-dimensional P are treated in their hull. ✓

**(b) "Best constant".** The precise statement is: for every s ∈ [−1,0] no constant above 1/e works in all dimensions. The witnesses are uniform measures on d-simplices. They are 1/d-concave and therefore s-concave for **every** s ≤ 1/d, in particular for s ≤ 0,
so no limit or product argument is needed. The d+1 halfspaces {β_i ≥ 1/(d+1)} cover ℝ^d and each has mass (d/(d+1))^d. ✓

**(c) Claim 2.** Rederived.
* L(t) = ∫φ(t,y)dy is log-concave, finite, bounded and integrable. The argument at both ends is right; t^{α−1}L integrable rules out L nondecreasing. ✓
* N(λ) = λ^{1−α}Λ(λ) is positive and tends to 0 at 0 and ∞, so it has an interior maximum, where λE_Q T = 1−α. ✓
* dP̂/dQ ∝ t^{−(1−α)}e^{λt} = const·h(T/τ), h(r) = r^{−β}e^{βr}, β = 1−α, min h = h(1) = e^β. ✓
* Comparison: S = T/τ has mean 1 and log-concave survival function G with G(0) = 1. log G(r)+r is concave and 0 at 0, so G−e^{−r} changes sign at most once, from + to −; equal means give E(S−x)₊ ≤ E(𝓔−x)₊ for all x, and
  E(x−S)₊ ≤ E(x−𝓔)₊ follows. h is convex with h′(1) = 0, so Tonelli applies to nonnegative terms and E h(S) ≤ ∫r^{α−1}e^{−αr}dr = Γ(α)α^{−α}. This is the convex order S ≤ 𝓔. ✓
* P(H) ≥ e^{−1}·e^{1−α}·α^α/Γ(α) = (α/e)^α/Γ(α). ✓ There is no further optimisation in λ; λ is fixed by the stationarity condition.
* κ(α) ≥ α/e from Γ(1+α) ≤ 1 and (α/e)^α ≥ 1/e on [0,1]. ✓ Numerically κ is increasing with maximum κ(1) = 0.3679 ≤ 1/2, so there is no conflict with d = 1.

**(d) Claim 4.**
* Convexity: F is the concave envelope of functions on slices, hence concave on the whole of [0,t_{d+2}]×Δ. There are no stage boundaries to glue, because the stages are only a bookkeeping of regions. exp(−F/d) is convex, its perspective (r,z) ↦ rE(z/r) is
  convex, and g is the perspective composed with the linear map x ↦ (Σx_i,(1,x)). The domain is convex. So the density g^{−d} is genuinely (−∞)-concave, and with exponent d+α it is (−1/α)-concave. ✓ Bounded support away from 0 makes it a probability density. ✓
* Jacobian: r^{−(d+α)}r^{d−1}dr = t^{α−1}dt with t = 1/r. ✓
* f_j ≤ F on stage j, and F ≤ f_j+δb for t ≤ δt_{j+1}: the weight σ on later slices satisfies σt_{j+1} ≤ t; 0 ≤ f_k ≤ b; f_k ≤ f_j for k ≤ j. ✓ This also covers f_{d+1} = f_{d+2} = f_d and the first stage.
* Masses N ≤ M_j ≤ e^{δb}N + log(1/δ)e^b|Δ|; limits in the order N → ∞, then δ → 0, for fixed A, and finally A → ∞. The order is consistent, since b, |Δ|, a_A do not depend on N or δ. ✓
* Covering: if x ∉ H_j for all j ≥ 1 then r < (r+R)/2, so x ∈ H_0. The halfspaces are closed, every x lies in one of them, and D(x) ≤ P(H_j). ✓ The three cross terms are estimated correctly (θ_j > 1/(2d) for r ≥ R; t < 2d·t_{d+1} on the last stage).
* Not attained: a full-dimensional convex measure has a density, so Lemma 6 applies; otherwise Π ≥ 1/d. ✓ Discrete measures attaining 1/(d+1) are not convex measures.
* s → −∞: P_α → P_0 in total variation and m_d is monotone in s. ✓

**(e) Claims 3 and 5.**
* Lemma 5 (ray basis): the perturbation argument is complete, including p(x,u) = 1. A minimal positive relation makes any k of the k+1 vectors independent. ✓
* Lemma 6: k = d is forced and the pairwise intersections are null. The matrix (W_j(p_i)) has zero row sums, positive diagonal and strictly negative off-diagonal entries (this uses d ≥ 2), so a positive left null vector exists and gives x ∈ U. Contradiction. ✓ For d = 1 the lemma is false (Π = 1/2), and it is not claimed.
* Theorem 2: inf g_n > 0 ✓; John position ✓; growth G_n ≥ (|x|+d)/(2d) ✓; Blaschke selection for rational levels and a.e. convergence ✓. The dominating function (2d/(|x|+d))^{d+α} is integrable exactly because α > 0, which is where finiteness of s enters.
  Convergence is in L¹, hence in total variation, and Π is 1-Lipschitz for it, so no semicontinuity question arises. The limit is full-dimensional and s-concave. ✓
* Corollary 4: for −1 < s < 0, log(1+s) < s gives c_s < 1/e. ✓ For s = 0, equality would make every one-dimensional marginal in the ray basis exponential, bounded on one side, and Σλ_iW_i = 0 then bounds it on the other side: contradiction. ✓ For s > 0 the marginals
  have P(Z ≥ z) = (1−z)^{1/s}, and ω_i ≤ s/(1+s) summed over i gives k ≥ 1/s ≥ d ≥ k. ✓ In a fixed ℝ^d equality occurs iff s = 1/m with m ≤ d.

## Numerics (floating point; my own code, not using the draft's scripts)

Command: `python referee_depth.py 1` (then `python referee_depth.py 7 .2`), `python referee_staged.py`, `python referee_misc.py`; outputs in `*.out`.

* `referee_depth.py` (d = 2, computed in x-space, random search over piecewise-affine g on polygons, cones and the plane):

| α | min depth at x₀ found | min of Π found | κ(α) |
|---|---|---|---|
| 1 | 0.4219 | 0.4445 | 0.3679 |
| 0.8 | 0.4148 | 0.4421 | 0.3228 |
| 0.5 | 0.3739 | 0.4349 | 0.2420 |
| 0.2 | 0.2591 | 0.4113 | 0.1293 |

* `referee_misc.py`: d = 1, minimum at x₀ over random measures 0.4444, 0.4404, 0.4069, 0.2954 for α = 1, 0.8, 0.5, 0.2; d = 3, Monte Carlo on 20 measures each, 0.422, 0.355, 0.246 for α = 1, 0.5, 0.2. All are above κ(α). The comparison lemma held on 3000 random log-concave S (largest ratio 1.00000).
* `referee_staged.py` (F through one-dimensional duality): bounds f_j ≤ F ≤ f_j+δb hold to 1e−13; no convexity violation of g in 20000 random triples for each of four parameter sets, d = 2, 3. Largest covering-halfspace mass: d = 2, 0.3845, 0.3356, 0.3334; **d = 3, 0.3473, 0.2580, 0.2501**.
* False alarms, all in my code: the first versions reported depths near 0 at x₀ and wrong stage masses. The causes were too coarse grids for needle-shaped measures, too few effective samples, and cancellation in stage lengths of size 10^29. After whitening and a four-times-finer control grid
  (d = 2), piecewise quadrature (d = 1), an effective-sample-size filter (d = 3) and exact stage lengths, they disappeared.
* The draft's scripts were rerun: see the last line of this file.

Densities (1+|x|²)^{−β/2} have s = −1/(β−d); being symmetric they have Π = 1/2 and test nothing, so I used asymmetric examples.

## Literature

* **Bound (iii).** For a ρ-concave density on ℝ^n, s = ρ/(1+nρ), i.e. n+1/ρ = 1/s. The Caplin–Nalebuff expression ((n+1/ρ)/(n+1+1/ρ))^{n+1/ρ}, as quoted to me, is then exactly (1/(1+s))^{1/s}, and ρ > −1/(n+1) is exactly s > −1. By the survey it is a bound at the **mean**; it tends to 0 as s → −1.
* **arXiv:2507.06759** (Fradelizi, Langharst, Liu, Marín Sola, Tang), LaTeX source: introduction and one-dimensional and general sections read, the rest searched by keyword. All bounds are at the barycentre. It characterises equality for s > −1, shows that no barycentre bound holds for s ≤ −1 (Prop. `p:no_bound`), and has a bound through the
  distribution function for convex measures on ℝ. "Perspective" occurs only in a remark on recession functions. It contains neither the lift, nor another point, nor 1/e for −1 ≤ s < 0.
* **arXiv:2607.16924**: see R3. **arXiv:2408.15030**: barycentre bounds only, constant (N/(N+1))^N, N < −1 (keyword search of the source).
* Titles or abstracts only: arXiv 2404.08319, 2410.04741, 2604.18242, 2606.04482, 2607.23269, 2608.01721, 2610.26108, 2611.29020, 2612.09896, 2612.28949. None treats s ≤ −1 or a point other than the barycentre for s-concave measures.
* Searches: arXiv API; OpenAlex (the 64 works citing the survey, by title; five topic searches); Crossref; zbMATH Open (one query answered, one returned 502); Zenodo API; general web search; web search restricted to hexagonmath.org and zenodo.org. No solution of either problem found.
* **Not reached:** Bobkov 2010 (one attempt, TLS certificate error, not retried); Caplin–Nalebuff discussion paper (HTTP 403, not retried, no other route tried); Nagy's 2025 review 10.1002/wics.70038 (refused the author's attempt; I did not try). A specialist should look at Bobkov 2010 before any novelty claim, because that paper is about convex bodies
  associated to convex measures, which is the construction behind R1.

## Not checked

* Borell's theorem, Prékopa's theorem, John's theorem, Blaschke selection and Grünbaum's inequality were used as known.
* Numerics are floating point, with small random searches; they support but prove nothing. Claims 3 and 5 were checked by reading only.
* I did not try to find the exact m_d(s), or the rate of the dimension-free constant as s → −∞.

Rerun of the draft's scripts (`cone_measure.py`, `staged_example.py`, `check_lower_bound.py 0`): output identical to the stored `.out` files.
