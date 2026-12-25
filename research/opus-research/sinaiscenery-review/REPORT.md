# Referee report on `sinaiscenery/PROOF.md` (Sinai's walk in random scenery)

*AI-generated review of an AI-generated draft. Neither has been peer reviewed by people.*

Reviewed: `../sinaiscenery/PROOF.md`, `../sinaiscenery/check.py`. Source: O. Zindy, arXiv:math/0610326v2 (PDF and its Theorem 1.1, following remarks, Remark 3.5 read).
Every step of §§1–6 was rederived by hand, looking for an error. Numerics: `check_boundary.py` (output in `out.txt`), floating point.

## Verdict

| Claim | Verdict |
|---|---|
| 1. Dichotomy with the test Σ w(2^m) (Theorem 1) | **Correct** |
| 2. ODE test when E log⁺ξ₀⁻ < ∞ (Theorem 2) | **Correct** |
| 3. Boundary c ≤ σ²/4; pure (log λ)^{-2} tails give −∞ (Corollary 3) | **Correct** |

No gap was found and no repair is required. Presentation remarks are at the end. The result answers both sentences Zindy leaves open.

## Pressed points

**(1.4) Occupation bound Γ. Correct.** From x ∈ I_j the walk leaves I_j downwards in O(1) steps, ending at least a fixed distance below j with probability ≥ c. By gambler's ruin it reaches j−2d (or goes below 0) before returning to [j,∞) with probability ≥ c/d. It then stays below j−d for N ≤ d² steps with
probability ≥ c, or dies below 0. At those heights the killing rate is ≥ c₁B(j−r), because d ≥ r+L₁, so it dies with probability bounded below. Hence each visit is one of the last k₀+1 before death with probability ≥ c/Γ. The factor A(x₀) appears since P(I_j hit alive)·sup A ≤ C·P(I_j hit alive)·inf A ≤ C·A(x₀).
The constants depend only on the step law (and c₁, L₁), not on B or h. This uniformity is needed for B = D_{σ_s} in §3, and it holds. If B(j−r) = 0 the term is +∞, consistently.

**(2.1). Correct.** kp ≥ c e^{3h/4}h^{-17}, so the union bound over k ≤ e^{2h}+1 and O(h⁶) pairs is harmless.

**§3, visited region. Correct.** The walk must pass the argmin before ρ̃⁺, each excursion from it succeeds with probability ≤ Ce^{-5h/2}, and there are ≤ e^{2h}+1 of them. The gap between 5h/2 and 3h is used exactly once: if K_x abuts ρ⁺, then V(ρ⁺) ≥ V(v)+h/4 still holds.
I checked both subcases (z in K_x, z left of K_x: 5h/2+h/4+L < 3h), and x < 0 with K_x reaching ρ⁺, which forces z ∈ K_x.

**§3, disjointness of the C_v. Correct.** The asymmetric ≥/> convention handles ties: for v < v′ with V(v) = V(v′), v ∉ C_{v′} because the left side is strict. So ruinous sites of different v are different sites, and Σ_yξ_y⁻ℓ_n(y) ≥ Σ_v(…) is legitimate.

**(3.1). Correct.**
- *Sum over s.* Given V, non-ruin is a product over C_v with threshold U_y+σ_s, σ_s ≥ 0. (1.2) loses e^{Cs}; the event Π_v > e^{s−1} gains e^{−ce^s}. The e^{Cs} loss is uniform in h.
- *Sum over v.* By translation invariance Σ_v P(v ≤ t⁻, ·) = E[(t⁻+1);·]. For v > t⁻, summing over k = v−t⁻ gives Σ_k Ce^{−ck/h²} ≤ Ch², independent of the path in C_v.
- *Cauchy–Schwarz.* It is needed only where the factor is not independent of Π_i: i = 2 with t⁻ (needs E[T²;succ] ≤ Ch⁴p, which is (1.5)), and i = 4 with the prefix. Both leave Ch²e^{−ce^s}. For i = 1, 3 independence suffices.
- *Truncation at J.* Π₃, Π₄ are bounded by the untruncated sums, so the dependence of ρ^± on V does no harm. The factor 2 for counting v twice is right (D ≤ ½).

**(4.1) Bad scales. Correct.** 3H_{i−1} ≤ H_i/16 uses Λ ≥ 64 (≥ 48 suffices). A bad i forces killing with probability ≥ c(κ,Λ) in the disjoint time interval [τ_{H_{i−1}}, τ_{H_i}] of the 𝔞-transformed walk. So w_j ≤ Cr^{n(j)}, and n runs through distinct integers along bad j. Nothing is assumed about F.

**(4.2)**
- *Disjointness of 𝒢_x. Correct.* For x < x′: if x′ ≥ c, a 2H drawup would sit inside [M,x′], where drawups are ≤ H/4+L; if x′ < c, V(x′) ≥ V(x) contradicts the left or prefix condition of x′. The cross case (from prefix into inner part) gives ≤ H/8+L.
- *Order of constants. Correct, not circular.* C₀ comes from (1.5) only (universal, by Markov relative to p_𝖶). Then κ and Λ depend on (C₀,δ₁); then δ₂(ρ,η), s₀(δ₂), Q(s₀); c₃ last. "Good" depends on κ, Λ only, and c₃ need only be independent of j.
- *Mass comparison p_B versus p_D. Correct.* 1−B ≥ (1−D)(1−F(H/16)), and H²F(H/16) ≤ κ.
- *Telescoping bound. Correct, and no condition on F is needed.* m(U) is right, by E[Y;Y≤1] = ∫₀^∞e^{−r}P(e^{−r}<Y≤1)dr. With A = F(j−r), A′ = F(j+1), (A−A′)/√A ≤ 2(√A−√A′), and Σ_{j≥J}(√F(j−r)−√F(j+1)) ≤ (⌈r⌉+1)√F(J−r).
  The integrand is dominated by e^{−r}(1+r)(r+2), and F(u) → 0 because ξ₀ is finite. The key is choosing r in Γ_B(j) equal to the integration variable r.

**(4.3). Correct.** Exponents: V ≤ 5H/32 < H/6 on the way to x; drawups ≤ 10H/32 < H/3; time e^{H/2} times values e^{H/16} is o(e^H); escape from x costs ≥ 2H; prefix sites contribute H²e^{H/16−H/8}. The bound is uniform on 𝒢^{(j)}, so the reverse Fatou step is valid.

**(5.2)–(5.3). Correct.** (5.2) is Taylor with integral remainder (∫K = σ²/2); G″ is defined a.e. if F jumps, which suffices. In (5.3), minimality of r* gives D(j−r*+1) < (r*−1)^{−2} when r* ≥ 2, hence W* ≤ C/r*, against Γ_D ≤ 2+2r*.

**Jensen, both directions. Correct.** P₂ = E_{𝖶₁}[ratio;succ] ≥ P₁exp(−E_{𝖶₁}[Σerr|succ]), and symmetrically. This needs E_{𝖶_i}[Σerr;succ] ≤ CP_i for **both** weights, hence (1.4) for the non-monotone B₂ = β/(1+β). Its hypotheses hold: B₂ ≥ cD(·+2L+1), B₂ ≤ 1−c, and Harnack follows from
(G(x)−G(0))/G(h+L) ≤ A(x) ≤ G(x)/G(h) with G(x) ≥ 2G(0) for x ≥ x₀. Summability uses ΣD(j) < ∞, which is where E log⁺ξ₀⁻ < ∞ enters.

## A. Source

Theorem 1.1: under (1.1)–(1.3) and a < ∞, "(i) If Q{ξ₀⁻ > λ} ≤ 1/(log λ)^{2+ε}, for some ε > 0 and all large λ", then limsup Z_n/n = a a.s.; "(ii) If Q{ξ₀⁻ > λ} ≥ 1/(log λ)^{2−ε}", then lim Z_n/n = −∞ a.s.
Left open: "It is possible to give more precision in the case (ii), see Remark 3.5. On the other hand, the case ε = 0 is still open." and "In general, we do not know whether limsup_{n→∞} Z_n/n ∈ {−∞, a}, P-almost surely." The quotation in PROOF.md is faithful. Zindy also states a 0–1 law for {limsup Z_n/n = c}; PROOF.md does not use it.

Consistency. (i) F ≤ u^{−2−ε} gives ∫uF < ∞, so g ≍ u and the integral diverges: limsup = a. (ii) F ≥ u^{−2+ε}: w decreases when F increases, so take ε < 1 and F = u^{−2+ε}; then ϑ = qu²F → ∞, g grows faster than every power, the integral converges: −∞. Both agree.
"The case ε = 0" is not formally defined in the source; the draft covers its natural readings (exact order (log λ)^{−2}, and general laws through the dichotomy).

## B. Asymptotics (own derivation)

Let g = uφ, τ = log u, ψ = d log φ/dτ. Then ψ′+ψ+ψ² = (2/σ²)u²F and ∫u g^{−2}du = ∫φ^{−2}dτ.
- F ~ c/u²: ψ → ρ−1, where ρ(ρ−1) = 2c/σ², ρ > 1. So φ^{−2} = e^{−2(ρ−1)τ+o(τ)} is integrable for every c > 0: −∞. Equivalent to 2ρ−1 > 1.
- F = c/(u² log u): the right side is (2c/σ²)/τ, so ψ = (2c/σ²)/τ + O(τ^{−2}), φ ≍ τ^{2c/σ²}, and ∫τ^{−4c/σ²}dτ = ∞ iff 4c/σ² ≤ 1, i.e. **c ≤ σ²/4**, equality included. With λ = e^u this is the stated tail.
- Corollary 3 in general: ϑ ∈ L²(dτ) iff ∫u³F² < ∞; then ψ ∈ L² ∩ L^∞ and ∫ψ = ∫ϑ+O(1). The example range β > ½ is right.

## C. Structure

- *Why only −∞ and a.* The two halves are proved separately. In (a) the bound is Z_n ≤ a⁺(n+1) − c₀²Mn/2 for every M. In (b), P(limsup ≥ a−ρ) ≥ (1−η)(1−2δ₁) for all ρ, η, δ₁. So the limsup is constant with no 0–1 law; conditional Borel–Cantelli replaces it.
- *All n, not a subsequence.* A single ruined valley would not be enough. The proof shows that at every large scale h = 2^m **all** candidate minima v in the region explorable up to e^{2h} are ruined. For every n ∈ [e^h, e^{2h}] at least half the time is charged to such minima, and these windows cover all large n. The visit bound (2.1) is also
  uniform in n. The ruinous site lies in C_v, below the h/4 barrier, so it is reached whenever ℓ_n(v) ≥ e^hh^{−13}. The case of n shared among several valleys, or n just after a valley change, is therefore covered.
- *Good event, scenery near a.* This is used in 𝒢_x item 5 and the conclusion of (4.2): at most Q core sites with U ≤ s₀ have ξ ≥ a−ρ/4, with conditional probability ≥ Q(ξ₀ ≥ a−ρ/4)^Q > 0 given V and the other scenery. Q and s₀ do not depend on j, so the cost is a constant in c₃. The time off the core is a fraction O(δ₂) in the weighted sense (4.3)(iii);
  it is small, not o(1), for fixed ρ, η, and this suffices since ρ, η are arbitrary. (The phrase "1−o(1) fraction near a" in the referee brief is slightly stronger than what is proved or needed for one valley.)

## D. Numerical checks (floating point, not part of the proof)

`python3 check_boundary.py`:
- ODE, σ² ∈ {0.5,1,3}, c ∈ {½,1,2}·σ²/4: τψ at τ = 10⁴ is 0.25002, 0.50003, 1.0, predicted 0.25, 0.5, 1. Pure c/u², σ² = 1: ψ = ρ−1 to 6 digits for c = 0.05, 0.5, 2.
- Lazy walk (σ² = ½, a step law not used by the author), killed at F ~ c/u²: exponent of 1/p is 1.1708 and 2.0000, predicted ρ = 1.1708 and 2. For the log-corrected tail at ½, 1, 2 times σ²/4, the local exponent of w in 1/log h at h ≈ 10⁶ is 0.534, 1.043, 2.000, predicted 0.5, 1, 2 (first two still drifting towards the prediction).

The author's `check.py` was rerun and gives the ratios quoted in §7. Neither script simulates the walk in the environment.

## Literature (brief)

- OpenAlex: all 11 works listed as citing Zindy's paper, titles only. None is about the ε = 0 case; "Persistence of some additive functionals of Sinai's walk" (2014/2016) is the nearest in topic and by title concerns persistence. Texts not opened.
- arXiv API ("random scenery" and Sinai): only Zindy's paper and an unrelated entropy paper. zbMATH Open: Zindy's paper and unrelated items.
- Zenodo API ("random scenery"): 5 records, none on Sinai's walk. General web search and a search restricted to hexagonmath.org and zenodo.org: nothing relevant.

No earlier resolution found. Not reached or not tried: MathSciNet, Google Scholar, and hexagonmath.org except through the restricted web search. A short title-level search cannot exclude prior work.

## Presentation remarks (none affects correctness)

1. §4: say explicitly that C₀ is fixed first from (1.5), then κ and Λ, then δ₂, s₀, Q, then c₃; "good" is defined before δ₂ is chosen.
2. (4.2): the sum over j "telescopes along at most r+2 shifts" for real r; write it as ≤ (⌈r⌉+1)√F(J−r).
3. (5.2): note that G″ exists only almost everywhere when F jumps.
4. §3: in the sum over v, state the translation-invariance step Σ_vP(v ≤ t⁻,·) = E[(t⁻+1);·].

## Not checked

The two earlier repository notes named in PROOF.md; Zindy's own proof; the texts of the citing papers. Standard facts (resistance formulas, invariance principle, drawup tail bound, conditional Borel–Cantelli) were used as known. No formal verification.
