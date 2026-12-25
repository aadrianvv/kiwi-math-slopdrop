# Referee report on `mazya52/PROOF.md` (Maz'ya's Problem 52, §6.6)

*AI-generated referee report. Not peer reviewed. Nothing in `mazya52/` was edited.*

## Verdict

- **Theorem A** (quantitative Phragmén–Lindelöf bound): **correct**, after one harmless local repair (R2). I rederived every step and found no gap.
- **Theorem B** (main theorem): **correct with a stated repair**: a sign misprint in the deduction from Theorem A (R1).
- **What it answers**: a *corrected* Problem 52. The display printed in 2018 is false. The statement proved is the
  p-version of what Maz'ya's 1967 paper proves for linear equations, and is not a weaker substitute.
- **Priority**: no earlier proof found. One relevant paper (Kon'kov 2014) could not be opened; see Literature.

### Repairs needed in the text

**R1 (line 44, wrong sign).** The negation of the first inequality of Theorem B gives r_k → 0 with
M(r_k) r_k^β exp(**−**c∫_{r_k}^δ γ dt/t) → 0. The text prints exp(**+**c∫…) → 0, which does not follow from the negation.
The corrected version is exactly what Theorem A needs: its right side is M(r)(r/R)^β exp(−c∫_r^R γ dt/t). With the sign changed the paragraph is right.

**R2 (lines 143–145, false for some points, true where used).** "Every ball B(x,κρ), x ∈ B̄, contains a ball of radius κρ/4 lying in R_1" fails
if |z| = 2ρ and |x| = 2ρ − κρ, since then B(x,κρ) lies in {|y| < 2ρ}, outside R_1 = {2ρ<|y|<8ρ}. The claim is only used for x ∈ K_ρ ∩ B̄, where 2ρ ≤ |x| ≤ 4ρ:
the ball of radius κρ/2 centred at x + (κρ/2)x/|x| lies in B(x,κρ) and in 2ρ < |y| < 8ρ. Replace "x ∈ B̄" by "x ∈ K_ρ∩B̄" in both places.

**R3 (wording).** §7 says the falsity of the printed inequality "is not proved here". The one-line example in the header does prove it (point 4).

**R4 (optional remark).** The restriction r < r_0(u) cannot be replaced by 2r < δ in general. For Ω = B_1∖({0}∪∂B_{1/4}), u = |x|^{−β} − 4^β inside B_{1/4} and
u = 0 outside, the energy near O is infinite, but ‖u‖_{L^p(B_δ∖B_r)} = 0 for δ = 0.9, r = 0.3. If M(r) > 0 for every r < δ (for example Ω connected, u > 0), then r_0 may
be taken to be δ/2, because M is a supremum over open rings, hence lower semicontinuous and bounded below on [r_0, δ/2].

## The numbered points

### 1. §4 Step 1, p < 2: sound
- T = v − w ≥ 0 because w is a subsolution. T_k = min(T,k) ∈ W_0^{1,p}(R_0) is the limit of compactly supported φ_j with 0 ≤ φ_j ≤ T_k, so −∫A(∇w)·∇T_k ≤ kμ(R_0). This gives (4.3).
- (4.1): (w − Hk)_+ cut to |x| > 5ρ/4 vanishes on that sphere (w ≤ v ≤ Hk on the ring), on K and on B_r, so it is admissible in (2.1). Hence w ≤ Hk outside, and v ≤ Hk on 5ρ/4 < |x| < 8ρ by comparison.
  Only the zone ρ < |x| < 5ρ/4 can carry values larger than Hk. It is discarded, legitimately, since the integrand in (4.3) is nonnegative.
- Energy of w on R_1: Caccioppoli on 5ρ/4 < |x| < 9ρ, where w ≤ Hk. Energy of v on R_1: η^pT is admissible although η = 1 up to |x| = 8ρ, because T has zero trace there. The term with ∇η lives in
  3ρ/2 < |x| < 2ρ, where T ≤ Hk.
- Hölder: ∫|∇T_k|^p ≤ (∫|∇T_k|²(|∇v|+|∇w|)^{p−2})^{p/2}(∫(|∇v|+|∇w|)^p)^{1−p/2} ≤ Cθ^{p/2}k^pρ^{n−p}. Integrating along rays from |x| = 8ρ gives the Poincaré inequality, with a constant depending on n, p only.

### 2. §4 Step 2, Kilpeläinen–Malý: sound
- The estimate is applied to s = **V** − w with V = sup_𝔅 v a **constant**, not to v − w. As ∇s = −∇w and A is odd, −Δ_p s = Δ_p w = μ exactly, so s is a nonnegative p-supersolution in 𝔅.
  The feared nonlinearity problem does not occur. v − w enters only through the measure estimate (4.4), which bounds inf s.
- Balls: for x ∈ B̄(z,κρ), B(x,3κρ) ⊂ 𝔅 = B(z,4κρ) as needed for radius κρ, and the Wolff potential then has radius 2κρ. For S the theorem has radius 2κρ and needs B(x,6κρ) ⊂ B(z,12κρ), true.
- The pointwise value s(x) = V holds q.e. on K: the lower semicontinuous representative is quasicontinuous.
- The form used (hypothesis in B(x,3τ); inf over B(x,τ); potential to 2τ; constants depending on n, p) agrees with the statement quoted as Theorem 4.4 in Phuc–Verbitsky,
  [arXiv:math/0501483](https://arxiv.org/abs/math/0501483). I did not open the Acta paper itself.
- Order of choice: C_2 → η → κ (Hölder) → η_0 → ε. Nothing chosen later is used earlier, and all depend on n, p only.
- V ≤ 2C_2ηk + C_3W ≤ V/2 + C_3W is right. ν ≤ ζμ and ζμ ∈ W^{−1,p'}, so S exists. The capacity bound cap(K_ρ∩B̄) ≤ λ^{1−p}ν(R^n) is right.

### 3. Lemma 2: sound
- It uses w ∈ D (decay at infinity) in an essential way, correctly. (β+1)p > n and βp* > n hold because p < n, so (g−w)_+ and φH lie in D and are admissible in both equations.
- For t > 1, tw − g > 0 strictly, since w ≥ g and w > 0, so H → 1 pointwise. The localised term is nonnegative by monotonicity. The conclusion F_g ≤ t^{p−1}F_∞ and F_g = c k'^{p−1}R^{n−p} have the right signs and powers.
- Lemma 1 also checks: the exponent is −1 + (n−p)(p−1)/p + n/p = n − p.

Remaining links, also rederived: absorption along residue classes mod 3 and the geometric mean; the double sum Σ_iΣ_{j≤i}2^{−(i−j)(n−p)}δ_j ≤ CΣδ_j; subadditivity; the uncovered scales (r,2r) and (R/8,R); F_∞ ≥ 0;
finiteness of F at r (F is constant on (r,2r), since K starts at 2r).

### 4. The problem statement
Read on p. 27 of the [2018 list](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=27) and in page scans of [Mat. Zametki 2 (1967) 209–220](https://www.mathnet.ru/eng/mzm5480).

- The display is as quoted, with the capacity ratio to the **first** power. The display just above it, for bounded solutions, has the power 1/(p−1).
- **Printed formula: false for every 1 < p < n.** Ω = B_1∖{0}, u = |x|^{−β} − 1 has infinite energy at 0, since (β+1)p > n, and γ ≡ 0. Its raw norm is O(r^{n/p−β}) (or bounded, or logarithmic), which is o(r^{−β}).
  The preprint uses the half-ball and the Poisson kernel for p = 2, n ≥ 3. That computation is also right: r^{−(n−2)/2} against r^{−(n−2)}.
- **1967.** Formula (3) defines 𝓜_r(u) = r^{−m}∫_{ring}u². Theorem 3, (18), reads 𝓜_r^{1/2}(u) ≥ c max_{Ω∖S_R}|u| (R/r)^{m−2} exp(c∫_r^Rγ dτ/τ). It is deduced in one line from Theorem 2, which is the
  linear case of the author's Theorem A. A sentence after Corollary 1 states the corresponding alternative near a boundary point O. A_r(u) in Theorem B is 𝓜_r^{1/2} with 2 replaced by p.
- So the corrected statement is what Maz'ya evidently meant. It is not weaker: it has the same power r^{−β}, the first power of γ, an arbitrary open set, and it is local. It also yields the raw norm bound with the one missing factor r^{n/p}.
- Two further changes are forced: c(δ) must depend on u (scaling), and r must be small (R4).
- **Plain statement for the coordinator:** "Problem 52 as printed is false. With the normalisation of the 1967 theorem it is true for all 1 < p < n." It should not be announced as a proof of the printed formula.

### 5. Signs, infinite energy, irregular points: sound
- The proof does not compare two solutions with unordered data. It shows that φ = (±u − m − M(r)w)_+ vanishes. φ is supported in r ≤ |x| ≤ δ', because w = 1 near |x| = r and |u| ≤ m near |x| = δ'. Since
  M(r)w ≥ 0 and u = 0 off Ω, φ = 0 q.e. off Ω, so φ ∈ W_0^{1,p}(Ω) and it is admissible in the *equations* of u and of M(r)w. Subtraction and strict monotonicity give φ = 0.
  Positivity of w is all that is needed, and it is available. That w is only a subsolution across K does no harm, because φ = 0 q.e. on K.
- Infinite energy is used once: Theorem A plus failure of the growth gives |u| ≤ m near O, and Caccioppoli with cutoffs of energy ε^{n−p} then gives finite energy, a contradiction. This is correct.
- Zero data are meant as ηu ∈ W_0^{1,p}(Ω) for cutoffs η vanishing near O. This is the usual sense at irregular points and matches the 1967 convention. No continuity at the boundary is used.

### 6. Constants and range
- All constants depend on n, p only (Harnack, Caccioppoli, Hölder, Poincaré, covering number N, Kilpeläinen–Malý). No property of Ω enters.
- They degenerate as p → 1 (β → ∞, Harnack) and as p → n (at least through Σ2^{−j(n−p)} ~ 1/(n−p)). No uniformity is claimed.
- p = n is excluded for a real reason. The capacity in (6.6) of every bounded set is 0 when p = n, so γ = 0/0, β = 0, and the space D and the comparison function g at infinity are lost. A version with relative capacities is a
  different problem, and Problem 52 itself assumes 1 < p < n.

### 7. Independent numerics (floating point, not part of any proof)
`cone_exponents.py`, output in `cone_exponents.out` (about 15 s). I derived a different first-order (Prüfer-type) angular equation for u = |x|^{−λ}f outside a cone of half-angle t_0.

- Validation: the half-space with p = 2 gives λ = n−1; p = 2, n = 3 agrees with Legendre zeros to 8 digits; n = 2 agrees with a quadrature; for the half-space λ → 1 as p → n, as it must (x_n/|x|² is n-harmonic).
- λ > β in every case computed, and λ increases with the obstacle in the two cases tabulated.
- The author tested the power of γ only for n = 3, p < 2. The competing power γ^{1/(p−1)} would be the *stronger* claim for p > 2, so I tested that range too:

| n, p | slope of log(λ−β), smallest t_0 | power 1: n−1−p | power 1/(p−1) |
|---|---|---|---|
| 3, 1.4 | 0.600 | 0.6 | 1.5 |
| 4, 1.5 | 1.500 | 1.5 | 3 |
| 4, 2.5 | 0.507 | 0.5 | 0.33 |
| 5, 2.5 | 1.500 | 1.5 | 1 |
| 5, 3 | 1.003 | 1 | 0.5 |
| 5, 3.5 | 0.534 (still falling) | 0.5 | 0.2 |
| 6, 4 | 1.016 | 1 | 0.33 |

- Borderline p = n−1 = 3: (λ−β)·log²(1/t_0) levels off at about 1.46, as γ ~ log^{−2} predicts. For p > n−1 the excess stays bounded below as t_0 → 0, as it must because a ray has positive p-capacity.
- So the first power of γ is right on both sides of p = 2, and the theorem appears to have the correct order.
- `cone_check.py` reruns with the slopes quoted in PROOF.md.
- Exterior of a ball touching O: not computed separately. Locally it is the half-space case above.

## Literature
Searched: arXiv API, zbMATH Open, OpenAlex (including all listed works citing the 2018 list and the 1967 paper), Crossref, open web, and web searches restricted to preprints.org, zenodo.org and hexagonmath.org.
Several OpenAlex and Crossref queries were refused for rate limits and not completed; the arXiv API returned empty lists for some phrase queries, so the web and zbMATH searches carry more weight.

- **No earlier proof or disproof of the normalised statement found.**
- "The Unnormalized Estimate Printed in Maz'ya's Problem 52 Is False", [preprints.org 202606.1541](https://doi.org/10.20944/preprints202606.1541.v1). The site answered my one request with a bot-protection page: **full text not reached**.
  Its abstract, read through Crossref and OpenAlex, says the counterexample "does not settle the correctly normalized nonlinear Phragmén–Lindelöf problem".
- **Not excluded:** A. A. Kon'kov, [Izv. Math. 78 (2014) 758–808](https://doi.org/10.1070/IM2014v078n04ABEH002706), bounds nonnegative solutions of div A(x,Du) ≥ 0 on Ω∩{R_0<|x|<R_1}, 0 ≤ R_0, by the geometry of Ω, with "capacity" as a keyword. Also his
  [Dokl. Math. 94 (2016) 406–410](https://doi.org/10.1134/S106456241604013X). Full texts not reached. The one related article I could read, [arXiv:1904.03394](https://arxiv.org/abs/1904.03394), treats *bounded* solutions, through the first eigenvalue of S_r∩Ω
  with the power 1/(p−1), and has no factor r^{−β}. That is a different theorem. Someone with library access should look at the 2014 paper before novelty is claimed.
- Different problems: Lindqvist 1985 and Lundström [arXiv:1503.05382](https://arxiv.org/abs/1503.05382) (growth at infinity, special sets); Björn–Mwasa [arXiv:2103.15645](https://arxiv.org/abs/2103.15645) (cylinder, trichotomy with Neumann data);
  Björn–Björn–Manolis [arXiv:2511.12166](https://arxiv.org/abs/2511.12166) (regularity at infinity, p ≥ n); Lamberti–Moroz [arXiv:2405.16705](https://arxiv.org/abs/2405.16705) (radial barriers); Jin–Lancaster 1999; Kozlov–Maz'ya 1999 (near-conical points).

## Not checked
- The full texts named above as not reached, and the original text of Kilpeläinen–Malý.
- Standard facts from nonlinear potential theory (Heinonen–Kilpeläinen–Martio) were taken as known. I checked that their hypotheses hold where they are used.
- No numerical test on non-conical domains. The slopes above are floating-point fits, not bounds.
