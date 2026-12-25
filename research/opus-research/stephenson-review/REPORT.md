# Referee report on `stephenson-singular-inner/PROOF.md` (Problem 8.19, K. Stephenson)

*AI-generated review of an AI-generated draft. Not a substitute for a human referee.*

## Verdict

| Part | Verdict |
|---|---|
| Step Lemma (§3) | **correct** |
| Lemma 4.1 (iteration) | **correct** |
| Covering step (Lemma 2.2, Lemma 5.1) | **correct** |
| Limit (§6) | **correct** (assume μ_0 ≠ 0; see minor point 1) |
| Remark (δ exists if an atom is isolated in supp μ) | **correct**, consistent with the theorem |

I rederived every step by hand and found no gap. The theorem as stated answers Problem 8.19 in the negative. Novelty is
provisional only: Stephenson's 1978 paper could not be opened (see Literature).

## The points to check

### 1. §3.3 (integer masses, ψ, order of constants)
* **Cells.** From y_{i+1} = y_i ± ηt(y_i), the levels never cross R (this needs ηθ|R−y| < y², true for y ≥ Y, R large). With |t'| ≤ 3θ ≤ 3/16, a cell
  and its two points p_i lie within about 2.4ηt_i < ρ_i = 4ηt_i of c_i.
* **B_0, B_1, L.** (F2) bounds |Re K| and t|K'| on ½t ≤ x ≤ 2t by a constant depending on θ, k only. For Y ≤ y ≤ 4Y this is C(C/θ)^k, by
  |w²+4Y²| ≥ cxY and t ≥ θY/64, which uses Y³ = R². For y ≥ 4Y it uses |K'| ≤ C_k y²/(y−R)², which cancels against t. The density of σ_R is O(B_0(ηt)^{-2}) (the term
  xt''/(ηt²) is O((ηt)^{-2}) by t|t''| ≤ 1) and a cell has area O((ηt)²). So B_1 and L = 2⌈B_1+1⌉ depend on (θ,k) only. The order θ, k, η, R is legitimate: ε_1 = 2(0.5625)^k
  has an absolute constant in front, and (B_1+L)η is made small after k is fixed.
* **Integer replacement.** n_i ∈ ℤ, |M_i/L| ≤ ρ_i/2, L−n_i ≥ L/2 > 0; mass and first moment agree. As Λ_s = 2 Im log(z−is) is harmonic
  on |z−c_i| ≤ ρ_i ≤ |c_i−is|/2, the error is second order, which is (3.5). The sum is bounded by (F4), which I rechecked in each of its cases.
* **Telescoping.** ψ_0 = 0 at level Y, and P_{p_i}(s) → 0 at the other three ends. Hence (3.6) on each of the three intervals.
* **The constant on (R,∞).** Θ → 0 as b → ∞ (exactly −4as/(b²−s²) to first order) and Θ → −2π at iR. The bracket is α' − 2πψ + O((B_1+L)η) mod 2π,
  where Q_{−N'} cancels exactly and α' does not depend on ψ. So ψ can be chosen, and (−∞,−R) follows by symmetry. Correct.

### 2. Lemma 5.1(4) (retained mass; infinitely many, possibly dense, atoms)
* The order σ_j, ρ_j → ε_j → C_j, F_j → O_j uses only data of index i < j. The later condition B(ζ_j,ρ_j) ∩ (Ō_i ∪ [0,ζ_i]) = ∅ is possible because Ō_i meets T only at ζ_i.
* O_j can avoid N_i (i < j) because F_i ∩ N ⊂ {ζ_i}; it can avoid C_i (i < j) when |ζ_j−ζ_i| ≥ 2ρ_i, i.e. for good j.
* Bad atoms have mass ≤ Σ_i μ(B(ζ_i,σ_i)∖{ζ_i}). For good j, Σ_j r^{(j)}(0) contains the same double sum, exchanged by Tonelli. Both are ≤ δ/4.
* On C_i one has u_j ≤ c_j·2ρ_i/(σ_i/2)² = 8c_jρ_i/σ_i². Correct.
* G is simply connected: every point of 𝒞 is joined to T inside 𝒞, and 𝒞 is relatively closed because ρ_i → 0. Z ⊂ 𝒞 gives G ⊂ D∖Z, so the Riemann map lifts.
* The maximum principle for q − r^{(j)} is applied to a function bounded above, with one exceptional boundary point. Fine.

### 3. Lemma 2.2(b), (c), (e)
* (b), (c): the lift g is defined on the closed half-plane and maps onto the component Õ. q∘g = γ(Re w − M) + Poisson integral of values ≤ M.
  γ > 0 would give an atom of the continuous part, by Lemma 2.1(c). So q is bounded with radial limits 0, i.e. q = 0. Correct.
* (e): |d log ℓ| ≤ dt from D∖{q}; crossing R_n takes hyperbolic time ≥ κ_1(e−e^{-1}) from the metric of ℂ∖{0,b_q(e_n)}; the rings are disjoint. The total delay
  diverges, contradicting ℓ ≥ ae^t. Correct.
* Independent confirmation: Mortini–Nicolau (J. Anal. Math. 2004, §6.1) quote from Stephenson's 1978 paper that the covering map of D∖K is a *continuous* singular inner function if 0 is a limit point of K.
  That is the case b_q with q = 0 of (e).

### 4. The problem
Exact text (TeX source of arXiv:1809.07200): "Let μ≥1 be a singular measure … The function S_μ is said to be discrete if μ is discrete, and continuous if it has no discrete part. If S_μ is discrete,
does there exist some δ > 0 such that ‖S_μ − s_ν‖_∞ > δ for all continuous functions S_ν? The answer is 'no' if 'discrete' and 'continuous' are interchanged [Stephenson 1978]. … No progress on this problem has been reported to us."

So the known 1978 result is: some *continuous* S_μ is a uniform limit of *discrete* ones. The open direction is a *discrete* S_μ approximated by *continuous* ones, and this is
what the theorem produces. δ may depend on μ; one discrete μ with inf_ν ‖S_μ−S_ν‖ = 0 gives the answer "no". The draft has the direction and quantifiers right.
("μ ≥ 1" is a misprint for μ ≥ 0. Read literally as a mass bound it would not matter: start from μ_0 with mass ≥ 1, as μ(T) ≥ μ_0(T).)

*The weaker reading, δ uniform in μ, has a short proof, which also supports the method.* Let E = e^{-w} on H, 0 < a < 1, B_a = (E−a)/(1−aE). Then |E−B_a| = a|1−E²|/|1−aE| ≤ 2a/(1−a). B_a is a Blaschke product
with zeros log(1/a)+2πin. Let Z be these zeros together with a sequence tending to each, inside x < log(1/a)+1, and Φ the covering map of the complement (normalised at a base point off Z). A horoball at ∞ misses Z, so E∘Φ is discrete by Lemma 2.2(b), and B_a∘Φ is continuous by (e).
Their distance is ≤ 2a/(1−a). Here μ depends on a. A single μ requires iterating without losing the atoms, and this is what the thin set C, property 5 and Lemma 5.1(4) are for.

### 5. Necessary conditions
* At an atom ζ of μ, S_μ(rζ) → 0, so liminf P[ν_k](rζ) ≥ log(1/ε_k). This is possible without an atom, since P[ν_k](rζ) may be unbounded, or merely large, while (1−r)P[ν_k](rζ) → 0. In the Step Lemma the mechanism is visible: along [c,∞) the zeros of B do the
  work of the atom, and near ±iR the zeros of A do the work of the new atoms.
* At ν_k-almost every x, S_{ν_k} → 0 radially, so P[μ](rx) is eventually ≥ about log(1/ε_k). So the atoms of μ must accumulate at ν_k-a.e. point.
* **Remark.** Both cases are proved correctly (ν(I) > 0 implies ν(I∖{ζ}) > 0 because ν has no atom). By it, the μ of the theorem cannot have an atom isolated in supp μ. I checked this directly:
  - After one stage, supp μ_k (k ≥ 1) is the limit set Λ of the deck group. It contains Λ because it is closed, nonempty and invariant. It lies in Λ because Φ_k maps free boundary arcs to arcs of T off the closure of Z, and that closure contains the atoms of μ_{k−1} and all zeros of 𝒜. Λ is perfect.
  - Suppose ζ is an atom of μ isolated in supp μ. By (6.1), for large k it is an atom, isolated in the support, of the measure of U_k∘Ψ_k. Then Ψ_k is analytic across the punctured arc: otherwise its full cluster set would contradict unimodular continuity of U_k∘Ψ_k. The punctured arc is mapped off supp μ_k.
    If Ψ_k is singular at ζ, its argument winds infinitely often and must cross supp μ_k, a contradiction. If Ψ_k is analytic at ζ, then Ψ_k(ζ) is an isolated point of supp μ_k = Λ, a contradiction.

### 6. Identity (3.2) and bound (3.5)
Rederived by hand: residue −c_0 at ±iR, ∂_xG(is,z) = P_z(s), and D = 0 by the potential argument (D is bounded, with boundary value 0 off three points).
Tested with new code (closed-form Laplacian, a different cut-off, no finite differences):
* `check_identity.py`, R=100, k=2, θ=.15, η=.1: 34 boundary points s from −.21R to .30R and from 1.8R to 10R, 511,555 cells. The two sides of (3.2) agree to 5 decimals, except for a discrepancy of 5·10⁻⁵ at two points in the transition zone (quadrature). All n_i are integers to 10⁻¹².
* `check_eta_scaling.py`, k=1: the *total* phase error of replacing σ by integer masses, summed over all cells, halves each time η does. At s = 2Y it is 10.379, then 5.121, then 2.540 for η = .1, .05, .025; at s = 0.7R it is .00951, .00476, .00238.
  This confirms the first-order dependence on η in (3.6). The error is far below 1 only if η ≪ 1/B_1, and B_1 is large near 2Y (282 for k=1, 1.6·10⁴ for k=2), as the proof allows.

These runs truncate the arms near ±iR and at 6R or 60R. They are floating point and not part of a proof. Points s are on iR, i.e. at the boundary itself.

Commands (arguments R, k, θ, η, truncation distance from R; numpy only; floating point):
`python check_identity.py 100 2 0.15 0.1 20` (about 3 minutes) and
`python check_eta_scaling.py 100 1 0.15 0.1 15`, then with 0.05 and 0.025 (under 2 minutes each).

### 7. Covering step
Classical facts used: Φ is inner for a countable relatively closed Z (proved in the draft); inner∘inner is inner; a zero-free inner function with f(0) > 0 is S_μ. ‖f∘Φ−g∘Φ‖ ≤ ‖f−g‖ is trivial.
"Continuous → continuous" (2.2(d)) holds for any self-map fixing 0. "Discrete → discrete" is *not* true for a general Φ. The draft does not claim it: it uses horoballs avoiding Z, which it arranges for every atom.

### 8. The limit
* The atomic masses followed from stage k satisfy Σ_ζ a(ζ) ≥ μ_k(T) − e_k (dominated convergence, a_n(ζ) ≤ c_ζ). They bound the atomic part of μ from below, and μ_k(T) → μ(T). So no continuous part arises.
* ν_j: Ψ_k is inner because |U| ≤ |U_k∘Ψ_k| and |U| = 1 a.e. The absolutely continuous and atomic parts of ν_j have mass ≤ 2e_k for every k. So ν_j is singular and atomless.
* The bound e_{j−1} survives locally uniform limits, and ω^{(j)} → 1 because S_μ(0) > 0.

## Minor points (no effect on correctness)
1. §6 needs μ_0 ≠ 0 (used in "|U_k(z_0)| < 1"). For μ_0 = 0, replace it by a small atom.
2. In Lemma 2.1(c) and in 5.1(4) "for all large real w" is meant in the coordinate of the horoball. Clear, but worth saying.
3. Literature section: the draft could cite Mortini–Nicolau §6.1 for Stephenson's covering-map statement.
4. The short proof of the uniform version (point 4 above) would be a good warm-up section.

## Literature
Searched on 25 December 2026: web search, also restricted to arxiv.org, zenodo.org, hexagonmath.org and researchgate.net; arXiv API (the 60 latest math.CV entries for "singular inner"); OpenAlex (12 citations recorded for the 1978 paper, 11 listed; 9 for Herrero 1974, all listed; 14 for "Functions which follow inner functions", all listed;
keyword searches); Crossref; zbMATH Open (partly failed with proxy errors). Citing works were judged by title only. Text-searched: Mortini–Nicolau 2004, Herrero 1974, and Borichev et al. 2026 (keyword search only). Nearest related work: Mortini–Nicolau (Stephenson's covering result; no uniform distance), Herrero 1974 and Nestoridis 1979–80 (components of the inner functions in the uniform topology), Gorkin–Mortini 2004 (universal singular inner functions; search summary only).
arXiv:2611.06877 (2026) is, by its abstract, not about this question. **No earlier answer found.**

Not reached: Stephenson, Michigan Math. J. 25 (1978) 91–100 (Project Euclid returned a bot-block page); the 1979 AMS paper "Two counterexamples involving inner functions" (403); "Singularities of inner functions" (1986) and "Composition of inner functions" (1994) were not opened. MathSciNet was not consulted.
What Stephenson proved is therefore known here only through the book and Mortini–Nicolau.

## Not checked
No formal verification. No numerical test of the covering step or of the limit; those were checked by hand only. The author's `check_step.py` was read, not rerun.
