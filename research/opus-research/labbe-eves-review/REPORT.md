# Referee report on `labbe-eves/PROOF.md`

*AI-generated review of an AI-generated draft. Neither has been peer reviewed by a human. The reviewer did not write the draft and did not edit it.*

## Verdict

| Statement | Verdict |
|---|---|
| 1. Dust, ν ≠ 0: a.s. no infinite sequence of Eves (second assertion of Conjecture 1.12) | **Correct** |
| 2. Infinite no dust + ∫log(1/(1−u))ν < ∞ near 1: a.s. an infinite sequence of Eves | **Correct** |
| 3. For every finite ν₁ on (1/2,1) with infinite log moment, a Λ in regime Infinite no dust without Eves; Conjecture 1.10 is false as stated | **Correct** |

I rederived every displayed formula and found no gap. No repair is needed; optional clarifications are at the end. No earlier resolution was found.

## 1. Section 4.3–4.4 and bound (9)

*§4.2.* With ' = −y d/dy: Ĩ' = ∫u²y/(y+u)²ν, and the integrand of S̃' is −u²y(u−y)/(y+u)³, at most that of S̃ in modulus. So F'' = S̃'/(1+Ĩ) − (F')² gives |F''| ≤ 2F' and |F_N''| ≤ 3F_N'. The constants 3 (for J_N) and 4 (for Ψ_N) follow. Also F(N)−F(0) ≤ F_N(∞) ≤ F(N)−F(0)+1.

*Bound (9).* Fubini (nonnegative integrand) gives the stated kernel k. k(x) → 0 by dominated convergence with majorant μ̄, which needs exactly M = ∫ℓν < ∞ and Ĩ → ∞ (no dust). As F_N' ≤ 1, one may take C_ε = M·X_ε with X_ε chosen so that k ≤ ε beyond it. X_ε does not involve N. Correct.

*Generator, three ranges.*
- u ≤ y (≤ 1/2): the first-order terms sum to [1−(1−u)y]u − (1−u)u(1−y) = u². The second-order errors are O(u²) from deaths and (1−u)y·O(u²/y²) = O(u²/y) from births. |g''| ≤ 4g' makes g' comparable at distance O(1). The total is g'(s)·O(u²/y).
- y < u ≤ 1/2: only deaths, weight ≥ 1−y ≥ 1/2. An explicit constant is c₁ = (1−2^{−4})/(8 log 2) ≈ 0.169, which depends on nothing.
- u > 1/2: only deaths (births have u > y and are excluded). The contribution lies between 0 and ∫[g(s+ℓ)−g(s)]ν, the latter being J_N for g = F_N.

For g = F_N: F_N'·I ≤ 2Ĩ·S̃/(1+Ĩ) ≤ 2Ḡ. For g = Ψ_N: ∫_{y<u≤1/2}uν = I − ∫_{u≤y}(u²/y)ν − β ≥ Ĩ − Ḡ − β, and (Ĩ−β)/(1+Ĩ) ≥ 1/2 iff Ĩ ≥ 2β+1. With K = 2/c₁ the J_N terms cancel. K and C₂ depend on M and absolute constants only, **not on N**.

*§4.4.* On E the births with u > y_{t−} have finite compensator, hence finite number, so E ⊂ ∪_{T,n}{R=∞} up to a null set. Z omits the jump at σ, so its drift before R is 𝒜'Φ_N, at states y_{t−} ≤ y₂, as required. Φ_N is bounded for fixed N, and the C₂ integral is at most n before R, so the supermartingale bound is legitimate. The limit t→∞ and then N→∞ gives P(R=∞) ≤ Kε. Correct: the bound K·Ψ_N(∞)/F_N(∞) → 0 is where the fixed K matters.

*Numerical check* (`check_generator.py`, floating point, evidence only): Λ(du)=du on (0,1/2], P(X>x)=x^{−3/2}. For N = 5,…,320, sup 𝒜'Φ_N/Ḡ stays below 0.37 and does not grow with N (0.001, 0.036, 0.22, 0.35, 0.37, 0.36, 0.34). Ψ_N(∞)/F_N(∞) decreases (0.49 → 0.22), slowly, as expected since F_N(∞) ~ log N.

## 2. Lemma 3 as θ → 0

For one mark size the contribution is (1−y)^{−1}{E k(y') − k(y)}, k = (1−y)y^θ, under the *unconditioned* dynamics, where E y' = y. k is concave for θ ∈ (0,1), so every u contributes ≤ 0. For u ∈ V, deaths give ≤ −½y^θ(1−(1−u)^θ). Births give ≤ y(1−y^θ) ≤ θ·y log(1/y): the factor θ is explicit, and it is matched by c₀(θ) ≥ θ·η·ν(V) (concavity of θ ↦ 1−(1−η)^θ, value 0 at 0 and η at 1). The remaining factor y^{1−θ}log(1/y) ≤ y^{1/2}log(1/y) is uniform for θ ≤ 1/2. Hence y₁ depends on η only and the claim is uniform in θ. Localisation away from y = 0 is harmless because y does not reach 0 in finite time outside CDI.

(8): with θ = 1/s, y^θ ≥ e^{−1} on {log(1/y) ≤ s}, and 1−e^{−x} ≥ (1−e^{−1})min(x,1) gives c₀(1/s) ≥ (1−e^{−1})m(s)/s. So U_δ(s) ≤ 4e·s/((1−e^{−1})m(s)), with no dependence on δ. Correct. Numerically, for ν₁ of tail x^{−1/2} and θ from 0.5 to 10^{−4}, the ratio 𝒜y^θ/(c₀(θ)y^θ) (marks in V only) is at most −0.998 for y ≤ y₁, against the claimed −0.25.

## 3. Lemma 1

Given 𝓕_t^ρ the types ξ_t(i) are i.i.d. with law ρ_t. The order of first appearance by level is ξ₀(1), ξ₀(2), …, because blocks are ordered by least element, and all blocks are nonempty outside CDI. So the sequential-sampling formula holds, with or without dust. On Ω_E its right side tends to ∏1{e_i∈B_i} (the e_i are distinct by definition), and the left side converges by Lévy. Applied to rational intervals this gives ξ₀(i) = e_i a.s. **on the event** Ω_E. This is a genuine localisation of the paper's Proposition 1.5, whose statement assumes a.s. existence; the draft proves it and does not merely cite it. The first level j with ξ₀(j) ∈ J is finite. On {e₁∉J}, ρ_t({e_j})/ρ_t(J) → 1 because J ⊂ [0,1]∖{e₁,…,e_{j−1}}. Hence the limit of ρ_t(B)/ρ_t(J) is 1{e_j∈B}. Correct. Passing between two versions of ρ is fine, as Ω_E is measurable in ρ (Proposition 3.1 of the paper).

## 4. The source (arXiv:1107.3419v4 = EJP 19 (2014), no. 55; read directly)

- Λ is a finite measure on [0,1]; §1.2 assumes only Λ({1}) = 0. ν = x^{−2}Λ. ρ₀ is Lebesgue measure.
- Primitive Eve: ρ_t({e₁}) → 1. Definition 1.4: outside CDI, an infinite sequence of Eves means ρ_t({e_i})/ρ_t([0,1]∖{e₁,…,e_{i−1}}) → 1 for every i. This is the draft's definition.
- Regimes: Discrete, ν([0,1)) < ∞; Infinite with dust, ν infinite and ∫xν < ∞; **Infinite no dust**, ∫_{[0,1)}xν(dx) = ∞ *and* ∫^∞du/Ψ(u) = ∞, nothing else; CDI, ∫^∞du/Ψ < ∞.
- Conjecture 1.10, verbatim: "In regime Infinite no dust, the Λ-Fleming-Viot process admits almost surely an infinite sequence of Eves without further condition on Λ." No hypothesis restricts Λ near 1, so statement 3 contradicts it as stated.
- Conjecture 1.12, verbatim: "In regime Infinite with dust when ∫_{[0,1)} x log(1/x) ν(dx) = ∞, every initial type of the lookdown representation gets a positive frequency at a certain time. However there does not exist an infinite sequence of Eves." Statement 1 restricted to that case is exactly the second sentence (read as "almost surely", as in Theorem 1.11). Statement 1 is broader and also reproves Theorem 1.11.
- Proposition 1.9 is Λ(dx) = dx. Theorem 1.11 covers Discrete, and dust with ∫x log(1/x)ν < ∞. Both agree with the draft's theorems. The quotations in the draft are accurate.
- An earlier version, arXiv v3 (Conjectures 4.7–4.9), has the same conjectures.

## 5. The example is in the regime

φ(s) = Σσ_k^{−1}1{s≤σ_k} ≤ 1, so Λ is finite; it has no atom at 0, and none at 1 since ν₁ lives on the open interval (1/2,1). ∫_{(0,1/2]}uν = ∫_{log 2}^∞φ = Σ(1−log 2/σ_k) = ∞. Ψ(q) ≤ q + q log q + qν₁((1/2,1)), so ∫^∞dq/Ψ = ∞. Both conditions of the regime hold. In the concrete instance ∫φ = ∫ds/max(1,s) = ∞ and all points of ν₁ are ≥ 1−1/e > 1/2.

The estimate behind Theorem 3 checks out: the substitution u = e^{−t}, U_δ(σ_k+r) ≤ C(1+r)σ_k/m(σ_k) (m monotone, σ_k ≥ 1), hence the k-th term ≤ C'/m(σ_k) ≤ C'2^{−k}, and dominated convergence as δ→0.

## 6. Martingale structure

- P^A has density a_t/a₀ and is the h-transform by h = 1−y. Weights: birth y(1−u), death 1−(1−u)y, which sum to 1. The mean displacement per mark is −u²y, so (1) converges.
- At a birth the parent is uniform in the mass outside A, so it lies in B with probability q, also under P^A (the density factor depends only on whether the parent is in A). q' = (1−r)q + rε, with E q' = q and E q'² − q² = r²q(1−q). Births of size u ≪ y may accumulate infinitely often, but their jumps are centred and square summable while y stays away from 0. So q is a bounded martingale in the full filtration of ρ under P^A, and (3) is its exact variance identity.
- (4): max(y,u) ≤ y+u(1−y) ≤ 2max(y,u) gives min(u/y,1)/2 ≤ r ≤ min(u/y,1), hence both inequalities.
- "Finite variation ⇒ strictly inside". The draft does **not** argue that finite total variation alone keeps the limit off {0,1}, which would be only a positive-probability statement. It starts from q₀ = 1/2 and lets y₀ = δ → 0, so the *expected total* variation tends to 0, and P^A(q_∞ ∈ (1/4,3/4)) → 1 by Chebyshev. This is the right quantitative form.
- Conversely, Theorem 2 needs: ∫Ḡ = ∞ a.s. ⇒ q_∞ ∈ {0,1}. This follows from ∫q(1−q)G dt < ∞ a.s. and Ḡ ≤ 8G + β₀y with ∫y dt < ∞.

## 7. Probability zero and one

- Nonexistence. The initial measure is always Lebesgue. Only the auxiliary interval J = [1−δ,1] varies, and P(Ω_E) ≤ P(e₁∈J) + P^A(q_∞∈{0,1}) ≤ δ + o(1). P(Ω_E) does not depend on δ, so it equals **0**. No zero-one law is needed.
- Existence. The claim is proved P^A-a.s. for each of the countably many finite sets A of atoms of ρ_{t₀}. Exactly one limit equals 1, because Σ_xE q^x_∞ = 1 and at most one limit can be 1. As the e(A) are defined simultaneously for all A, using random A = {e₁,…,e_k} is legitimate. The probability is **1**.

## 8. Simulation (`simulate.py`, evidence only)

s = log(1/y) and q under P^A, with Λ(du) = du/max(1,log(1/u))^p on (0,1/2] and P(X>x) = x^{−a}. 4000 paths, s₀ = 5, q₀ = 1/2. Deaths with u ≤ 1/2 are replaced by their mean drift, and births with u < 0.1y are dropped. "mid" is the share of paths with q ∈ (0.01, 0.99).

| p, a | log moment | theory | E[4q(1−q)] at t = 1, 10, 100, 1000 | mid at the last time |
|---|---|---|---|---|
| 1, 0.5 (draft's example) | infinite | no Eves | 0.865, 0.740, 0.717, 0.713 | 0.95 |
| 0.5, 0.25 | infinite | no Eves | 0.734, 0.530, 0.488, 0.484 | 0.82 |
| 0.5, 1.5 | finite | Eves | 0.687, 0.211, 0.032, 0.005 | 0.01 |
| 0, 1.5 (t ≤ 10) | finite | Eves | 0.376, 0.000 | 0.00 |
| 0, 0.25 (t ≤ 10) | infinite | Eves, see below | 0.367, 0.000 | 0.00 |

The plateau against decay to 0 matches the dichotomy. The second row is also covered by the draft's method: Σσ_k^{−1}U(σ_k) becomes ∫σ^{−3/2}·σ/m(σ)dσ with m(σ) ≍ σ^{3/4}, which is finite.

The last row shows that the logarithmic moment is **not necessary** for an individual Λ. If Λ(du) = du on (0,1/2], then Ḡ(y) ≥ y^{−1}∫₀^y du = 1 for y ≤ 1/2, so the claim of §4.1 is trivial and Eves exist for every finite ν₁. The draft disclaims necessity; "cannot be weakened" must be read as "among conditions on ν near 1 only".

## Optional clarifications

1. "Cannot be weakened" in the verdict: add the qualification above, perhaps with the example.
2. Lemma 2: say explicitly that the chain y is autonomous Markov under P^A, so E^A_δ depends only on δ, and that P(Ω_E) does not depend on δ.
3. F_N(s) ≤ F(s) − F(0); the draft uses the weaker F(s). Harmless.
4. §4.4: T should range over a countable set (integers). Implicit in the text.
5. The literature section should mention Achaz–Lambert–Schertzer, below: it discusses Labbé's CDI conjecture.

## Literature

Searched: OpenAlex (22 titles returned as citing the paper, all scanned; phrase queries), zbMATH Open (3 queries), Crossref (one query answered, another failed twice), the arXiv API ("sequence of Eves", "Eve property", Fleming–Viot with Λ or lookdown, up to December 2026), and general web search including one restricted to zenodo.org and hexagonmath.org. **No resolution of Conjecture 1.10 or of the second assertion of 1.12 was found.**

Papers downloaded; searched by text and read around the hits, not in full:
- arXiv:2405.10193 (Siri-Jégousse–Wences, v4 2026): no mention of Eves or Labbé.
- arXiv:2503.01320 (Véchambre, v2 July 2026; dust): cites Labbé only for the unification of flows and lookdown.
- arXiv:1506.07298 (Griffiths–Mano): Λ = δ₁, outside the setting; no mention.
- arXiv:2308.09218 (Blancas et al.): finitely many types; order of disappearance under coming down from infinity, not the persistent regimes.
- arXiv:1404.3682 (Gufler): cites Labbé for constructions only.
- arXiv:1801.00683 (Achaz–Lambert–Schertzer): restates Labbé's Conjecture **1.8** (CDI); nothing on 1.10 or 1.12.
- arXiv:1305.6245 and 1205.0764 (Duquesne–Labbé; Labbé): branching analogues, no theorem on these Λ-Fleming–Viot regimes seen.

Not reached or not done: Semantic Scholar citations (no usable answer), MathSciNet, Google Scholar, the theses in the citation list, and the full texts of the remaining citing papers (for example those on the fixation line and block counting process of Λ-coalescents, coalescences in continuous-state branching processes, and generalized Fleming–Viot processes with immigration), judged by title only. An empty search is weak evidence of novelty.

## Not checked

- Standard facts taken as known: the lookdown conditional i.i.d. property, coalescent duality, Schweinsberg's criterion in the Ψ form, Proposition 1.3 of the paper.
- The two earlier repository drafts mentioned in the literature section of the draft; nothing depends on them.
- The scripts are floating point; they support the proof and are no part of it.

## Scripts

`python check_generator.py` (about 10 s) and `python simulate.py` (about 30 s), with numpy ≥ 2. Outputs are as quoted above.
