---
id: Wave 46.6
rank: 158
path: self-posed/wave-46-6-universal-fringe-coverage-unordered-trees/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends Wang–Huang arXiv:2507.16730 (2025; avoider equation, size-only dependence, fixed-shape theorem, uncited before); GW analogue is Cai–Devroye ALEA 2017
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The localisation of the universal fringe-coverage size L_n on at most two values around log_{1/ρ}(αn/ln n) for uniform series-reduced trees counted by leaves is correct; its key structural input (avoider counts depend only on the size of the forbidden shape) and the fixed-shape theorem answering MO 496514 are Wang–Huang 2025, now credited.
---

## 1. Statement reviewed

Uniform rooted unlabeled trees with n leaves and no unary vertex (series-reduced; A000669). L_n =
max k such that every such shape with ≤ k leaves is a fringe subtree. With ρ = radius of
T(z) = Σ t_j z^j, G(z) = z + 1 + 2h(z) − 2 ln 2, α = 1/(ρG'(ρ)), b_n = log_{1/ρ}(αn/ln n): for each
fixed ε ∈ (0, 1/2), P(⌊b_n − ε⌋ ≤ L_n < ⌈b_n + ε⌉) → 1. Self-posed follow-up to MO 496514 (fetched via
StackExchange API: question, 0 answers, 2 comments), which asks only the fixed-shape question; the
entry says it does not claim that part. Model conventions (no unary vertices, leaf count, unlabeled,
unordered) match the MO question. No Lean.

## 2. Correctness

Targeted read of the whole file. Checked in full: 2T = z − 1 + e^{T+h} (root leaf or multiset of ≥ 2
children); ρ ∈ (0,1) (t_{m+n} ≥ t_m t_n/2, t_4 = 5); the critical system giving G(ρ) = 0; the avoider
equation 2A = z − 1 − t z^k + e^{A+h_A} (each forbidden k-leaf tree has all children avoiding, so
exactly t z^k is removed — size-only dependence); the bound D(U) = O(tU^k) (inequality
1 − e^{−x} ≤ x, D(U^i) ≤ U^{(i−1)k} D(U), absorption for large k) and |D(w)| ≤ Ct|w|^k,
H = O(t|z|^{2k}) on |z| ≤ r_0 < √U; the perturbed critical equation G(R) = tR^k + 2H(R) and
R = ρ + tρ^k/G'(ρ) + O(kρ^{2k}), ln(R/ρ) = tαρ^k + O(kρ^{2k}) (recomputed); the local form
(A − J)e^{−(A−J)} = ½ e^{J+h_A}; p_t = (1+o(1)) exp(−tαnρ^k) with nkρ^{2k} = O((ln n)^3/n);
first moment at k_− (t_{k_−} = O(n/(ln n)^{5/2}), exponent n^{−ρ^{−ε}}), downward closure (new root
over S and k − j extra leaves), second moment at k_+ (mean ≥ c n^{1−ρ^ε}/(ln n)^{5/2} → ∞,
Var/mean² ≤ 1/mean + p_2/p_1² − 1 → 0); "at most two values" since 2ε < 1. Constant check:
C = √(ρG'(ρ))/(2√π) = √(1/α)/(2√π) = 0.20638…, matching A000669's c = 0.2063814446…; 1/ρ matches
d = 3.5608393….
Read for coherence only: the uniformity in k of the Δ-continuation and the O(1/n) transfer
(paragraph "For clarity…"). It is argued at sketch level (perturbations tz^k, H → 0 uniformly on a
fixed region, Rouché covers, explicit local inverse of w e^{−w}), which is the standard route to a
uniform square-root transfer; I found no error but did not write out the uniform transfer estimate,
hence confidence medium.

## 3. Edge cases and hypotheses

k ≥ 2 (k = 1 is the leaf); "large k" absorptions are within k = b_n + O(1) → ∞; t ∈ {1,2} suffices
for the second moment; ε < 1/2 needed for the two-value claim.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 496514 | source question | opened (StackExchange API, body and comments) |
| Wang–Huang arXiv:2507.16730 (added) | Eq. (5) and size-only dependence; Theorem 10 (fixed shape) | PDF opened; §§3–4 read |
| Cai–Devroye arXiv:1602.03850, ALEA 14 (2017) 579–611 (journal ref added) | analogous threshold K_n for conditioned GW trees | PDF opened (abstract, §1 statements); journal data from web search |
| Seelbach Benkner–Wagner arXiv:2105.04231 (added) | context | abstract |
| Ralaivaosaona–Wagner ANALCO 2015 | context | not opened (link kept) |
| OEIS A000669 (added) | constants ρ, C | opened (JSON) |
| Left to Solve mo-496514 / PR 223844 | Lean proof of fixed-shape statement | page opened: Lean `OMA.S_mo_496514.main`, ratio → 1 for fixed K; credited 2026-12-09; GitHub not reachable from this environment |
| Flajolet–Sedgewick | singularity analysis | standard |

## 5. Prior work

arXiv API (newest first): `abs:"fringe subtrees"` (16; read all titles; relevant: Cai–Devroye
1602.03850, Seelbach Benkner–Wagner 2105.04231 and 2003.03323, Kortchemski–Vetter 2607.22291 on rare
patterns in Bienaymé trees, Berzunza–Holmgren–Janson 2604.06012 via web search), `abs:fringe AND
abs:unordered AND abs:trees` (0), `all:2507.16730` (only the paper), `abs:"series-reduced" AND
abs:trees` (4, none relevant). MO comment by the asker points to Wang–Huang 2507.16730, which
contains the fixed-shape answer and the size-only observation; not cited by the entry before.
Zenodo API: `"fringe subtree"` (1: plane-tree fringe statistics, 2026-09, unrelated),
`"fringe subtrees"` (2 He records, unrelated), `"496514"` (0 relevant), `"series-reduced" trees`,
`"unary vertices" leaves random tree subtree` (nothing relevant in top 25). Local He records:
`fringe` (11), `496514` (0), `series-reduced` (0), `0.2808|3.5608` (0). The coordinator's candidate
record 25026487 ("Shape probabilities, collisions and fringe diversity in critical beta-splitting
trees", 9 Dec 2026, from abstract) concerns Aldous's critical beta-splitting model (largest repeated
clade, distinct shapes); it is not about uniform series-reduced trees or universal coverage —
unrelated, PDF not needed. Classification NEW-EXTENSION: the fixed-shape theorem and the structural
observation are Wang–Huang; the quantitative radius perturbation uniform in k and the two-point
coverage threshold are not found elsewhere.

## 6. Reproducibility

`python3 checks/check-universal-fringe-coverage.py`: exit 0, 1.1 s, `970 exact equal-size avoidance
tests…`, ρ = 0.2808326669842004, α = 1.86830957648007, ratios → 1 (matches baseline last line
`24 2 1.00000000001`). Code read: exact brute-force check of the avoider recurrence (n ≤ 10, k ≤ 5,
all 1- and 2-sets) and mpmath root-finding with truncated series. Not needed by the proof
(SANITY-ONLY). Reproducibility section added.

## 7. Changes made

- 1f03d5d [Wave 46.6] Credit Wang-Huang 2025 for the fixed-shape theorem and size-only avoider counts; add replay section

## 8. Open gaps and coordinator requests

No mathematical gap; the uniform transfer is sketched (see §2). Requests:
- `catalog.tsv` credit column: "Fixed-shape theorem (answer to MO 496514), avoider equation and its dependence on the shape size only: Wang–Huang, arXiv:2507.16730 (2025), Eq. (5) and Thm 10; Lean proof Left to Solve PR 223844. Coverage threshold for conditioned GW trees: Cai–Devroye, ALEA 14 (2017). New: uniform radius perturbation and the two-point threshold for this model."
- `catalog.tsv` scope / `RANKING.md` blurb: replace the last sentence "Prior fixed-shape theorem and thresholds in other tree laws credited." by "Fixed-shape theorem and size-only avoider counts are Wang–Huang (2025); GW analogue Cai–Devroye (2017)."
- Rank 158: reasonable for a clean extension of a 2025 result.
