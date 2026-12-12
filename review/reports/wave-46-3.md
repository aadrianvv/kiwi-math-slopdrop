---
id: Wave 46.3
rank: 107
path: results/posets-and-topology/wave-46-3-shattered-partition-log-lower-bound/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 220321 unanswered; Left to Solve only refuted a degenerate mis-statement; key fact is the classical product-colouring bound (Harary–Hsu–Miller 1977 for q = 2)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The family of q-colourable edge sets of K_t satisfies the projection hypothesis for any c < 1 − 1/q and needs exactly ⌈log_q t⌉ shattered parts, so the answer to MO 220321 is no and Θ_c(log n) is the truth; argument correct, statement and credits added.
---

## 1. Statement reviewed

Fix 0 < c < 1. Over all S ⊆ {0,1}^n with |P_A(S)| > 2^{c|A|} for every nonempty A, the least number of
shattered parts partitioning [n] is Θ_c(log n): O_c(log(n+1)) always (Sauer–Shelah iteration), and
≥ ⌈log_q t⌉ (t the largest with C(t,2) ≤ n, q ≥ 2 with 1 − 1/q > c) for an explicit S. Source: MO 220321
(Lewko, Oct 2015; fetched via API: 0 answers, 0 comments) asks whether a bound M(c) independent of n
exists, "or at least" whether log n can be reduced. The entry answers both negatively. The
nonempty-A convention is necessary (for A = ∅ the strict inequality fails for every S) and is
stated openly; the c ≥ 1 remark is correct. Header scope line accurate. Added a Statement section
quoting the question.

## 2. Correctness

Read in full (short proof). Projection bound: bichromatic edges of a random q-colouring form a
q-colourable set of expected size (1 − 1/q)|A|; all its subsets are in P_A(S); the size is an integer
≥ (1 − 1/q)|A| > c|A| for |A| ≥ 1, so the strict inequality holds. Shattered ⇔ q-colourable (all-ones
pattern; downward closure). Partition of E(K_t) into M q-colourable parts ⇒ vertex colour vectors in
[q]^M are pairwise distinct ⇒ t ≤ q^M; converse by first differing digit. Padding with free
coordinates: if A meets old coordinates in A₀ ≠ ∅, |P_A| = |P_{A₀}|·2^{|A∖A₀|} > 2^{c|A|}; if A₀ = ∅,
2^{|A|} > 2^{c|A|} as c < 1; restricting a shattered partition to the old coordinates keeps it
shattered. t ≈ √(2n) gives Ω_c(log n). Upper bound: VC < δa would give ≤ Σ_{j≤δa} C(a,j) ≤ 2^{h₂(δ)a} <
2^{ca} patterns (δ < 1/2); each step removes ≥ max(1, δa) coordinates, so O_c(log(n+1)) steps. All
correct.

## 3. Edge cases and hypotheses

n small: t = 2 for n = 1, 2 gives the trivial bound 1. The construction needs q ≥ 2 with 1 − 1/q > c,
which exists for every c < 1. Empty S or A = ∅ handled by the stated convention.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 220321 (Lewko 2015) | source | opened via API; question quoted |
| Left to Solve page mo-220321 | prior formal "refutation" | opened: "Refutation of a mis-stated version … the problem itself is still open"; degenerate S = ∅, n = 0 noted there |
| lefttosolve2/open-math-agents PR 89395 | same | not accessible (github.com unreachable from this environment) |
| Sauer–Shelah; binomial entropy tail | upper bound | standard |
| Harary–Hsu–Miller, J. Graph Theory 1 (1977) 131–133 (added) | q = 2 case of the product-colouring fact | metadata via Crossref; statement standard |

## 5. Prior work

Queries: MO/MSE API search "Sauer-Shelah partition", "shattered partition coordinates", linked
questions of 220321; web "partition coordinates into shattered sets Sauer-Shelah decomposition every
projection exponentially large lower bound log n", "shattered sets cover ground set q-colorable /
k-colorable edge sets complete graph VC dimension"; Left to Solve page. Nothing answers the question;
the only prior "resolution" is the degenerate Lean statement at Left to Solve, which the site itself
labels a mis-statement. `NO-EARLIER-MATCH`; ingredients classical, now credited.

## 6. Reproducibility

No computation. Added a one-line Reproducibility section.

## 7. Changes made

- 749ef09 [Wave 46.3] Add statement, prior-work and reproducibility sections
- (this commit) [Wave 46.3] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None. `catalog.tsv` credit column suggestion: "Nondegenerate answer to MO 220321: Θ_c(log n) parts
are necessary and sufficient (q-colourable edge sets of K_t; product-colouring bound, Harary–Hsu–Miller
1977 for q = 2). Left to Solve's Lean disproof concerns a degenerate mis-statement." Rank 107 is
reasonable (short, elementary, but a clean complete answer).
