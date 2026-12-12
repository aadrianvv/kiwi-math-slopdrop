---
id: Wave 31.8
rank: 82
path: results/analysis-probability-and-optimization/wave-31-8-online-embedding-alternating-asymptotic/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Altschuler–Dubroff–Tikhomirov arXiv:2608.19050 Conj. 1.10(1) (v1 only); identity-case recursion technique Arlotto–Mossel–Steele RSA 2016
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The large-continuation expansion of the source's Bellman map and its iteration along the right spine correctly prove Conjecture 1.10(1) with c_alt = D²/16 ≈ 0.4883197 and an n log n term (D²−4)/24; credit for the Arlotto–Mossel–Steele identity analogue was added and an unbundled size-250 screen is now marked as such.
---

## 1. Statement reviewed

β(π) = minimal expected number of iid uniform observations to embed π online (source
definition). Alt_n = (2,1,4,3,…) with a final singleton for odd n (source Def. 1.9). Claim: with
x_* ∈ (0,1) the root of (1/x − x)/2 + log x = 1, D = √x_* + 1/√x_*,
β(Alt_n) = (D²/16) n² + ((D² − 4)/24) n log n + O(n), and D²/16 = min_{0<x<1}
(1+x)(1−log x)/(8(1−x)). Source: arXiv:2608.19050v1 (Aug 2026, opened, only version),
Conjecture 1.10(1): "The limit c_alt exists and admits the explicit variational formula c_alt =
min_{x∈(0,1)} (1+x)(1−log x)/(8(1−x)) ≈ .4883." The entry proves exactly this clause (plus a
second-order term) and explicitly does not claim clauses (2)–(3). Scope line accurate.

## 2. Correctness

Read in full and rederived: the positive-part reformulation of source Theorem 1.1 (convexity of
p/x + q/(1−x)); the substitution z = t² + dt, x = u/t giving I_t(d) (rechecked the algebra
t³/(t−u) = t² + tu + tu²/(t−u)); D_0 = √2; E_p = (A²+AB+B²)/3 = (D_p² − p)/3; the O(t^{−2})
positive-part error near simple roots and the fixed boundary for p = 0; the square-root expansion
C_p = E_p/2 − D_p²/8 = (D_p² − 4p)/24; the tree structure of Alt_n (root 2, left singleton of
cost 1, right subtree Alt_{n−2}; b_0 = β(∅) = 0 or β(Alt_1) = 1); the iteration
t_{m+1} = t_m + D/2 + C/t_m + O(t_m^{−2}) ⇒ t_m = (D/2)m + (2C/D) log m + O(1) ⇒
b_m = D²m²/4 + 2Cm log m + O(m), and n = 2m or 2m+1; §3 identification (I_∞ = (1/x − x)/2 + log x,
derivative sign of the objective equals the sign of 1 − I_∞, value (1+x_*)²/(16x_*) = D²/16).
Periodic-block extension read for coherence (right spine of τ⊕σ is the spine of τ continued into
σ; left subtrees unchanged). Independent numeric recompute (not bundled; exact closed-form
Bellman integral, 30 digits, bisection): iterating F(1,·) to n = 2400 gives
(β(Alt_n) − c_alt n²)/n − ((D²−4)/24) log n = 0.3919, 0.3899, 0.3888, 0.3881, 0.3878 at
n = 200, 400, 800, 1600, 2400 — consistent with the O(n) remainder.

## 3. Edge cases and hypotheses

Odd n starts from Alt_1 (cost 1), even from ∅; both covered. The O_p constants are for fixed
p (p = 1 here; p ∈ {0,…} finitely many for a fixed block). The iteration needs t_m → ∞, guaranteed
by F(p,q) ≥ q + 1.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Altschuler–Dubroff–Tikhomirov, arXiv:2608.19050v1, Thm 1.1, Def 1.9, Conj 1.10, Thm 1.5 | Bellman recursion; target | opened, §1 read; Thm 1.1 formula matches the entry's F |
| Arlotto–Mossel–Steele, arXiv:1412.7985 (RSA 2016), Thm 1 | (added) identity analogue n²/2 ≤ β ≤ n²/2 + n log n | opened, Thm 1 read |
| Gnedin–Seksenbayev, arXiv:1904.11213 | (added) dual-problem log expansion | abstract and grep of text |

## 5. Prior work

Queries: arXiv API `abs:online AND abs:permutation AND abs:embedding` (sorted by date: only the
source); arXiv listing of 2608.19050 (v1 only); Semantic Scholar citations (rate-limited, 429, not
obtained); arXiv `ti:"Quickest online selection"`; `au:Gnedin AND abs:increasing AND
abs:subsequence`. No later proof of Conj. 1.10(1) found. The method is the natural extension of
AMS's recursion analysis to a nonzero left cost. `NO-EARLIER-MATCH` (source dated Aug 2026; the
search window for follow-ups is short).

## 6. Reproducibility

Proof uses no computation. `python3 checks/online_embedding_alternating.py`: exit 0, 1.6 s,
output matches baseline (x* 0.17744103929852641…, constant 0.48831974218911265…, log coefficient
0.15887982812607510…). The text's "no split beating the alternating update through size 250"
screen is not in the bundled script; now labelled as not bundled. Added a Reproducibility section.

## 7. Changes made

- 2fd58d2 [Wave 31.8] Credit Arlotto-Mossel-Steele and document replay
- 610cf50 [Wave 31.8] Note dual-problem expansion reference; campaign header
- (this commit) [Wave 31.8] Add review report

## 8. Open gaps and coordinator requests

None. ARCHIVE-REQUESTS candidate: the size-250 floating-point screen for Conj. 1.10(2)–(3)
mentioned in the original text is not bundled. Rank 82 reasonable.
