---
id: Wave 46.8
rank: 65
path: partials/wave-46-8-minimally-strong-digraph-log-asymptotics/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 368346 unanswered; OEIS A130768 values only; Pérez-Giménez–Wormald (arXiv:1005.1285) count all strongly connected digraphs, not arc-minimal ones
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The union upper bound and the junction-separated ear construction correctly give m ln n − 2(m−n) ln ln n − O(n) ≤ ln A_{n,m} ≤ m ln n + O(n) and ln A_n ∼ 2n ln n; edits fix conventions/quantifiers, the arc-bound credit and the replay description.
---

## 1. Statement reviewed

A_n = number of arc-minimal strongly connected simple digraphs (no loops, 2-cycles allowed) on
[n] labelled; A_{n,m} those with m arcs. For n ≥ n_0, with absolute constants:
2n ln n − 2n ln ln n − O(n) ≤ ln A_n ≤ 2n ln n + O(n), and for all n ≤ m ≤ 2n − 2⌊n/ln n⌋,
m ln n − 2(m−n) ln ln n − O(n) ≤ ln A_{n,m} ≤ m ln n + O(n). Source: MO 368346 (Galvin, 2020;
fetched via API, 0 answers, one comment by Royle pointing to the MSD catalog page): "Is anything
known about the number of minimal strongly connected digraphs on n labeled nodes? … no generating
function or asymptotic estimate is given." Convention checked: brute force gives 1, 5, 58 for
n = 2, 3, 4, matching A130768 (offset 2), so 2-cycles count — same as the entry's n(n−1) arcs.
It is a partial answer (leading log only); the "Partial Theorem" category and header are accurate.

## 2. Correctness

Read in full (no Lean): upper bound (every SC digraph contains out- and in-arborescence at a
common root; union has ≤ 2n−2 arcs, hence is the whole minimal digraph; (eN/j)^j with N = n(n−1)
gives (2n−2) ln(en/2) and m ln(en²/m) ≤ m ln n + m). Lower bound: junctions at odd positions
1,…,2q−1 of the backbone cycle of length d ≥ 2q (position 2q ≤ d separates the wrap); every
backbone arc has a non-junction endpoint with in- or out-degree 1; ears have in/out-degree 1;
arc count d + 2v = m; injectivity (backbone labels fixed, the cycle and each ear's two
neighbours recover all choices). Estimates re-derived: ln (d−q)! ≥ (d−q) ln n − (d−q) − n/e −
q ln n ≥ d ln n − O(n) (q ln n ≤ n); ln q = ln n − ln ln n − O(ln n / n). With d = 2q the
lower bound for A_n follows (2q ln n ≤ 2n). All correct.

## 3. Edge cases and hypotheses

m = n (v = 0): bound (n−q)! ≤ (n−1)! = A_{n,n}, consistent. u_w = z_w gives a 2-cycle, allowed
by the convention. d ≥ 2q is exactly the stated range limit m ≤ 2n − 2q. q ≥ 1 needs n ≥ 3 (n
large anyway). Upper bound needs 2n−2 ≤ N/2, true for n ≥ 4.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 368346 | source question | opened (API: question, answers, comments) |
| OEIS A130768 | small values, convention | opened (JSON); values 1, 5, 58 re-derived by brute force |
| Arcos-Argudo–García-López–Pozo-Coronado, DAM 263 (2019) 35–41 | 2n−2 bound pointer | DOI checked on Crossref; arXiv:2412.15788 version opened, §1 states n ≤ m ≤ 2(n−1) citing Bang-Jensen–Gutin and Berge; credit expanded accordingly |
| García-López–Marijuán, Discrete Math. 312 (2012) 737–744 (arXiv:1004.4827) | structural background (added) | abstract read; journal data via Crossref |
| Pérez-Giménez–Wormald, arXiv:1005.1285 | distinction (all SC digraphs) | title/abstract checked |

## 5. Prior work

Queries: arXiv `all:"minimal strong digraphs"`, `all:"minimally strong"`, `all:"minimal strongly
connected digraphs"`, `all:"minimally strongly connected"`, `abs:"minimal strongly connected" AND
abs:number` (hits: 1004.4827, 2311.02963, 2412.15788, 2503.06718 — structural, no counting);
web search "number of minimal strong digraphs labeled vertices asymptotic enumeration" (only
Pérez-Giménez–Wormald / Wright-type results for all SC digraphs); OEIS A130768 entry (no formula,
no asymptotics). `NO-EARLIER-MATCH`.

## 6. Reproducibility

`python3 checks/check-minimally-strong-ear-family.py`: exit 0, 0.47 s, "6736 distinct labelled
digraphs independently checked …" (matches baseline). Code read: exhaustive over the family for
five (d,q,v), checks strong connectivity, every-arc minimality, arc count, distinctness; 6736 =
Σ (d−q)! q^{2v} (recomputed). SANITY-ONLY. Added Reproducibility section.

## 7. Changes made

- bdb32d6 [Wave 46.8] State conventions and quantifiers; sharpen credit; document replay
- (this commit) [Wave 46.8] Add review report — campaign header line, journal pages

## 8. Open gaps and coordinator requests

None. Rank 65 is perhaps slightly generous for a leading-log estimate whose lower-bound
construction is short, but it answers an unanswered MO question; no change requested.
