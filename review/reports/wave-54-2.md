---
id: Wave 54.2
rank: 198
path: results/graphs-and-algorithms/wave-54-2-strong-avoidance-order-12/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Burcroff–Defant (arXiv:1907.09451) give the k=2 seed; He, Zenodo 24700832 (1 Dec 2026) treats Conj. 7.3 and Q 7.2 of the same section, not Q 7.1
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The weighted three-block lift gives an order-12 element of SAv_{k^3}(12...(k+1)) for every k >= 2, answering the first sentence of Burcroff–Defant Question 7.1; proof checked in full, the Zenodo record matched by abstract is about different questions.
---

## 1. Statement reviewed

For every $k\ge2$ there is $\pi\in S_{k^3}$ of order exactly 12 with $\mathrm{LIS}(\pi),\mathrm{LIS}(\pi^2)\le k$. Source: Burcroff–Defant, arXiv:1907.09451v2, §7, Question 7.1 (opened): "Does there exist a permutation $\pi\in\mathrm{SAv}_{k^3}(\mathrm{id}_{k+1})$ of order greater than 4 for every $k\ge2$? More generally, what are the orders …?" The entry answers the first sentence (order 12 > 4) and says the second is open; the header scope line is accurate. The Zenodo record 24700832 named in the assignment is about Conjecture 7.3 and Question 7.2 (all-power avoidance; $\Xi(2341)$) and does not contain or imply the entry's statement; see `review/notes/zenodo-compare-pre-dec2.md` §6.

## 2. Correctness

Read in full. Recomputed: exterior map $f(a,b,c)=(c,1-a,1-b)$ has $f^3=\mathrm{id}$, $f^2(a,b,c)=(1-b,1-c,a)$; interior map lands in the target block's shape $(w(c),w(a),w(1-b))$ and has cube the identity on every orbit of ordinary blocks; the second-power interior map $(i,j,h)\mapsto(w(1-b)-1-j,w(c)-1-h,i)$ (valid since the exceptional block is fixed, so it is never an intermediate block for an ordinary source). LIS of $\pi$: in each $c$-slice, positions increase with $(a,b)$ while target blocks decrease, so an increasing subsequence meets one block per slice, and inside an ordinary block it uses at most one point per value of $h$ (bound $w(c)$); total $\le w(0)+w(1)=k$. Same for $\pi^2$ with $a$-slices and bound $w(a)$. Seed: $53827614$ has cycles $(157)(2384)(6)$, order 12; square $78431652$ (recomputed); both have LIS 2.

One imprecision, annotated in the proof file: the exterior map has a second fixed block $(1,0,1)$ (shape $(k-2)^3$), not only $(0,1,0)$. There the ordinary interior map $(i,j,h)\mapsto(h,k-3-i,k-3-j)$ has order 3 and the LIS arguments treat it as an ordinary block, so the order is still $\mathrm{lcm}(3,12)=12$ and nothing changes.

## 3. Edge cases and hypotheses

$k=2$: the seed itself in $S_8$. $k=3$: $w(1)=1$, ordinary blocks of size 1–4, still order 12. Exactness of order 12 needs at least one 3-orbit of nonempty blocks, which holds for $k>2$. Script confirms $2\le k\le26$.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Burcroff–Defant, arXiv:1907.09451v2, §7, Q 7.1; seed 53827614; $\zeta_k$ | question, seed | opened (PDF) |
| He, Zenodo 10.5281/zenodo.24700832 (mentioned, non-overlap) | — | opened record and PDF; Thms 1–2 read |

## 5. Prior work

Queries. arXiv API: `abs:"strongly avoid"` (→ arXiv:2604.25912 strongly avoiding 132, enumeration; 2404.01597 312/231; 2405.03268 chains; 1907.09451 source), `abs:"strong pattern avoidance"`, `abs:"powerful pattern avoidance"` (0), `all:Burcroff AND all:Defant` (source only relevant). Zenodo API (newest, 25): `"strongly avoid"` (3 unrelated), `Burcroff Defant` (37 hits; relevant: He 24700832, 24700836, 24700848 — Conj. 7.3/Q 7.2, Conj. 7.2/Bóna–Smith Q 5.2, powerful 321 — none on Q 7.1), `1907.09451` (0), `"strong avoidance" AND permutation` (0), `"order 12" AND permutation AND avoid` (0). Local file of He's abstracts: `Burcroff` (same three), `strong(ly)? avoid|order spectr|2341|cyclic action` (25 hits, none on Q 7.1). GitHub not reachable. Classification NO-EARLIER-MATCH (a negative search result); the $k=2$ seed is the source's.

## 6. Reproducibility

`python3 results/graphs-and-algorithms/wave-54-2-strong-avoidance-order-12/checks/strong_avoidance_lift.py` → exit 0, 0.1 s, `Exact order 12 and both LIS lengths k verified for every 2 <= k <= 26.` (as baseline). Code read: builds exactly the lift of the proof (two fixed blocks included), asserts bijectivity, LIS of $\pi$ and $\pi^2$ equal to $k$, order 12. SANITY-ONLY. Replay section added.

## 7. Changes made

- 45d0147 [Wave 54.2] Add prior-work and replay sections; note the second fixed block
- 7b41d96 [campaign] Compare Wave 54.2 and Wave 19.3 with Zenodo 24700832, 24665844

## 8. Open gaps and coordinator requests

No gap. `review/ZENODO-OVERLAPS.md`: Wave 54.2 is not an overlap with 24700832 (different questions of the same §7); it can be dropped from the table. No catalog change required; optional credit append: `He, Zenodo 10.5281/zenodo.24700832 (1 Dec 2026) treats Conjecture 7.3 and Question 7.2 of the same section (all-power avoidance), not Question 7.1.` Rank: no change on account of prior work.
