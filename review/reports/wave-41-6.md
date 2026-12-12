---
id: Wave 41.6
rank: 140
path: results/enumerative-combinatorics/wave-41-6-bigram-trail-determinant/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — Z. He, Zenodo 10.5281/zenodo.25030142 (10 Dec 2026), Thm 1 (same row-summed matrix-tree coefficient formula) and Thm 3 (A(n) ~ 2n(n!)^n, supersedes the lower bound)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The n^O(n) determinant-coefficient formula for MO 181224 and the fixed-deficit limit W_r(n)/(n!)^n → r+1 are correct, but the same formula (with exp(O(n log n)) bit cost) and the full asymptotic A(n) ~ 2n(n!)^n are in He's Zenodo note of 10 Dec 2026; credit, statement and replay documentation rewritten.
---

## 1. Statement reviewed

A(n) = number of words over n letters (empty word included) with no repeated factor of length
≥ 2, overlaps counting. The entry proves: (a) an exact formula
A(n) = 1 + n + Σ_q binom(n,q)[q C_q + q(q−1) O_q], where C_q, O_q are sums over outdegree
vectors d of F(d;t)·[X^e] E_{d_t}(X) det D (row-summed out-Laplacian minor with entries built
from elementary symmetric polynomials), evaluable in n^{O(n)} arithmetic operations; (b) for
fixed r, W_r(n)/(n!)^n → r+1, W_r = words using exactly n²−r bigrams; (c) A(n) = Ω(n(n!)^n).
Source: MO 181224 (Huggins, 18 Sep 2014; fetched through the StackExchange API; 0 answers,
7 comments). The question asks for a combinatorial formula "closed form or … somewhat tractable
summation" or an asymptotic G(n) with A/G → 1. The entry answers the first alternative
(whether n^{O(n)} counts as "tractable" is a judgment, stated as such) and says explicitly it
does not give G(n). Conventions (empty word counted, loops allowed once, overlaps count) match.
Old scope line "retained scope is the n^O(n) determinant and asymptotic" overstated "asymptotic"
(only a lower bound is proved); replaced.

## 2. Correctness

Targeted read of the whole file. Checked in full: the multilinearity step (row i of the
out-Laplacian for a fixed out-set T_i, weighted by Π_{T_i}x, summed over #T_i = d_i gives
off-diagonal −x_j E_{d_i−1}(X∖x_j) and the stated diagonal; loops enter weights only); the
indegree vectors e = d and e = d − 1_s + 1_t; the q = 1 case (gives the n loop words, A(1)=3);
the last-exit/BEST factor d_t!Π(d_i−1)! including d_t = 0 and s = t; the support-sum symmetry
factors q and q(q−1); the complexity count. For (b): recomputed W_0 = n·n^{n−2}·n!·((n−1)!)^{n−1}
= (n!)^n; closed omissions with r vertices number (n)_r with factorial ratio ~n^{−r}; open
omissions (path t→s of length ℓ plus disjoint cycles) number (n)_{r+1} for each ℓ = 1..r with
ratio ~n^{−r−1} (fixed root); all other configurations have a smaller vertex count and ratio
O_r(n^{−r}) resp. O_r(n^{−r−1}); tree survival ≥ 1 − 2r/n. Limit 1 + r ✓. For (c): the lower
bounds per vertex-disjoint omission and (n)_r/n^r ≥ c for r ≤ √n; Σ_{r≤√n}(r+1) ≍ n ✓.
The result (b) at fixed r agrees with He's Theorem 2 at x = 0 (open part ~ r(n!)^n).
No error found.

## 3. Edge cases and hypotheses

n = 1 (only loops); terminal with outdegree 0 (open trails); s = t needs d_t > 0; words on fewer
than n letters handled by the binomial support sum; for fixed r and large n every letter is
active, so W_r counts full-support words only, as used.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 181224 question and comments (Ventullo, McKay, 19 Sep 2014) | question; trail model; max-length determinant | opened (StackExchange API: body and all comments) |
| OEIS A246536 | initial values | opened (JSON, revision 12, 21 Jan 2026) |
| BEST theorem, directed matrix-tree theorem | last-exit count, determinant | classical; proof of the last-exit count is given in the file and checked |
| Left to Solve, mo-181224 / PR #42187 | prior formal identity | page opened: Lean statement = double sum over T ⊆ pairs, D ⊆ T with adjacency-matrix powers; site's statement check "Too weak", reviewed 2026-12-03; PR itself on github.com not reachable from this environment |
| He, Zenodo 25030142 (added) | — (prior statement) | PDF opened and read: §§1–7, Theorems 1–3, references |

Original "Prior-art boundary" text (replaced): "The pair-simple-trail observation, directed
matrix-tree theorem and BEST/last-exit count are classical. The new exact part here is replacing
the enumeration of all allowed subdigraphs with one column-degree coefficient of a row-summed
determinant for each outdegree vector, giving the (n^{O(n)}) formula. [OEIS A246536] supplies the
initial values and only a de Bruijn lower bound; the source explicitly asks for a tractable
summation *or* a first-order asymptotic. Searches by title, question number, OEIS number, digraph
trails and BEST did not locate the same coefficient formula or the near-full result. Priority is
provisional. [Left to Solve's partial/formal record] displays a distinct powerset-of-powerset
walk-inclusion–exclusion formula over all pairs. It is not the degree-vector determinant
compression above; a direct evaluation of the displayed triple sum uses (3^{n^2}) pairs of subsets
before the matrix walk operations. Accordingly, the original question has a prior formal
replacement formula on record, not a clean claim that no exact identity of any sort existed."
Original header credit: "Credits Left to Solve PR #42187 (exponential 2^Theta(n^2)
inclusion–exclusion, marked mis-stated); retained scope is the n^O(n) determinant and asymptotic."

## 5. Prior work

Zenodo API (sorted newest): `"repeated bigram"` (0), `A246536` (1 hit: **He, 10 Dec 2026**),
`"MathOverflow 181224"` (0), `"without repeated bigrams"` (He only), `"directed trails" "complete
looped digraph"` (He only), `"no repeated substring" words alphabet` and `Huggins substrings
alphabet` (noise; nothing else relevant in the top 25). arXiv API (by date): `abs:"repeated
bigram"`, `all:A246536`, `abs:trails AND abs:"complete digraph"`, `abs:trails AND
abs:"matrix-tree"`, `abs:"Eulerian trails" AND abs:enumerat` (0 each); `abs:"BEST theorem" AND
abs:trails`, `abs:"Eulerian trails" AND abs:"de Bruijn"` (Bals–Pissis–Tinca 2603.12894, fixed
digraph — not this count); `abs:"no repeated" AND abs:substring AND abs:words` (string-algorithm
papers, irrelevant). MO question has no answers; comments give the trail model and McKay's remark
that the maximum-length count is a determinant.

He's note: §2 proves the same last-exit formula (1) for open and closed trails; Theorem 1 is an
exact formula A(n) = 1 + 2n + Σ_{k≥2} binom(n,k)[kC_k + k(k−1)O_k] obtained by summing outgoing
edge choices row by row in a weighted out-Laplacian minor (factorials absorbed into the row sums,
Laurent weights z_i/z_j) and extracting the balance coefficient — the same method as the entry,
organised slightly differently (the entry sums over outdegree vectors outside the determinant and
extracts the indegree monomial). He adds an exp(O(n log n)) bit bound by interpolation and proves
A(n) ~ 2n(n!)^n plus a Rayleigh law for the deficit. Classification KNOWN-RESULT. He's record is
dated 10 Dec 2026, one day after the repository's initial release (9 Dec); the repository records
no drafting date, so no priority statement is made either way. What remains specific: the
outdegree-vector presentation and the fixed-r closed-trail limit (n)_r/n^r → 1 in (b).

## 6. Reproducibility

Proof relies on no computation (SANITY-ONLY). `python3 checks/bigram-trail-determinant.py` →
exit 0, 0.02 s, `1 3 / 2 25 / 3 1885` (matches baseline `3 1885`). `python3
checks/bigram-trail-determinant.py 5` → exit 0, 21.5 s, last line `5 327094648711`. Code read:
direct formula with exact integer polynomials, brute-force trail DFS for n ≤ 3, hard-coded
A246536 values only as comparison targets. The text's claim "reproduces the published values
through n=5" needs argument 5 — now stated; Reproducibility section added.

## 7. Changes made

- 5d42b6a [Wave 41.6] Credit He's December 2026 preprint for the determinant formula; state the theorem
- 83edcc5 [Wave 41.6] Document the sanity-check replay and its n=5 command

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Known result: the same row-summed matrix-tree coefficient formula (exp(O(n log n)) cost) is Theorem 1 of Z. He, Zenodo 10.5281/zenodo.25030142 (10 Dec 2026), which also proves A(n) ~ 2n(n!)^n (Theorem 3). Trail model and max-length determinant: Ventullo and McKay, MO comments (2014). Left to Solve PR #42187: nested-edge-subset inclusion–exclusion, marked mis-stated. Retained: an exposition in outdegree-vector form and the fixed-deficit limit W_r(n)/(n!)^n → r+1."
- `catalog.tsv` scope / `RANKING.md` blurb: "Exact n^O(n) determinant-coefficient formula for the words of MO181224/A246536 and a lower bound A(n) = Ω(n(n!)^n) — the same formula and the full asymptotic A(n) ~ 2n(n!)^n are in He's Zenodo preprint of 10 Dec 2026."
- Rank 140 looks too high: the formula is in He's preprint, which also answers the asymptotic alternative that the entry leaves open; suggest moving it down with the other KNOWN-RESULT entries.
