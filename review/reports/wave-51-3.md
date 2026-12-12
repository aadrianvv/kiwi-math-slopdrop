---
id: Wave 51.3
rank: 69
path: results/enumerative-combinatorics/wave-51-3-grytczuk-pawlik-pleszczynski-planar-abstract-squares/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — source's own Theorem 4 (Rosenfeld counting) with an aggregate edge bound in place of max degree
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Forbidden-suffix counting with the planar edge bound shows G-squares (31 letters) and shuffle G-squares (37 letters) are avoidable whenever every same-length level of G is planar, answering the planar question of Grytczuk–Pawlik–Pleszczyński §4 in its sufficient-alphabet sense; edits add the quoted question and credit the counting method, which is the source's own Theorem 4 technique.
---

## 1. Statement reviewed

For any graph $G$ (loops allowed) on words over an alphabet of size $k$ whose same-length
levels are planar: if $k\ge31$ there is an infinite word with no $G$-square factor (at least
$17^N$ good words of length $N$ when $k=31$); if $k\ge37$, none with a shuffle $G$-square factor
($\ge23^N$). Plus: on exactly six letters some planar $G$ makes every word of length 4 contain a
$G$-square. Source: Grytczuk–Pawlik–Pleszczyński, Symmetry 15 (2023) 1982 (DOI resolved via
Crossref; MDPI PDF and HTML opened), §4 p. 10: "Is it true, for instance, that G-squares are
avoidable for any planar graph G?" Planar $G$ ⇒ planar levels, so the entry covers the
question with a fixed sufficient alphabet; the question does not fix an alphabet, and the
six-letter example shows a fixed small one cannot work. Scope line accurate.

## 2. Correctness

Targeted read, all steps checked:
- Subalphabet reduction. **OK.**
- Counting: $h_n\ge kh_{n-1}-\sum_{2r\le n}f_{2r}h_{n-2r}$ (bad extensions end in a forbidden
  suffix whose prefix is good); induction to $h_n\ge xh_{n-1}$; König. **OK.**
- Ordinary: $f_{2r}\le 2(3v-6)+v=7v-12$, $v=k^r\ge3$; summed series
  $7xk/(x^2-k)-12x/(x^2-1)$ recomputed; at (31,17) the left side is 30.590 < 31. **OK.**
- Shuffle: $f_{2r}\le\tfrac12\binom{2r}r(7k^r-12)$ (one word per ordered pair and partition);
  central-binomial series recomputed; $4k/x^2=148/529<1$; the rational brackets
  $23/\sqrt{381}<1473/1250$, $23/\sqrt{525}>1003/1000$ verified; floating value 36.83,
  certified bound 36.9472 < 37. **OK.**
- General $CB^rk^r$ remark: with $x=k/2$ the correction is $(kC/4)((1-16B/k)^{-1/2}-1)=O(CB)$
  for $k\gg B$. **OK.** Star example defeats the source's $\alpha^n$ max-degree hypothesis
  (checked as $\alpha^n$ in the MDPI HTML). **OK.**
- Six-letter obstruction: octahedron $K_{2,2,2}$ is planar; avoiding words alternate within one
  part; length-4 factor is a loop square. **OK.**

## 3. Edge cases and hypotheses

$3v-6$ needs $v\ge3$ (true for $k\ge31$). Edges between unequal lengths are irrelevant, as
stated. Thresholds 31/37 are sufficient only (stated).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Grytczuk–Pawlik–Pleszczyński, Symmetry 15 (2023) 1982, §2, Thms 2 and 4, §4 | definitions, question, contrast with max-degree hypothesis | opened and read |
| Rosenfeld, EJC 27(3) (2020) P3.43 (arXiv:2006.09094) | counting method (added) | arXiv listing; cited as [13] in the source |
| Bell–Goh 2007; Rampersad EJC 18 (2011) P134 (arXiv:0907.4667) | power-series forbidden-factor count (added) | Rampersad abstract opened |

## 5. Prior work

Queries: arXiv `all:Grytczuk AND all:shuffle` (2308.13882 "Variations on shuffle squares" —
an earlier paper, no constraint graphs; 2503.22043 "Shuffle squares and ordered nest-free
graphs" — opened, no planar/G-square content), `abs:"abstract squares"`, `abs:"constraint
graph" AND abs:squares AND abs:avoid`, `abs:"power series method" AND abs:avoid`; Semantic
Scholar citations of the DOI (4 citing works: two unrelated Symmetry papers, 2503.22043,
"Roots of Binary Shuffle Squares" — none on planar constraint graphs); web
"\"shuffle squares\" \"constraint graph\" planar G-squares avoidable abstract squares". The
WORDS 2025 talk slides found by search could not be downloaded (connection reset). No earlier
answer. The method is the source's own Theorem 4 argument with the bad-suffix count charged
to forbidden words instead of per-word degree, hence NEW-EXTENSION rather than
NO-EARLIER-MATCH. GitHub not reachable from this environment.

## 6. Reproducibility

`python3 …/checks/check-planar-abstract-squares.py` → exit 0, 0.02 s, "Both exact alphabet
bounds verified; all six length-four continuations violate a loop." (matches baseline). It
uses exact `Fraction` arithmetic and exhaustive enumeration of length-4 words for the
obstruction. SANITY-ONLY (the text proves both by hand). Replay line added to the file.

## 7. Changes made

- f5265ab [Wave 51.3] Quote the source question; credit Rosenfeld counting and the power-series method

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` credit column for Wave 51.3, replace "Fixed sufficient
alphabet for planar constraints only; arbitrary prescribed-alphabet claim excluded." with
"Counting is the source's own Theorem 4 (Rosenfeld) method, with forbidden words counted per
level instead of a max-degree bound; fixed sufficient alphabet (31 / 37) for planar
constraints only; arbitrary prescribed-alphabet claim excluded." Rank 69: given that the
method is a light adaptation of the source's own argument, the rank is if anything generous,
not clearly wrong.
