---
id: Wave 11.C
rank: 113
path: bijections-and-methods/wave-11-c-pk-ordered-holes-tiling-bijection/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: KNOWN-RESULT — Gao–Kitaev, EJC 26(3) P3.26 (2019), Thm 2.5 gives the formula with the same free-suffix/Fibonacci-prefix proof; the P_3 tiling bijection is YWZ Thm 4.3
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The labeled-hole tiling bijection for P_k-avoiders is correct, but the enumeration n!/(n−k+3)!·F(n−k+4) and the decomposition it encodes are Gao–Kitaev 2019 Theorem 2.5 (which Yap–Wehlau–Zaguia cite); the entry is a bijective reading of that proof, now credited, and its claim to answer YWZ Q1 is presented as a matter of judgment.
---

## 1. Statement reviewed

$P_k$ ($k\ge3$): the POP on positions $1,\dots,k$ whose only relation is $1>3$. With
$r=\min(n,k-3)$, $m=n-r$: $\pi$ avoids $P_k$ iff its first $m$ entries contain no inversion
$\pi_i>\pi_j$ with $j-i\ge2$; the map (values of the last $r$ entries → holes labeled by
position, prefix → monomer–domino tiling of the remaining value strip) is a bijection onto
tilings of an $m$-strip with $r$ labeled holes, so $|\mathrm{Av}_n(P_k)|=(n)_rF_{m+1}$.

Source: Yap–Wehlau–Zaguia, EJC 28(3) P3.18 (2021), arXiv:2101.12061, §8 "Further work",
Question 1 (opened, quoted in the file): "Are there any combinatorial objects that have a
natural bijective relationship with the avoidance set of $P_k$ for any $k\ge5$?" Definition 4.1
($P_k$ = POP with $k$ elements where $1>3$) matches. The question asks for *natural objects*;
for $k=4$ YWZ use levels in compositions (A045925), a family studied independently. The entry
gives an encoding that transcribes the permutation (suffix values + Fibonacci prefix) — a valid
bijection, but a weak answer to the question; the file now says so.

## 2. Correctness

Read in full (short proof): the occurrence characterization (an occurrence is $a_1<a_2<a_3<
\dots<a_k$ with $\pi_{a_1}>\pi_{a_3}$, so a nonadjacent inversion ending at $j\le n-(k-3)$;
conversely choose the middle and $k-3$ following positions); disjointness of adjacent
inversions (touching ones give a nonadjacent inversion); block structure = direct sum of
$1$'s and $21$'s; inverse map. Small cases: $n\le k-3$ gives $n!$, $n=k-2,k-1$ give $n!$,
$n=k$ gives $k!/2$ — all consistent. Brute force (scratch, direct POP occurrence test over
all $k$-subsets of positions): formula holds for $3\le k\le6$, $0\le n\le8$.

## 3. Edge cases and hypotheses

$n<k$ (all permutations avoid; $m\le2$) handled in the text; $k=3$ gives YWZ's Fibonacci
case, $k=4$ gives $nF_n$ (YWZ Lemma 4.5). $F_0=0,F_1=1$ convention stated.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Yap–Wehlau–Zaguia arXiv:2101.12061 (EJC 28(3) P3.18) | question, $P_k$ definition, $P_3$ tiling (Thm 4.3), $k=4$ | opened (PDF), §4 and §8 read |
| Gao–Kitaev arXiv:1903.08946 (EJC 26(3) P3.26, 2019) (added) | formula and decomposition, Thm 2.5 (also Thm 2.4) | opened (PDF), theorems and proofs read |
| "Bean et al." (made precise) → Bean–Nadeau–Pantone–Ulfarsson arXiv:2312.07716 (EJC 31(3) P3.3, 2024) | rationality remark only | abstract/metadata |

## 5. Prior work

Queries: arXiv API `abs:"partially ordered patterns"` (15 hits, all read by title, newest
2608.18461), `abs:"partially ordered pattern" AND abs:bijection`, `au:Bean AND abs:"partially
ordered"`, `au:Kitaev AND ti:"partially ordered patterns"`, `all:"partially ordered patterns" AND
all:Fibonacci`; Zenodo `"partially ordered pattern(s)"`, `Yap Wehlau Zaguia` (nothing on $P_k$);
web search for the Gao–Kitaev journal reference. Found: Gao–Kitaev 2019 Theorem 2.5 states
$a(n)=\frac{n!}{(n-k+3)!}F(n-k+4)$ for exactly this POP and proves it by the same
decomposition (first $n-k+3$ entries avoid $\{231,312,321\}$, last $k-3$ free). YWZ cite
Gao–Kitaev throughout. No paper answering YWZ Q1 with a different object family was found.
Classification KNOWN-RESULT (enumeration and decomposition known; the tiling-with-labeled-holes
wording is the only addition). Original header credit, replaced: "Smaller cases are prior;
retained contribution is the higher-k labeled-hole tiling model."

## 6. Reproducibility

No bundled code and none needed; brute-force check above done in scratch, noted in the file
as not bundled.

## 7. Changes made

- 4641b58 [Wave 11.C] Credit Gao-Kitaev Thm 2.5 for the formula and decomposition; quote the source question

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Formula n!/(n−k+3)!·F(n−k+4) and its free-suffix/Fibonacci-prefix proof are Gao–Kitaev, EJC 26(3) P3.26 (2019), Thm 2.5; P_3 tiling bijection is Yap–Wehlau–Zaguia Thm 4.3. Retained: the labeled-hole tiling encoding for all k, a bijective reading of that proof."
- `catalog.tsv` scope / `RANKING.md` blurb: "Find natural combinatorial objects for the P_k-avoiders at all higher k. — Encodes the known Gao–Kitaev decomposition as monomer–domino tilings with k−3 labeled holes, for every k; no link to an independently studied family."
- Rank 113 looks too high: the content is a restatement of a 2019 theorem's proof; suggest moving it toward the bottom of the ranking.
