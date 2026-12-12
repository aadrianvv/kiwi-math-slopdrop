---
id: Wave 36.8
rank: 106
path: results/number-theory-and-additive/wave-36-8-disjoint-positional-additive-factors/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 346172 thread (Meyerowitz answer: non-positional examples only); de Bruijn 1964 digit decompositions, Newman 1977 periodicity are ingredients
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Fujinomiya's MO 346172 Conjecture 1 (with the exact set of valid translations), the classification of all positional pairs, and the infinitude/zero-Banach-density result giving Conjecture 2(2) were all checked in full and are correct; the proof file gained a precise statement, a prior-work section and a corrected credit line.
---

## 1. Statement reviewed

Source: MathOverflow 346172 (C. Fujinomiya, 2019), question body fetched via the StackExchange API
and read in full. Problem: $A,B\subset\mathbb Z$, $A\cap B=\emptyset$, $(a,b)\mapsto a+b$ bijective
$A\times B\to\mathbb Z$. Definition (positional): $A=u_1+\epsilon_1\sum_{\Lambda_1}a_iq^i$,
$B=u_2+\epsilon_2\sum_{\Lambda_2}b_iq^i$, $u_1+u_2=0$, $\Lambda_1\sqcup\Lambda_2=\mathbb Z_{\ge0}$.
Conjecture 1 ($q<-1$, $\epsilon_1=\epsilon_2=1$): some $u_1$ gives $A\cap B=\emptyset$ iff
$\Lambda_1,\Lambda_2$ are eventually the evens/odds. Before Conjecture 2 the asker says he wants to
show both $A,B$ infinite. Conjecture 2: (1) $A<B$ or $A>B$; (2) $A\cup B\ne\mathbb Z$.

The proof file claims Conjecture 1 with the valid-translation set, the analogous classification for
all $\epsilon$ and sign of $q$, infinitude of both factors for every disjoint factorization, and
Conjecture 2(2) via upper Banach density zero; it explicitly does not claim Conjecture 2(1) in
general. This matches the catalog blurb. The file had only a prose statement; I added Theorems 1–3.

## 2. Correctness

All of it read (the file is ~130 lines).
- **Signed-digit lemma.** Induction with $N_k+P_k=b^k-1$; nesting gives $[-N_\infty,P_\infty]$.
  Correct; also the variable-radix remark.
- **Criterion.** $A\cap B\ne\emptyset$ iff $2u\in B_0-A_0$, and $B_0-A_0$ is the signed-digit set with
  signs $-\varepsilon_At^i$ on $\Lambda_1$, $\varepsilon_Bt^i$ on $\Lambda_2$; so disjoint iff $2u$ lies
  outside an interval, possible iff that interval is a half-line iff the signs are eventually constant.
  Correct. For $q<0$, $\varepsilon=+1$: eventually $+1$ iff $\Lambda_1$ eventually odd and $\Lambda_2$
  eventually even, eventually $-1$ in the swapped case: exactly Conjecture 1.
- **Translation formula against the source's data.** Recomputed by hand: (i) $q=-2$:
  $N_\infty=2+4+8+16=30$, $u\le-16$; (ii) $q=-3$: $N_\infty=2(3+9+27+81)=240$, $u\le-121$;
  (iii) $P_\infty=2+4+8=14$, $u\ge8$; (iv) $P_\infty=2(3+9+27)=78$, $u\ge40$. All four agree with the
  $u_1$ the asker found by computer (and are the least $|u|$, consistent with his "searching in
  ascending order").
- **Order separation.** $\max A=u+P(A_0)$, $\min B=-u-N(B_0)$ and $P(A_0)+N(B_0)=N_\infty$, so the valid
  $u$ give $A<B$ (resp. $A>B$). Correct.
- **Other signs.** $q<0$, $\varepsilon_A\ne\varepsilon_B$: difference signs alternate, never disjoint;
  $\varepsilon=-1,-1$: negate. $q>0$: sum covers $\mathbb Z$ iff opposite signs and both index sets
  infinite; difference signs are then constant, valid $u$ = nonzero $u$ of sign $\varepsilon_A$
  (checked directly: $A\subset[u,\infty)$, $B\subset(-\infty,-u]$ when $\varepsilon_A=1$). Correct.
- **Finite factor impossible.** Singleton case; otherwise the tiling equation is a two-sided
  deterministic recurrence on $L$-bit states, so $B$ is periodic (Newman's argument); $A\times R\to
  \mathbb Z/m$ is a bijection; injectivity of $(a,r)\mapsto a+r$ forces injectivity of
  $(a,r)\mapsto a-r$ (swap $r,r'$); surjectivity gives $a\equiv r$, i.e. $a\in B$. Correct and neat.
- **Density.** $k$ disjoint translates of $B\cap I$ inside an interval of length $n+O_k(1)$ give
  $d^*(B)\le1/k$ for every $k$. Correct; union of two density-zero sets is not $\mathbb Z$.

No errors found. The only defect was a literal `\r` in the text (removed).

## 3. Edge cases and hypotheses

$\Lambda_i$ empty or finite is covered (signs then alternate on the other set: no valid $u$, as in the
source's examples (v)–(vi)); $u=0$ is never valid ($0\in A_0\cap B_0$); the source's Definition
allows $\epsilon$ and $q>0$, both handled.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 346172 question and answer 346222 (+ 2 comments) | statement, scope | fetched via StackExchange API, read |
| Math.SE 3403704 | earlier post | fetched via API: 0 answers |
| Łaba–Zakharov, *On the minimal period of integer tilings*, Bull. LMS 2025, doi 10.1112/blms.70023 | periodicity is known | Crossref metadata (title, authors) match |
| Newman, *Tesselation of integers*, J. Number Theory 9 (1977) 107–111 | finite-tile periodicity | added; Crossref doi 10.1016/0022-314x(77)90054-3 |
| de Bruijn, *Some direct decompositions of the set of integers*, Math. Comp. 18 (1964) 537–546 | digit decompositions of $\mathbb Z$ are classical | added; bibliographic data from the AMS page; full text not accessible here (PDF request returned HTML) |

## 5. Prior work

Queries: StackExchange API on MO 346172 (question, answers, answer comments, linked questions — none)
and Math.SE 3403704 (question, answers); web search "direct sum decomposition of the integers A ⊕ B
= Z disjoint summands A ∩ B empty negative base" (hits: Ito, Tokyo J. Math. 18 (1995) on $\mathbb Z=A\oplus
B$ with infinite summands — full text did not load; Zabolotskii arXiv:2508.17285 on additive systems
for $\mathbb Z$ — abstract read, no disjointness condition; $(-\beta)$-integer papers, unrelated);
web search for de Bruijn 1964; arXiv API `abs:"direct sum" AND abs:integers AND abs:disjoint AND
abs:tiling` (no results). GitHub not reachable from this environment.

Findings: Meyerowitz's answer gives a greedy non-positional construction (with $A\ni1,-5$,
$B\ni-1,6$, so not order-separated); the asker's comment "I got it before proving Conjecture 1"
confirms Conjecture 1 was open. Nothing located proves Conjecture 1, the translation set, the
no-finite-factor statement or Conjecture 2(2). Ingredients (signed-digit intervals, Newman
periodicity) are classical and now credited. NO-EARLIER-MATCH. I did not re-verify Meyerowitz's
construction; the proof file says so.

## 6. Reproducibility

`python3 results/number-theory-and-additive/wave-36-8-disjoint-positional-additive-factors/checks/disjoint_positional_factors.py`
from a clean worktree: exit 0, 0.6 s, output `630 exact signed finite-prefix interval tests`
(baseline: exit 0, 3.5 s, same line). Code read: enumerates all digit vectors for $b\le6$, $k\le6$,
all sign patterns, compares the sorted value list to the predicted interval exactly. It tests only
the lemma, which is proved by induction: SANITY-ONLY. Documented in the proof file.

## 7. Changes made

- 68568f5 [Wave 36.8] Add statement, prior-work and reproducibility sections (Theorems 1–3 stated;
  credit line corrected; Meyerowitz, Newman, de Bruijn credited; literal `\r` removed; old
  "Prior and scope audit" kept as "Search notes (original)").

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` credit column (row Wave 36.8) is vague ("Companion sparse-density
method overlaps classical tiling periodicity/disjoint translates…"); please replace with the new
header credit line: "Signed and negative-radix digit decompositions of Z and periodicity of tilings
by a finite tile (Newman 1977) are classical; non-positional examples and non-separated pairs are in
Meyerowitz's MO answer. Retained scope: exact Conj. 1 classification with the set of valid
translations, infinitude of both factors, and Conj. 2(2) (upper Banach density zero)." Rank 106
is reasonable for a short, complete answer to a 2019 MO conjecture; no change requested.
