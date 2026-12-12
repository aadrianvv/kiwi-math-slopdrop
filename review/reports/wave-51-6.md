---
id: Wave 51.6
rank: 40
path: results/graphs-and-algorithms/wave-51-6-dudek-grytczuk-przybylo-rucinski-nonharmonious-triples/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — conjecture of Dudek–Grytczuk–Przybyło–Ruciński (arXiv:2507.20374 §8.2, 2601.13906 §2.1) still open in v2 (Feb 2026); several ingredients and the noncollectable case are theirs
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The Ramsey/Klazar–Marcus proof of the non-harmonious triplet conjecture (any set size, all r) and the harmonious-triple band/Katthän bounds read correctly; edits add definitions, a numbering map between the HTML, PDF and full-version theorem numbers, exact credit (the noncollectable case is the source's), and flag an r=3 computation that is mentioned but not bundled.
---

## 1. Statement reviewed

For fixed $r\ge2$ and a fixed set $\mathcal P$ of $r$-patterns in which no two collectable
patterns share a composition, and containing a collectable pattern, a.a.s.
$z_{\mathcal P}(\mathbb{RM}^{(r)}_n)=\Theta(n^{1/r})$. If $\mathcal P$ has exactly one
harmonious pair: $\Theta(n^{1/(r-1)})$. Mutually harmonious triples: $\Theta(n^{1/(r-3/2)})$
with three block labels, $\Theta(n^{1/(r-1)})$ with four. Triples of noncollectable patterns:
a.a.s. equal to a fixed constant. Since "harmonious" is an equivalence relation, a triple
has 0, 1 or 3 harmonious pairs, so this is an order-of-magnitude classification of all
triplets. Extra (not in the ranked blurb): lower bounds matching the authors' Prop. 2.5 for
all parameters.

Source check: arXiv:2601.13906 (LATIN 2026) §2.1 item 3, read in the PDF: "extend it [the pair
theorem] to all triplets of $r$-patterns … we conjecture that for every $r\ge3$, if
$\mathcal P$ consists of three pairwise non-harmonious $r$-patterns (at least one
collectable), then a.a.s. $z=\Theta(n^{1/r})$". Same conjecture in the full version
2507.20374 v1 (July 2025) and v2 (Feb 2026) §8.2. Definitions of collectable/composition/
harmonious match the source (LATIN p. 4–5). The entry answers the conjecture (and more) and
the "all triplets" request at order-of-magnitude level, as its scope line says.

## 2. Correctness

Read in full: the main theorem (grid two-order Ramsey observation, blocked rank projections,
Klazar–Marcus counting, gluing by $(m!)^{b-1}$, first moment), the one-harmonious-pair
blocked-graph argument ($b=2$), the three-label band lower bound, the four-label counting.
Read for coherence only: the "general band consequence" (checked the exponent arithmetic
$n k^{u+t-r}w=k$ with $w=k^{1-1/u}$ and the $(w/k)^u=1/k$ comparability estimate) and the
$r=4$ example (labels 00,10,01,00 recomputed; exponent $2/5$).

Points checked: grid observation (pairs in a common row/column are ascending in the two lex
orders; Ramsey on columns per row pair then on rows) OK. Blocked projections: a harmonious
pair in the blocked case cannot produce both crossing and nesting, so cannot realise a
permutation with both an ascent and a descent; non-harmonious ≤2-sets give $\le C^m$
permutations by the source's trace bound $r^{rk}$ (verified in full version Obs. 5.5/§5.3);
noncollectable sets have bounded cliques. OK. Klazar–Marcus Cor. 2.2 (simple hypergraphs on
$[n]$ avoiding $P(\pi)$ number $<c^n$) applies to perfect matchings on $[2m]$. OK. First
moment $\binom{rn}{rm}A^m(m!)^{b-1}(D_r/n^{r-1})^m\le(A'n/m^{r-b+1})^m$ OK. Two bit classes
nonempty and blocked graph = two cliques OK. Three-label triple = 2-cube minus a vertex
(checked for every possible label set), so Prop. 2.5 with $t=0,u=2$ gives the upper bound;
band: cell probability $\frac{r!}{\prod\lambda_j!}(sk)^{-r}$, $\Theta(k^2w)$ cells, collision
and comparability probabilities $O(1/k)$, Caro–Wei + Jensen + bounded differences. OK.
Four-label: allowed sign vectors $\{000,011,101\}$ recomputed; reduction to ordered
inversion-set bipartitions OK. No issue found.

## 3. Edge cases and hypotheses

$r=2$: all 2-patterns collectable; statement reduces to the source's pair theorem. $r=3$: the
three-label exponent $1/(r-3/2)=2/3$ agrees with the source's tripartite result; no
four-label triple exists at $r=3$ (only (1,1,1) has ≥3 blocks). The authors note their
reconstruction method fails for $r\le4$ (full version §8.2); the entry's proof does not use
it. Constants are non-effective (Ramsey host), which is harmless for $\Theta(\cdot)$.

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| DGPR arXiv:2601.13906 (LATIN 2026) | conjecture §2.1 item 3; Thm 1.2/2.2/Prop 1 (HTML numbering) | opened PDF and HTML; numbering differs between them (fixed in file) |
| DGPR arXiv:2507.20374 v1, v2 | §8.1, §8.2, Prop 2.5, 2.6, 2.8, Obs 5.5, §6, Prop 6.1 | opened and read relevant sections |
| Klazar–Marcus math/0507164 | Cor. 2.2 exponential count | opened and read |
| Gunby–Pálvölgyi 1707.07809 | Thm 3.4, $k^{(d-1/d)k}$ bound | opened, statement read |
| Katthän 1111.3419 (EJC 2013) | Thm 3.3, Cor 3.4, §3.4 | opened and read Thm 3.3, 3.13 |

## 5. Prior work

Queries: arXiv API `all:"random ordered matching"`, `all:"ordered hypermatchings"`,
`all:"ordered matchings" AND all:harmonious`, `abs:"collectable"`, `au:Sulej` (Ruciński–Sulej
"in preparation" not found on arXiv), Ruciński author search; Semantic Scholar citations of
2507.20374 and 2601.13906 (none beyond each other); web search on the triplet conjecture.
Also checked Anastos–Jin–Kwan–Sudakov arXiv:2308.12268 (Forum Math. Sigma 2025): enumerative
results for single patterns, not this statement. GitHub not reachable from this environment.
Nothing earlier proves the conjecture; v2 (Feb 2026) still lists it open. Classification
`NO-EARLIER-MATCH` for the main claim; the noncollectable clause and the three-label upper
bound are the authors' (now credited explicitly).

## 6. Reproducibility

No bundled code. The text mentions an "attached uniformity-three computation" that is not in
the folder; flagged in the file. Not needed by the proof. Reviewer sanity check (not
bundled, standard library, 25 s): number of pairs of permutations of $[m]$ with disjoint
inversion sets whose union is an inversion set, $m=1..7$: 1, 3, 15, 99, 771, 6693, 62841;
ratio to $m!$ grows like $\approx1.45^m$, consistent with the $C^m m!$ bound in the four-label
step. No OEIS match.

## 7. Changes made

- 935f962 [Wave 51.6] Add setup, source numbering map and exact prior-work credit

## 8. Open gaps and coordinator requests

None mathematical. `ARCHIVE-REQUESTS.md`: the "attached uniformity-three computation" cited in
the Prior and scope section is not bundled; ask for it or for the sentence to be removed.
Optional `catalog.tsv` credit addition: "Noncollectable-triplet clause and the three-label
upper bound are the source's (full version §6, Prop. 2.5)." Rank 40 seems fair.
