---
id: Wave 32.3
rank: 1555
path: results/graphs-and-algorithms/wave-32-3-drera-spiga-johnson-triples/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — Drera–Spiga arXiv:2604.13887 (Mediterr. J. Math. 2026): Thm 1.3 bounds 36/59 and 8/13, conjecture 8/13
replay: formalization/replays/check-wave32-3-cold.sh — strict 20-module cold replay, 24 allowed-axiom reports
computation_role: THEOREM-CRITICAL
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (all ranked proof obligations and finite certificates are local Lean theorems)
summary: The weighted double count gives dim J(n,3) ≥ ⌈8(n−1)/13⌉, proving the Drera–Spiga 8/13 conjecture and dim J(13q,3)=8q; the k=4 companion (58/117) also checks out; edits are notation, credit and a sanity check.
---

## 1. Statement reviewed

$`J(n,3)`$: 3-subsets of an $`n`$-set, $`d(T,L)=3-|T\cap L|`$. Claim: for $`n\ge6`$,
$`\lceil8(n-1)/13\rceil\le\dim J(n,3)\le8\lfloor n/13\rfloor+2(n\bmod13)`$, the
right side being Drera–Spiga Theorem 1.3. Consequences: $`\lim\dim J(n,3)/n=8/13`$
(the conjecture stated right after their Theorem 1.3, in their notation
$`\lim_{m\to\infty}\sigma(m,3)/m=8/13`$) and $`\dim J(13q,3)=8q`$ for $`q\ge1`$ (the
catalog's "exact multiples of 13"). Companion claim in the same file: for
$`n\ge8`$, $`\lceil(58n-59)/117\rceil\le\dim J(n,4)=(58/117)n+O(1)`$.

## 2. Proof read

**Triples.** Resolving ⇔ all 3-column sums of the landmark-incidence columns
$`c_x\in\{0,1\}^m`$ distinct; padding argument for $`j`$-sets needs
$`n\ge j'+3\le6`$: OK. Obstructions (no $`C_4`$ in $`H`$; $`t=e_H(A)\le1`$ by the two
displayed identities; $`t=1\Rightarrow z=0`$; unique $`A`$-neighbour; at most one
$`U`$-neighbour per $`B`$-vertex via the identity $`e_1+e_3+\ell'=e_2+e_4+\ell`$):
each identity recomputed vertex by vertex: OK. (1) $`2(n-z)=3m+a-E`$ recomputed
from $`3m=\sum|c_x|`$: OK. (2) $`|U|=2a-h(A)-2t`$, $`m\ge3a-h(A)-2t`$: OK. (3)
$`\sum_{u\in U}\deg_{H[B]}u=2|U|-h(U)\le m-a`$: OK. (4) $`\tfrac13(2)+\tfrac23(3)`$
recomputed: $`13a/3-(5h(A)+2h(U))/3-10t/3`$: OK. Column charges: weight-3 column
not inside $`A`$ $`\le 2\cdot5/3+2/3=4`$; weight $`j\ge4`$: $`5j/3\le4(j-2)\iff j\ge24/7`$;
weight-3 inside $`A`$: 5; two such overlapping give equal sums of $`\le3`$ columns
(checked), so they are disjoint and $`P\le a/3`$: OK. Conclusion $`m\ge4(a-E)-10t/3`$,
then $`n\le13m/8+1`$ ($`t=0`$) or $`\le13m/8+3/8`$ ($`t=1`$, integrality): OK.
$`n=13q`$: $`\lceil8q-8/13\rceil=8q`$: OK.

**Four-subsets, lower bound.** Forbidden equal sums of $`\le4`$ columns
($`n\ge8`$). Even cycles $`\le8`$, even $`A`$–$`A`$ paths of length 2, 4, 6. $`H[U]`$ is
a matching. Projected-edge matching: the two signed identities (two triangles;
triangle plus 3-path with $`\mp\ell`$ terms) recomputed vertex by vertex: OK, so
$`f\le2a`$. $`v=3u-h(U)-f`$, $`v_F=2f-h(F)`$; at most one $`V`$-neighbour per
$`B\setminus U`$ vertex; no $`V_F`$–$`V`$ edge (four-cycle / six-path / signed
triangle identity, recomputed): OK. $`|W|\ge e(V,W)\ge2v+v_F-h(V)`$; algebra to
$`m\ge29a-10h(A)-4h(U)-h(V)-20t`$ recomputed (uses $`h(F)\le h(U)`$). Charges
$`10j\le29(j-2)`$ for $`j\ge4`$, 24 for weight 3 not inside $`A`$, 30 for at most
one weight-3 column inside $`A`$ (overlap ⇒ $`\le3`$-sums; disjoint ⇒ 4-sums): OK.
$`2(n-z)=4m+a-E`$ ⇒ $`n\le117m/58+59/58`$: OK.

**Four-subsets, upper bound.** Per $`A`$-vertex counts $`1+2+1+4+3+18=29`$, degrees
(3 at $`A`$ plus the private column, 4 elsewhere) and $`117s/2`$ columns
recomputed. Girth-9 abelian cover: a cyclically non-backtracking closed walk of
length $`\le8`$ with zero net traversal on every edge uses $`\le4`$ edges, whose
connected support has $`\le1`$ cycle, impossible: OK; re-expansion argument: OK.
Features 1–2 (no $`A`$–$`A`$ path of length $`\le3`$; no even $`A`$–$`A`$ path of
length 4 or 6) re-derived by the type case analysis: OK. Alternating-trail
decomposition (no closed alternating trail, at most one open trail, even
ordinary length, simple path): OK. Disjoint blocks plus an all-4-subsets
remainder block (columns linearly independent for remainder size $`\ge5`$): the
vanishing signed combination splits by blocks; global sign balance still forces
the single open trail to have even length: OK.

No mathematical repair needed.

## 3. Edge cases and hypotheses

$`n<6`$ excluded (padding fails); $`z\le1`$ used; equality case $`n=13`$
attained by the bundled witness ($`z=1`$). Small $`n`$: the bound is consistent
with Drera–Spiga Table 1 for all $`n\le13`$ (e.g. $`n=7`$: bound 4, true 5). The
$`O(1)`$ in the $`k=4`$ companion is astronomically large (block of $`58\cdot17^{115}`$
landmarks) — stated in the file now.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| Drera–Spiga, arXiv:2604.13887 v1: Thm 1.2, Thm 1.3, conjecture after Thm 1.3, Table 1, §§3.2–3.4 incl. (3), (6), (7), (14) | upper bound; context; obstructions | opened and read (PDF). The journal version (DOI 10.1007/s00009-026-03200-5) was not opened; theorem numbers match the catalog's citation |

## 5. Prior work

Queries: arXiv API `all:"metric dimension" AND all:Johnson`,
`abs:"Johnson graph" AND abs:"metric dimension"`, `all:"orbit dimension"`,
`au:Spiga AND ti:Johnson` (sorted by date, through 2026-12). Hits: the source,
a 2026-05 paper on strong/doubly metric dimension of Johnson and Kneser graphs
(different parameter), older upper-bound papers. No proof of the 8/13 conjecture
and no 58/117 result found. NO-EARLIER-MATCH. Credit: the support graph, the
sets $`A,B_1`$ and the local obstructions are Drera–Spiga's; new is the weighted
combination and column charge (and the whole $`k=4`$ companion).

## 6. Reproducibility

Pure proofs. The bundled-sounding "independent replay" in the file (exhaustive
small families, heavy-column profiles 3–50, swap search) was never bundled and
is flagged as unverified. Added `checks/sanity_johnson_metric_dimension.py`
(SANITY-ONLY, z3) and `checks/REPLAY.md`: verifies the 13-element witness
(8 triples separating all 286 triples), exact $`\dim J(n,3)`$ for $`n=6,7,8`$
(4, 5, 5 — equal to Drera–Spiga Table 1, between the bounds) and
$`\dim J(8,4)`$ against the companion bound. $`n=9`$ (k=3) had not finished when
interrupted after roughly a quarter of an hour and was dropped. Command:
`python3 results/graphs-and-algorithms/wave-32-3-drera-spiga-johnson-triples/checks/sanity_johnson_metric_dimension.py`
— PASS, about 2 min CPU (6 min wall on the shared machine); $`\dim J(8,4)=5\ge4`$.

## 7. Changes made

- `1e23baf` [Wave 32.3] Add SANITY-ONLY replay for the witness and small exact values
- `99954dd` [Wave 32.3] Add notation, source mapping and prior-work section
- (this report) [Wave 32.3] Add first-read review report

## 8. Open gaps and coordinator requests

No gaps. Status ⬜→⚙️. Requested shared-file updates:
- `catalog.tsv` row Wave 32.3: `status` `⚙️`, `has_checks` `⚙️`; append to
  `credit_and_scope_notes`: " The file also proves a companion k=4 theorem, dim J(n,4) = (58/117)n + O(1) (new lower and upper bounds; Drera–Spiga Thm 1.2 gives 6/13 and 1/2)."
- README / RANKING rows showing the status icon for Wave 32.3: ⬜ → ⚙️.

## Ranked-closure campaign audit (2026-12-25)

Replaced the OOM-prone monolithic block computation with a shared exposed module and four independent certificate trees. The trees cover 2,600 + 352 + 9,139 + 781 = 12,872 codes; every leaf sort, merge, strict-order check, and reverse-lexicographic word-enumeration equality is kernel-checked. Separate Lean processes eliminated the memory accumulation without dropping any case.

Added `wave32_3_ranked_closure`, packaging the actual graph metric-dimension bounds for every `n≥6`, exact value `8q` at every positive `13q`, and the `8/13` ratio limit. The strict 20-module cold replay exited zero with 24 reports using only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE32-3-SCOPE.md`.
