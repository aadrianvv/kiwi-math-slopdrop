---
id: Wave 24.6
rank: 188
path: results/graphs-and-algorithms/wave-24-6-packing-total-cones/PROOF.md
date: 2026-12-12
verdict: REFUTED
correctness_basis: targeted read
scope_change: the cone/wheel/fan exact values are false (only an upper bound survives); what stands is the complete multipartite value and criticality classification
prior_work: NEW-EXTENSION — complete bipartite case is Ferme–Hedžet–Melicharova–Mesarič Štesl, arXiv 2609.10107 (9 Sep 2026) Thm 7; reduction is the source's §5 remark
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 1
confidence: high
depends_on: none
summary: The cone formula (and with it the wheel value 2n+3 and fan values) is false — a colour-2 class can contain a rim vertex together with rim edges, e.g. F4 needs 9 colours not 10 and W5 needs 12 not 13 — while the complete multipartite formula and its criticality classification check out.
---

## 1. Statement reviewed

Claims: (A) for a cone $`G=K_1\vee H`$ over a disjoint union of paths and cycles,
$`\chi''_\rho(G)=2n+e+3-\sum(A+B)-I`$; consequences $`\chi''_\rho(W_n)=2n+3`$, $`\chi''_\rho(F_n)=2n+2`$
($`n\equiv1`$) or $`2n+1`$, and criticality of wheels and fans; (B) for complete multipartite graphs,
$`\chi''_\rho=n+e+1-\min(\lfloor(n+a_1)/2\rfloor,n-a_2)`$, critical except $`K_{a,1,1}`$, $`a\ge2`$.

Source: Ferme–Mesarič Štesl, arXiv 2508.08691 v2 (PDF read), §5: exact values for other classical
families open; complete bipartite graphs singled out with the diameter-two reduction; critical
graphs "not yet studied". Definitions (distance in the total graph) match the entry. No Lean badge.

## 2. Correctness

**(A) is false.** In the cone, a rim vertex $`u`$ and a rim edge $`cd`$ with $`c,d\notin N_H[u]`$ are at
total distance $`d_G(u,c)+1=2+1=3`$, so colour 2 may hold one rim vertex plus a rim-edge packing.
The proof's sentence "color 2 either is a singleton … or can use at most $`\sum B`$ base edges"
misses this. Counterexamples, verified by an explicit colouring (every same-coloured pair checked
for total distance ≥ colour + 1):
- $`F_4`$: colour 1 $`\{01, z3, 2\}`$, colour 2 $`\{23, 0\}`$, 7 singletons: 9 colours (formula 10);
- $`W_5`$: colour 1 $`\{01, z3, 2, 4\}`$, colour 2 $`\{23, 0\}`$: 12 colours (formula 13);
- $`K_1\vee(K_1\cup C_3)`$: 9 colours (formula 10).
A fully generic backtracking packing-colouring search on $`T(F_4)`$ (no diameter reduction) also
returned 9. Exact optimum (two repeatable colours, valid since diam $`T(G)\le3`$, checked): fans
$`2n+1`$ for $`2\le n\le11`$; wheels $`2n+3`$ except $`2n+2`$ at $`n=5,8,11`$. Over all cones with
$`|V(H)|\le7`$ and ≤ 3 components (55 cases), 13 disagree with the formula, always by one.
What survives: the formula is an upper bound (constructions), and $`\ge`$ formula − (2 − I) since
colour 1 has ≤ ΣA + 1 and colour 2 ≤ ΣB + 1 elements. The wheel/fan criticality claims rest on the
false values and are not established. I did not attempt a corrected general formula (it needs a
joint optimisation of the hub element in colour 1 and the rim vertex in colour 2 across
components); marked as an open gap in place.

**(B) is correct.** Read in full: diameter ≤ 2 of the total graph (two disjoint edges always
have a cross edge), so only colour 1 repeats; some optimum fills one part; matching number
min(⌊N/2⌋, N − M) of a complete multipartite graph (construction checked); both terms maximal at
$`j=1`$. Criticality: removing a singleton-coloured edge saves a colour; an edge forced into every
maximum matching of the residual only when the residual is $`K_2`$; $`K_{a,1,1}`$ vs $`K_{a,2}`$ both
$`2a+3`$ (recomputed). Exact computation (scratch) confirmed value and edge-criticality for all
complete multipartite graphs with 3 ≤ n ≤ 6 (18 graphs), including the $`K_{a,1,1}`$ exceptions.

## 3. Edge cases and hypotheses

$`K_3`$ ($`a=1`$) critical, correct. Stars ($`e=0`$ cones) $`n+2`$: correct. The cone failures occur
already for the smallest non-trivial cases ($`F_4`$, $`W_5`$).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Ferme–Mesarič Štesl, arXiv 2508.08691 v2 | definitions, §5 questions, path/cycle independence | PDF opened and read (§§1, 5) |
| Ferme–Hedžet–Melicharova–Mesarič Štesl, arXiv 2609.10107 | complete bipartite values (credited) | PDF opened; Thm 7 read, matches the $`r=2`$ case of (B) |
| Stanton, arXiv 2206.04395 | added: total independence = n − edge domination | PDF opened, §2 read |

## 5. Prior work

Queries: arXiv `abs:"packing total"` (2: source, 2609.10107), `ti:packing AND ti:total` (no other);
OpenAlex searches for packing chromatic numbers of total/middle graphs of wheels, fans and
complete bipartite graphs: found Rajalakshmi–Venkatachalam 2019 (total graph of helm and closed
helm — different graphs), Srinivasan–Vivekanandan IJST 2021 (opened: only the transformation
$`G^{---}`$ of paths, cycles, wheels), Durgun–Ozen-Dortok 2019 ($`G^{--\,-},G^{+--},G^{-+-},G^{++-}`$,
not the total graph), Roy 2017 (fan/wheel split graphs), Raventino et al. 30 Nov 2026 (subdivided
fans etc., not total graphs); none gives $`\chi_\rho(T(W_n))`$ or $`T(F_n)`$. Edge domination of
complete multipartite graphs: Chen–Fu 1994 treats the edge domatic number only. Zenodo:
`"packing total"` (2, unrelated), `"2508.08691"`, `packing AND "total graph"`, `"packing total
chromatic"` (0), `Ferme AND packing` (4, unrelated). Web: four searches.
Finding: the $`r=2`$ case of (B) is FHMM Theorem 7 (9 Sep 2026, before 2 Dec: known; the entry
already said so); the reduction is the source's own §5 remark. Classification NEW-EXTENSION for the
surviving part (all complete multipartite graphs plus criticality).

## 6. Reproducibility

`python3 checks/check_06_packing_total_cones.py` → exit 0, ~1 s, `42 cone packing optimizations and
85 complete multipartite independence checks` (matches baseline). Code read: the cone part
restricts colour 2 to rim edges (`rim_edge_ids`), a weaker proxy that cannot see the
counterexamples; the multipartite part is a direct enumeration. Added
`checks/counterexamples_cone.py` (pure Python, < 1 s): validates the three explicit colourings and
prints exact $`F_n`$, $`W_n`$ values for $`n\le8`$. SANITY-ONLY for (B).

## 7. Changes made

- ecb2e70 [Wave 24.6] Mark cone formula refuted; add counterexample check and credits

## 8. Open gaps and coordinator requests

Open gap (marked in §1 of the proof): exact packing total chromatic number of cones over
max-degree-2 graphs, including wheels and fans, and their criticality. Data: fans 2n+1 (n ≤ 11),
wheels 2n+3 except 2n+2 for n ∈ {5, 8, 11}.
Requests:
- `catalog.tsv` scope/credit column: "Ferme–Mesarič Štesl §5: exact packing total chromatic number and criticality classification of complete multipartite graphs (complete bipartite case also in Ferme–Hedžet–Melicharova–Mesarič Štesl, arXiv 2609.10107). The claimed exact values for cones over paths and cycles, wheels and fans are false (verification campaign: F4 needs 9 colours, W5 12); only an upper bound for cones remains."
- `RANKING.md` blurb: "Complete multipartite graphs: exact packing total chromatic number and criticality (bipartite case known); the cone, wheel and fan formulas were refuted in review."
- Title would now be inaccurate; suggest "Packing total coloring of complete multipartite graphs".
- Rank 188: should drop substantially (headline refuted; surviving part is a short consequence of the source's remark).
- `review/computation-roles.tsv`: Wave 24.6 check is SANITY-ONLY (and its cone part tests a weaker statement).
