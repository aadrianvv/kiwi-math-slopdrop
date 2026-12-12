---
id: Wave 52.6
rank: 115
path: results/discrete-geometry-and-tilings/wave-52-6-centered-n-gon-regular-subpolygons/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — field restriction standard (Huck arXiv:0801.3218 Lemma 2.6); Mann 1965 used as black box; MSE question unanswered
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The classification (regular k-gon in the centered n-gon with L layers iff k | n, or n=3, k=6, L≥2) is correct; the pair-sum rigidity lemma was checked in full, small cases n≤12, L≤4 recomputed, and no earlier answer was found; the file now quotes the source and credits the standard ingredients.
---

## 1. Statement reviewed

For $n,k\ge3$, $L\ge1$, let $G_{n,L}=\{0\}\cup\{\alpha\zeta_n^j+\beta\zeta_n^{j+1}: 0\le j<n,\ 1\le\alpha\le L,\ 0\le\beta\le L-\alpha\}$.
Then $G_{n,L}$ contains the $k$ vertices of a regular $k$-gon (any center, any orientation) iff
$k\mid n$, or $(n,k)=(3,6)$ and $L\ge2$.

Source: Peter Kagey, MSE 4082065 (29 Mar 2021), opened via the Stack Exchange API: definition
identical to the above; question "what are the conditions on $n$ and $L$ … ? Besides the hexagon
in the centered 3-gon, are there any examples of $k$-gons in a centered $n$-gon where $k\nmid n$?"
No answers; two comments (Mike Earnest linking J. D. Hamkins' posts on $n=4$ and $n\in\{3,6\}$;
Kagey). The entry answers the whole question. The file now quotes the definition and question.

## 2. Correctness

Read in full (the proof is short):
- Field step: ratio of consecutive sides gives $\zeta_k\in\mathbb Q(\zeta_n)$; $\varphi(\mathrm{lcm})=\varphi(n)$ forces $\mathrm{lcm}(n,k)\in\{n,2n\ (n\text{ odd})\}$ — matches Huck Lemma 2.6. Remaining case: $n$ odd, $k=2d$, $d\mid n$, $d\ge3$.
- Rigidity lemma (odd $n\ge5$): checked each step. Short-relation consequence of Mann (≤4 terms, odd order ⇒ ratios are cube roots ⇒ minimal relations are scaled $1+\omega+\omega^2$, all one sign); decomposition of a vanishing sum into minimal vanishing subsums; the three-term corollary ($ax+by=cz$ ⇒ $a=b=-c$). Non-squarefree case: degree-$p$ relative basis $\zeta_n^r$, $0\le r<p$, groups vanish separately, each group has ≤2 terms of each sign (edge ends differ mod $p$). Squarefree composite: a prime $p\ge5$ exists; $\Phi_p$ stays irreducible over $\mathbb Q(\zeta_m)$, so all groups equal $C$; $C=0$ as before; $C\ne0$: ≥$2p-8$ singletons, all equal (same sign, same residue mod $m$), at most two per sign side (one per edge since $m\ge3$) ⇒ $p\ne7$; $p=5$ ⇒ exactly two singletons and three doubletons, each doubleton has both coefficients negative ⇒ 6 negative terms > 4. Correct.
- Case analysis on $\mathrm{supp}\,C$ (≤4 rays): one ray (collinear); two non-adjacent (≤2 points); two adjacent ($\varphi(k)\le2$ ⇒ $k=6$ ⇒ $V=\mathbb Q(\zeta_6)$ ⇒ $\cos(2\pi/n)\in\mathbb Q$, impossible for odd $n\ge5$); three rays (≤2 points, or two parallel lines ⇒ ≤4 concyclic points < 6); four rays (unique perfect matching of an induced subgraph of $C_n$, $n\ge5$ ⇒ ≤2 points). Exhaustive.
- Constructions: $k\mid n$ in layer 1; $\pm\zeta_3^j$ with $-1=\zeta_3+\zeta_3^2$ (layer 2); $|G_{3,1}|=4$.

Recomputed (reviewer scratch, floating point, not bundled): brute force over all ordered vertex pairs for $3\le n\le12$, $L\le4$, $3\le k\le2n$ — the sets of attained $k$ are exactly the divisors $\ge3$ of $n$, plus 6 for $n=3$, $L\ge2$.

## 3. Edge cases and hypotheses

$n=3$ is excluded from the lemma and treated directly; $n=4,6$ and even $n$ are settled by the field step. The origin is a grid point (allowed as a vertex; the argument covers it as the empty coefficient vector). $L$ enters only in $(3,6)$.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Kagey, MSE 4082065 | the question | opened (API, body + comments) |
| Mann, Mathematika 12 (1965) 107–117, doi 10.1112/S0025579300005210 | Thm 1 for ≤4 terms | DOI resolved, metadata via Crossref; statement is the standard one (not re-read from the PDF, paywalled) |
| Huck, arXiv:0801.3218 (added) | field inclusion $K_m\subset K_n$ criterion, Lemma 2.6 | opened PDF, lemma read |
| Hamkins blog posts (via MSE comment) | $n=3,4,6$ context | link text only |

## 5. Prior work

Queries. Zenodo API (newest, size 25): `"centered n-gon"` (0), `"regular k-gon" AND centered` (0), `"centered polygonal" AND regular` (1, unrelated Ukrainian geometry-of-numbers note), `Kagey AND "regular polygon"` (0), `"regular polygons" AND "roots of unity" AND grid` (0), `"centred n-gon"` (0), `centred AND "regular polygons"` (2: He, "Centered polygons in Priluck's two constructions"; Shmalo, powered-distance sums — both unrelated), `"centred polygonal"` (0), `centered AND "regular polygon"` (2, Cynamon containment — unrelated), `"regular polygons" AND "cyclotomic"` (5, unrelated), `"regular hexagon" "centered triangular"` (76; closest: He, "Equilateral triangles on centred triangular grids: exact counts and a hexagon bijection", 10.5281/zenodo.25034357, 10 Dec 2026 — a counting problem, not this classification), `Kagey` (He notes on other Kagey problems; none on this one). arXiv API (date-sorted): `abs:"regular polygons" AND abs:"roots of unity"`, `abs:"regular polygon" AND abs:cyclotomic`, `abs:"centered polygonal"`, `abs:"regular polygons" AND abs:lattice AND abs:vertices`, `abs:"regular polygons" AND abs:"triangular lattice"` — nothing relevant. Web: "regular k-gon in centered n-gon lattice points roots of unity classification", "regular polygons vertices in Z[ζ_n] cyclotomic integers" — crystallographic restriction, Chrestenson, Huck (affinely regular polygons in cyclotomic model sets: a different, weaker notion, and the whole ring $\mathbb Z[\zeta_n]$ where odd $n$ does admit regular $2n$-gons). SE search API (MSE, MO) `centered n-gon`, `regular polygon cyclotomic integers vertices`: closest MO 511853 (off-center regular $n$-gons from diagonal intersections), different. OEIS: `"centered" "regular polygons" grid` → A339483 (count on centered hexagonal grid), not this. Kagey's blog post (2021-04-05) and problem page 116 opened: question still listed as open.

Classification NO-EARLIER-MATCH. The field restriction and Mann's theorem are known ingredients and now credited; the rigidity lemma and the exclusion of off-center even polygons in the positive grid are what the entry adds.

## 6. Reproducibility

No computation in the proof and none bundled; `NONE-NEEDED`. The small-case brute force above was run by the reviewer only (< 30 s).

## 7. Changes made

- a43d26a [Wave 52.6] Quote the source definition and question; add prior-work section

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` credit column (optional refinement): "Answers Kagey's 2021 MSE question 4082065 (unanswered). Field restriction standard (cf. Huck arXiv:0801.3218 Lemma 2.6); uses Mann (1965). New: pair-sum rigidity excluding off-center 2d-gons for odd n." Rank looks reasonable.
