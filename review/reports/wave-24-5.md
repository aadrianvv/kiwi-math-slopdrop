---
id: Wave 24.5
rank: 182
path: results/graphs-and-algorithms/wave-24-5-identifying-codes-bipartite-domination/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends Chakraborty–Foucaud–Henning–Lehtilä (DM 2026, arXiv 2403.13172) Thm 8 from trees to Foucaud–Lehtilä's 2022 bipartite class; leafless subclass already immediate
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The bound γ_ID(G)+γ(G) ≤ n for connected bipartite graphs without open twins of degree at least two (except P4) is correct and answers CFHL Problem 3 as posed; the hypothesis class and the leafless case come from Foucaud–Lehtilä 2022, now credited.
---

## 1. Statement reviewed

For every finite connected bipartite graph $`G`$ of order $`n\ge3`$, $`G\ne P_4`$, in which no two
vertices of degree at least 2 have the same open neighbourhood: $`\gamma_{\mathrm{ID}}(G)+\gamma(G)\le n`$.
Remarks in the file: the hypothesis is used only on the set $`Z`$; $`C_4`$ shows it cannot be dropped.

Source: Chakraborty–Foucaud–Henning–Lehtilä, Discrete Math. 349(2) (2026) 114826 (journal PDF
from the author's page opened; Problem 3 is on p. 19 as linked; arXiv 2403.13172v3 also read).
Problem 3 verbatim: "Determine classes of graphs G of order n ≥ 3 satisfying γ^ID(T) ≤ n − γ(T),
that is, does Theorem 8 hold for a larger class of graphs (for example some subclass of bipartite
graphs containing all trees)?" The entry gives such a class (contains all trees, and non-trees
such as $`C_6`$). Problem 3 is open-ended ("determine classes"); the file says correctly that it
gives one larger class and no characterization. No Lean badge.

## 2. Correctness

Read in full: the whole proof (it is one page). Checked:
- $`H=G-L`$ connected, $`L\cap S=\varnothing`$ for $`n\ge3`$; star case.
- $`Z`$ independent, $`W\setminus Z`$ independent, $`Z`$ dominates $`W`$; hence $`S\cup Z`$ dominates $`G`$.
- Every $`z\in Z`$ has all its $`\ge2`$ neighbours in $`C_0`$ (they are non-leaves, not in $`S`$ by
  definition of $`W`$, not in $`Z`$ by independence). Every support has a core neighbour in $`C_0`$.
- Isolated edges of $`G[C_0]`$: the three cases (code leaf; two supports ⇒ $`P_4`$; two
  non-supports ⇒ both in $`W\setminus Z`$, contradiction) are exhaustive; the remaining type is
  support $`u`$ with exactly one (omitted) leaf $`l`$ and a single core neighbour $`v`$.
  The exchange $`u\to l`$ leaves $`l`$ and $`v`$ isolated in $`G[C]`$ and creates no new isolated
  edge (removing $`u`$ affects only $`v`$).
- Separation: same side — a code vertex is the only vertex of its side in its signature;
  non-code signatures are $`\{{\rm support}\}`$ (omitted leaves, distinct supports),
  $`N(z)`$ with $`\ge2`$ non-leaf elements (distinct by the hypothesis), $`\{l,v\}`$ with a leaf
  (exchanged supports, distinct leaves) — pairwise distinct by size/leaf content. Opposite sides:
  non-code vs non-code disjoint nonempty; non-code vs code needs a singleton $`\{y\}`$ with $`y`$
  having no code neighbour, excluded because a support kept in $`C`$ keeps a core code neighbour
  (an exchanged support's only core neighbour is a non-support); code vs code needs an
  isolated edge of $`G[C]`$, removed. ✓
- Counting: $`|C|=|C_0|=n-|S|-|Z|\le n-\gamma`$. ✓
- Side claims: $`\gamma_{\mathrm{ID}}(C_4)=3`$, $`\gamma(C_4)=2`$ (fails); $`C_6`$ in the class. ✓

No issue found.

## 3. Edge cases and hypotheses

$`n=3`$ ($`P_3`$, star case) fine; $`P_4`$ is exactly the two-support isolated-edge case.
Bipartite graphs have closed twins only in $`K_2`$, so identifiability is automatic for $`n\ge3`$.
The hypothesis is needed only for $`Z`$ (the file says so).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| CFHL, Discrete Math. 349(2) 114826 (2026), arXiv 2403.13172 | Problem 3, Thm 8, Lemmas 6–7 (quoted bounds) | journal PDF (author page) and arXiv v3 opened and read |
| Foucaud–Lehtilä, SIAM J. DM 36(4) (2022), arXiv 2204.05250 | not used by the proof; added to credit (Thm 6, Lemma 4) | arXiv PDF opened, statements read |
| Chakraborty–Foucaud–Henning–Laihonen, EJC 2026 (doi 10.37236/14049), arXiv 2610.03131 | added as the LD analogue | arXiv PDF opened, introduction read |

## 5. Prior work

Queries: arXiv API `abs:"identifying code" AND abs:"domination number"` (5 hits, none relevant),
`abs:"identifying codes" AND abs:bipartite`, `ti:identifying AND ti:codes` (138, all 2024–2026
math.CO ones screened by title/abstract: 2609.09851, 2612.06483, 2608.26593 etc., none on
$`n-\gamma`$), `au:Foucaud AND abs:identifying`. OpenAlex: works citing the DM paper (5:
triangle-free sequel JGT 2026, open-codes DAM 2026, EJC 2026 LD-partition note, Chakraborty
thesis 2024, 2609.09851) and citing Foucaud–Lehtilä (8) — none states the bipartite bound; the EJC
note (§1) mentions the ID inequality only for trees. Zenodo: `"identifying code" AND "domination
number"` (0), `"identifying codes" AND bipartite` (0), `"identifying code" AND tree` (2, software
artifacts), `"identifying codes"` (15, grids/hypercubes only), `"identifying code"` (27, none),
`"2403.13172"` (0), `"j.disc.2025.114826"` (0), `Chakraborty AND Foucaud AND Henning AND
Lehtila` (0). Web: two searches on identifying codes and $`n-\gamma`$ beyond trees (nothing).

Findings: (i) the hypothesis class is Foucaud–Lehtilä's (2022) Theorem 6 class, uncredited in the
file; (ii) for leafless members (the minimum-degree-two examples the Target paragraph
emphasises, e.g. $`C_6`$) the bound is immediate from their $`(n+\ell)/2`$ bound and Ore's
$`\gamma\le n/2`$; (iii) in general it does not follow from $`\min\{n-s,\lfloor(n+\ell)/2\rfloor\}`$:
I enumerated trees with $`n\le13`$ (networkx, scratch script) and found 240 where that minimum
exceeds $`n-\gamma`$ (e.g. spider with legs 1, 2, 5). Classification NEW-EXTENSION: new is the
extension of CFHL Thm 8 from trees to the whole FL class, with a direct non-inductive proof.

## 6. Reproducibility

`python3 results/graphs-and-algorithms/wave-24-5-identifying-codes-bipartite-domination/checks/check_05_bipartite_identifying_codes.py`
→ exit 0, 0.47 s, `24324 constructed identifying codes and matching-size dominating sets; 4 labeled
P4 exceptions; 14081 nonleaf-twin cases excluded` (matches the baseline). Code read: it replays the
proof's construction on labelled connected bipartite graphs with parts ≤ 4 and asserts the
identifying, dominating and size properties. SANITY-ONLY. The "exhaustive small screen" for
exceptions without the twin hypothesis is not bundled; noted in the file. Added a
Reproducibility section.

## 7. Changes made

- 4993bd5 [Wave 24.5] Add prior-work credit and replay section

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column: "Chakraborty–Foucaud–Henning–Lehtilä Problem 3: their Theorem 8 (trees) extended to connected bipartite graphs without open twins of degree at least two, except P4 (the class of Foucaud–Lehtilä 2022, Theorem 6; for leafless members the bound already follows from that theorem and Ore's bound). Answers the stated larger-class request; no characterization claimed. 2026 issue and dated problem source; DOI registered with a 2025 imprint."
- `RANKING.md` blurb: "Chakraborty–Foucaud–Henning–Lehtilä Problem 3: γ_ID + γ ≤ n extended from trees to connected bipartite graphs without nonleaf open twins (Foucaud–Lehtilä's class), except P4; direct construction; unrestricted bipartite classification open."
- Rank 182 looks about right.
