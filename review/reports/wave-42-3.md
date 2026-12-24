---
id: Wave 42.3
rank: 173
path: results/posets-and-topology/wave-42-3-balanced-poset-memoization/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — best-split clause settled by Left to Solve PR 42549 (28 Nov 2026, different rule); no prior treatment of the fixed balanced scheme
replay: NOT-RUN (described replay not bundled; reviewer's scratch replay k=1..5 agrees)
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The construction showing that Renders' fixed balanced upper-set recursion (MO 326141) visits at least 2^k distinct inputs on 2(k+1)(k+2) elements is correct (checked by hand and by an independent scratch replay for k ≤ 5); the replay the text describes is not bundled; prior-work section added.
---

## 1. Statement reviewed

For each $k\ge1$ there is a poset on $n=2(k+1)(k+2)$ elements with a linear extension such that the recursion "list the minimal elements in that order, split the list into equal halves $I,J$, recurse on $\uparrow I$, $\uparrow J$, $\uparrow I\cap\uparrow J$, stop at $\le1$ minimum" receives at least $2^k$ distinct sets, so even with memoization the number of states is $2^{\Omega(\sqrt n)}$. Source: J. Renders, MO 326141 (13 Mar 2019; opened via the StackExchange API: no answers; comments by Grinberg, Taylor, Stanley, Renders). The question asks (main) for the best choice of subdivisions and (fallback, "also very helpful") for the posted scheme; the entry answers the fallback ("is it polynomial?" — no) and says so. The source's pseudocode leaves the order of `X_min` unspecified; the entry fixes it by a linear extension. I added a sentence saying this. Catalog scope line is accurate.

## 2. Correctness

Read in full. Checked: element count $4\sum_{t=1}^{k+1}t$; lexicographic order on $(t,s,i)$ is a linear extension since every generating relation raises $t$; at the stage-$t$ state the minima are the stage-$t$ quartets of components $\{0\}\cup S$ (bit components $i>t$ lie above $Q_{0,i}$, still present), sorted into four equal slot blocks, so the halves are slots $\{0,1\}$ and $\{2,3\}$; in $\uparrow\{0,1\}$ the recursion halves again into slot 0 and slot 1, and the intersection child is the stage-$(t+1)$ state with $S\cup\{t\}$ (component $t$ is above slots 0 and 1 of $Q_{0,t}$); for slots $\{2,3\}$ component $t$ is unreachable, since the only relations into it come from $Q_{0,t}$ slots 0, 1 and earlier main quartets, which are gone; this yields $S$. The $2^k$ final states $Q_{0,k+1}\cup\bigcup_{i\in S}Q_{i,k+1}$ are distinct.

Independent scratch replay (Python, outside the repository): built the poset, took the transitive closure, ran the full memoized recursion with minima sorted in lex order. $k=1..5$ ($n=12,24,40,60,84$): distinct inputs 26, 66, 146, 302, 602, and all $2^k$ final states occur. Runtime < 5 s.

## 3. Edge cases and hypotheses

$k=1$ ($n=12$) works. "Strict upper sets" in the source: $\uparrow I,\uparrow J$ are proper since $|I|,|J|\ge1$ and minima are incomparable. Tie order is the only convention-dependent point; it is now stated.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 326141 | question | opened (API; body, comments, answers: none) |
| Left to Solve mo-326141 / PR 42549 | best-split $(n+1)^2$ bound (context) | problem page opened: Lean statement `F.card ≤ (card α + 1)^2`, credited 2026-11-28 |

## 5. Prior work

Queries: arXiv `au:Renders`; `abs:"finite topological spaces" AND abs:"Mayer-Vietoris" AND abs:algorithm`; `abs:"upper sets" AND abs:"Euler characteristic" AND abs:poset` (nothing relevant). Zenodo: `326141` (2 unrelated), `"How many upper sets"`, `"upper sets" AND "Euler characteristic" AND poset`, `"upper sets" AND memoization`, `"minimal elements" AND "upper sets" AND recursion` (0 each). Left to Solve page for the problem (only the best-split result). No work on the fixed balanced scheme found. Classification NO-EARLIER-MATCH. The best-split clause (the main question) is settled elsewhere, so this entry answers only the secondary clause; the catalog already says so.

## 6. Reproducibility

The proof is self-contained (computation role NONE). The text says "the short replay independently computes the full recursion … on small instances", but no script is bundled (`⬜ Pure proof`). Flagged in place. My scratch replay is described in §2 and was not added.

## 7. Changes made

- f4dc3ef [Wave 42.3] Note the unbundled replay, add prior-work section

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `ARCHIVE-REQUESTS.md`: the replay described in the "Checks and prior art" paragraph is not bundled; ask for it (or accept the reviewer's description).
- `catalog.tsv` credit column (currently empty): "Best-split clause settled by Left to Solve PR 42549 (Nov 2026, (n+1)^2 sets); this entry answers only the fixed balanced-scheme clause (lower bound 2^k on 2(k+1)(k+2) elements)."
- Rank 173 is fine.
