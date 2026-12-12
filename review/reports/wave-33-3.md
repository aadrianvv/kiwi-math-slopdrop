---
id: Wave 33.3
rank: 120
path: results/graphs-and-algorithms/wave-33-3-tree-broadcast-domination-profiles/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — r=1 is Slater's R-domination of trees (1976); fixed t,r follows from Courcelle; Cordasco–Gargano–Rescigno (ICTCS 2024) treat general graphs and cographs, not trees
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The capped-profile tree DP for (t,r) broadcast domination (time e^{O(√r)} poly(n) for all t ≥ r) and the star example showing the path-decomposition bound of Crepeau et al. Cor. 6.2 off by an unbounded factor are correct; a statement and missing credits (Slater for r=1, Courcelle, Cordasco et al.) were added.
---

## 1. Statement reviewed

For $t\ge r\ge1$ and a tree $T$ on $n$ vertices: (1) $\gamma_{t,r}(T)$ (least number of towers so that every vertex, towers included, receives $\sum\max(t-d,0)\ge r$) is computed exactly by a dynamic program over capped boundary profiles, in time $O(t^2M+ntM^3)$ with $M\le(t+1)\sum_{j<r}p(j)$; this is linear for fixed $t,r$ and $e^{O(\sqrt r)}\mathrm{poly}(n)$ for all $t\ge r$ (as $\gamma=1$ once $t-r\ge n-1$). (2) For every fixed $t>r$, $\min_\Psi\sum\gamma_{t,r}(H_i)/\gamma_{t,r}(T)$ is unbounded (star $K_{1,L}$: ratio $\ge\lceil L/2\rceil$).

Source: Crepeau, Harris, Hays, Loving, Rennie, Rojas Kirby, Vasquez, arXiv:1908.06189v2 (opened), published in *Involve* 16 (2023) 883–903 (Crossref). Definition (§1, after Blessing et al.) matches the entry, towers included. §6: Corollary 6.2 ($\gamma_{t,r}(T)\le\sum\gamma_{t,r}(H_i)$ for a path decomposition into edge-disjoint paths) and Question 6.2 "Given a tree T. Can the upper bound … given by Corollary 6.2 be improved?" quoted correctly. The question is vague; the entry answers it by an exact algorithm plus an unbounded-gap example and says it gives no closed-form bound. The scope line is accurate. The file had no self-contained Statement; one was added. Noted: for $n=1$ Corollary 6.2 is literally false ($1\le0$), which the entry's editorial note handles.

## 2. Correctness

Read in full: the profile representation (uncapped signal $f(d)=\sum c_a\max(t-d-a,0)$ is nonincreasing with nonincreasing downward differences, the last one $f(t-1)-f(t)=c_0$; after the capped prefix the nonzero differences form a partition of the first uncapped value $j<r$, so prefix length and partition determine the profile; bound $M\le(t+1)\sum_{j<r}p(j)$); closure of capped addition ($\min(r,\min(r,f)+\min(r,g))=\min(r,f+g)$) and shift; DP semantics (capping the exterior input is harmless because demand is $r$); singleton table; lift ($\sigma I$ as input at the child, $\sigma B$ as output at the parent — both correct because every path leaving the child subtree passes through the parent edge); merge (distances between different branches factor through $v$; the singleton root is in exactly one side; both directions of the min-formula); root value; the $t-r\ge n-1$ shortcut and the resulting FPT-in-$r$ claim; the star example (each path in a star has at most two edges; each part needs a tower; centre alone gives $t-1\ge r$ at every leaf).

Recomputed: profile counts $M$ by closure for $(t,r)\in\{(3,3),(5,3),(8,4),(10,6),(12,8),(15,10),(20,5)\}$: 12, 20, 53, 167, 454, 1207, 230, each below the stated bound (16, 24, 63, 209, 585, 1552, 252). No error found.

## 3. Edge cases and hypotheses

$n=1$ handled directly. $t=r$: the strict-improvement claim is correctly not made (the path $P_n$ with its one-part decomposition is tight). $t\ge r$ is used for the singleton tower covering itself. Disconnected inputs do not arise (trees).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Crepeau et al., arXiv:1908.06189v2, Cor. 6.2, Q. 6.2 | the question and the bound | opened and read (§1, §6) |
| Involve 16 (2023) 883–903 | publication data (added) | Crossref record |
| Blessing–Insko–Johnson–Mauretour, DAM 187 (2015) | definition | as quoted in the source; arXiv listing seen |
| Cordasco–Gargano–Rescigno, ICTCS 2024, CEUR Vol. 3811 pp. 186–199 | prior work (not used in proof) | opened and read (abstract, §§1–2, theorem list, §6) |
| Cordasco–Gargano–Rescigno, DAM 382 (2026) 355–367 | prior work, cited by the entry | could not access (ScienceDirect 403; no abstract on Crossref/OpenAlex); existence, volume and pages confirmed via Crossref/Semantic Scholar |
| Slater, R-domination in graphs, J. ACM 23 (1976) 446–450 | r=1 case (added credit) | Crossref record; content is standard knowledge, not re-opened |

## 5. Prior work

arXiv API (newest first): `abs:"broadcast domination" AND abs:tree` (6 hits; none on $(t,r)$ trees), `abs:"(t,r) broadcast"` (10 hits: grids, infinite grid, directed graphs, truncated square tiling — none on trees), `abs:"broadcast domination" AND abs:algorithm` (9 hits: classical broadcast domination / multipacking only), `abs:"broadcast domination" AND abs:"path decomposition"` (0), `abs:"distance domination" AND abs:trees AND abs:multiple` (0). Semantic Scholar citations of 1908.06189: 7 papers (Cordasco et al. ×2, Buathong–Krityakierne 2021 optimization models, directed graphs 2105.11317, infinite grid 1912.11560, join/corona 2022, Herrman–van Hintum) — none addresses Q6.2 or trees. Also checked Cordasco et al., "Distance Vector Domination", arXiv:2412.15663: a different (threshold, not additive-decay) model, treewidth FPT results; not this problem. Zenodo API: `"broadcast domination" tree`, `"(t,r) broadcast"` (0), `1908.06189` (0), `"broadcast domination" "path decomposition"`, `"broadcast domination"` (only He 25066676, a packing-domatic path note, unrelated), `+broadcast +domination +tree`, `Crepeau broadcast` — nothing relevant. Local He corpus (7,297 records): 6 records mention "broadcast"; none concerns $(t,r)$ broadcast domination or the source.

Classification NO-EARLIER-MATCH, with the caveats now credited in the file: for $r=1$ the problem is distance-$(t-1)$ domination, solved on trees by Slater (1976); for fixed $(t,r)$ linear time is a Courcelle-type consequence; the star separation is elementary. What is specific: the explicit profile count $(t+1)\sum_{j<r}p(j)$ and the resulting $e^{O(\sqrt r)}\mathrm{poly}(n)$ algorithm for unbounded $t$. The DAM 2026 journal version of Cordasco et al. could not be opened, so it is not excluded that it adds a tree or treewidth algorithm; the ICTCS version does not.

## 6. Reproducibility

`python3 checks/check_tree_broadcast_profiles.py` → exit 0, 2.8 s, `1980 exact independent subset-enumeration comparisons passed` (baseline 6.4 s, same line). Code read: it implements exactly the lift and merge formulas of the text and compares with subset brute force on 180 trees ($n\le10$) × 11 $(t,r)$ pairs with $t\ge r$, $t\le6$ (including the degenerate $t=r=1$, where every vertex must be a tower). SANITY-ONLY. Reproducibility section added to the file.

## 7. Changes made

- 1d73d26 [Wave 33.3] State the theorem and credit the r=1 case, Courcelle and Cordasco et al.
- eaf8f6c [Wave 33.3] Document the sanity-check replay

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Answers Crepeau et al. (Involve 2023) Q6.2 with an exact capped-profile tree DP, e^{O(√r)}·poly(n) for all t ≥ r, and a star showing the path-decomposition bound is off by an unbounded factor for t > r. Credits: r=1 is Slater's R-domination of trees (1976); fixed t,r is a Courcelle-type consequence; general-graph algorithms by Cordasco–Gargano–Rescigno (ICTCS 2024, DAM 2026) do not treat trees."
- Rank 120 looks about right to slightly high: the question is informal and the separation example is elementary; the algorithmic content is a standard boundary-state DP with a good state count.
