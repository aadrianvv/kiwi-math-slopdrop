> **ID:** `Wave 52.4` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2023
> **Target / Source:** [Alfarisi et al. Problem 3.1 & Farhan et al. Problem 17 (2026)](https://arxiv.org/abs/2607.10311)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/verify_bicyclic_theta.py`](checks/verify_bicyclic_theta.py), [`checks/verify_finite_clumsy_l.py`](checks/verify_finite_clumsy_l.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Alfarisi et al. Problem 3.1 / Farhan et al. Problem 17 (intersecting-cycle bicyclic graphs, attached trees allowed) is answered in He, Zenodo 10.5281/zenodo.24669976 (created 30 Nov 2026), Theorem 1: values 1 and 2 for bipartite graphs and figure eights, and an exact pair test on core distances and tree heights for theta cores. Retained scope: the closed-form classification of bare nonbipartite theta cores by their branch lengths. Rescoped on 12 Dec 2026.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** SCOPE-CHANGED (rescoped to the bare-theta classification: the answer to the source problem is in a preprint of 30 November 2026) — [report](../../../review/reports/wave-52-4.md)

---

# Closed-form local multiset dimension of bare theta graphs

> **Scope (12 December 2026).** The classification below of intersecting-cycle bicyclic graphs with attached trees (bipartite: 1; figure eight: 2; theta core: 2 or 3 according to a test on core distances and tree heights) answers the source problem and is Theorem 1 of Z. He, Zenodo [10.5281/zenodo.24669976](https://doi.org/10.5281/zenodo.24669976) (record created 30 November 2026), with the same core reduction, the same forbidden-shift set and an equivalent parity condition; that record also gives a three-landmark construction for every nonbipartite theta. Those parts are kept below for completeness. What this entry contributes is the closed form for **bare** theta cores (Section "Bare theta classification"): which branch lengths give dimension 3.

## Statement

A *theta* $`\Theta(a,b,c)`$, $`1\le a\le b\le c`$, $`b\ge2`$, is the union of three internally disjoint paths of lengths $`a,b,c`$ between two vertices $`u,v`$ (cycle rank two). For a connected graph $`G`$, a set $`S`$ of vertices is a *local multiset resolving set* if for every edge $`xy`$ the multisets $`\{\!\{d(s,x):s\in S\}\!\}`$ and $`\{\!\{d(s,y):s\in S\}\!\}`$ differ; the *local multiset dimension* is the least size of such a set.

**Theorem (retained scope).** Let $`\Theta(a,b,c)`$ be nonbipartite (equivalently, $`a,b,c`$ are not all of the same parity). Its local multiset dimension is 3 if ($`a=b`$ and $`c-a`$ is odd) or ($`b=c=a+1`$), and 2 otherwise. (A bipartite theta has dimension 1.)

The source problem (Alfarisi–Susilowati–Dafik–Fadekemi, WSEAS Trans. Math. 22 (2023) 64–69, Problem 3.1; repeated as Problem 17, §7.3, of Farhan–Klavžar–Kuziak–Yero, arXiv:2607.10311v1) asks for the local multiset dimension of bicyclic graphs whose two cycles share at least one vertex. The bare-theta case is a sub-case of it; the full answer is in the record cited above.

## Result and scope (original text)

This answers Alfarisi–Susilowati–Dafik–Fadekemi's [Problem 3.1 (2023)](https://www.wseas.com/journals/articles.php?id=7476), repeated in [Farhan–Klavžar–Kuziak–Yero (2026), Problem 17](https://arxiv.org/abs/2607.10311). The input is a connected simple bicyclic graph with intersecting cycles, allowing arbitrary trees attached to the cyclic core. The dimension is one of 1, 2, 3. The classification below allows shared edges (theta cores) as well as a shared vertex only (figure eights). Bicyclic here means cycle rank two, rather than exactly two simple cycles, so the treatment includes theta cores with three simple cycles.

- **Bipartite:** 1.
- **Figure eight with any odd cycle:** 2, with or without attached trees.
- **Nonbipartite theta, a≤b≤c the three branch lengths:** for the bare core, 3 precisely if
  - a=b and c−a is odd; or
  - b=c=a+1.
  Otherwise it is 2. Attaching arbitrary trees never increases the dimension. In either exceptional family its value with attachments is exactly given by the height criterion below; it can drop to 2.

As usual, a multiset of distances is only required to distinguish the two ends of each edge.

## Reduction to cores

Delete leaves repeatedly. The resulting connected core has minimum degree two and excess |E|−|V|=1, so the sum of degrees minus two is 2. With one vertex of degree four it is a figure eight. With two degree-three vertices, following the degree-two chains gives either a theta or disjoint cycles linked by a chain; the latter does not have intersecting cycles and is also already covered in the cited literature. All off-core components attach at a unique vertex, with no change in distances within the core.

A singleton distinguishes adjacent vertices exactly on bipartite graphs: along an edge, distances to the landmark differ by at most one, so being different at every edge is precisely a bipartition by parity. Every core-resolving set remains resolving when trees are added, since on an outward step in a tree all distances to core landmarks increase by one.

For a figure eight with common vertex w, take one neighbor of w on each of its two cycles, s on the first and t on the second. In the first cycle, d(x,s)≤1+d(x,w)=d(x,t), so the sorted profiles have the same ordering on that whole cycle. Each sensor distinguishes every edge of an even cycle. On an odd cycle, distances from a specified cycle vertex are equal only across its unique opposite edge, and the two roots w,s have distinct opposite edges. Thus every edge of the first cycle is distinguished. The symmetric argument works in the second, and tree attachments preserve the result. The bipartite/nonbipartite lower bound gives equality.

## Bare theta classification: exact unbounded arithmetic proof

Index branches by 0,1,2 with lengths a,b,c in nondecreasing order. Position 0 is the common terminal u, and position equal to a branch length is the other terminal v. The two terminal distances are interchangeable via reversing all branches. Simplicity requires b≥2. The distance between position x on branch i and position y on branch j is the minimum of the following walks:

```math
\begin{aligned} &x+y,\quad (L_i-x)+(L_j-y),\\ &x+a+(L_j-y),\quad (L_i-x)+a+y,\\ &\text{and } |x-y|\text{ if } i=j. \end{aligned}
```

The list accounts for both orders in which a walk visits the terminals; their mutual distance is a. Every listed number is the length of a walk, possibly with retracing, and some shortest path uses either the direct same-branch segment or the terminal routing. Therefore this is exactly the shortest-path distance.

For an odd cycle to exist, at least one of b,c has parity opposite to a. With exactly one such length, let M be the other length in {b,c} (the branch sharing a's parity). If M>a, take u and position 2(floor((M−a)/4)+1) on the M-branch. This position is positive and at most M, and the pair resolves. If M=a, use u,v and position 1 on branch 0 for a≥3; for a=2 and c≥5 use u,v and position 1 on branch 2; for (2,2,3) use u and the two middle vertices of the length-2 branches.

When both b,c have parity opposite to a and b,c are not both a+1, the position-1 vertices of the two longer branches resolve. When b=c=a+1 and a≥3, use u,v and position 1 on branch 0. For a=1,2 in this case, use u and position 1 on each longer branch. All listed landmarks are distinct.

The verifier substitutes the distances into the edge discrimination condition. For one of these witness sets and an unknown edge (z,z+1) of a fixed branch, an unresolved edge exists exactly if some permutation matches the multisets entrywise. With lengths and z all unbounded integers constrained by the case, the minimum, absolute value and floor-by-four formulas are Presburger expressions. The resulting 27 counterexample queries (nine witness rows times three branches) all return UNSAT.

For the lower bound on the two exceptional families, fix each of the six possible pairs of branches for two distinct landmarks, with unknown integer positions. Assert that there is no edge on any branch where the two potential profiles agree. This means the negation of the disjunction of three existential integer tests for a bad edge. The distance formula and the edge formula are exact, and branch endpoints used twice are excluded by requiring positive landmark distance. These twelve Presburger queries all return UNSAT; in particular this is a check over *all* lengths allowed by each exceptional family, not a sweep up to some order. A singleton is excluded by odd parity.

## Exact height criterion with attached trees

For each core vertex r, let H_r be the maximum depth of a vertex in the tree rooted at r, including r at depth zero. For any distinct core roots r,s, let D_r(x) and D_s(x) denote their distances to core vertices. Reject (r,s) if some core edge xy has both D_r(x)=D_r(y) and D_s(x)=D_s(y). Otherwise form the finite forbidden set

```math
F_{rs} = \bigl\{D_r(x)-D_s(y) : xy\text{ is a core edge and } D_r(x)-D_s(y) = D_r(y)-D_s(x)\bigr\}.
```

Then two landmarks exist if and only if at least one unrejected pair admits a number δ satisfying

```math
-H_r \le \delta \le H_s,\qquad \delta \equiv d(r,s) \pmod 2,\qquad \delta \notin F_{rs}.
```

This reduces the entire decoration to one height per core vertex. The criterion is directly computable from a core distance matrix and heights in O(n+|C|³) time, even if the heights are large: compare the number of admissible-parity integers in the interval with the count of distinct forbidden ones in the interval, without iterating across the depths.

Proof: let the landmarks project to r,s at depths α,β. Their profiles along core edges are obtained by adding α and β to the two distance coordinates, respectively. If the roots coincide, both coordinate functions have an equal-distance edge in a nonbipartite core, so no pair works. If distinct, equality can occur either coordinatewise or by swapping the two entries. The coordinatewise equality gives exactly the rejected-root condition. The swapping equality gives exactly the displayed forbidden values for δ=β−α. Any pair at odd mutual distance fails on the central edge of a shortest path between its two landmarks (the two distances swap along that edge), hence the parity condition. Conversely, on a tree edge with both landmarks on the same side, the two distance coordinates move together by one, so its profile changes. With the landmarks on opposite sides, it lies on a shortest path between them and the sole possible swap is at the central edge, excluded by even mutual distance. Distinct roots allow every depth difference in the interval: if δ≥0 take α=0,β=δ, and otherwise take β=0,α=−δ. Every depth up to each height exists. This proves both directions. If no pair works in the nonbipartite case, the core three-landmark bound yields 3.

## Replay and novelty

`checks/verify_bicyclic_theta.py` with modes `upper`, `I`, and `II` replays 27 quantifier-free and 12 quantified Presburger obligations using libz3; no solver result other than UNSAT is counted. Independent shortest-path BFS and landmark-set enumeration checks the core and decorated criteria on the cases recorded in `Checks/bicyclic-extensions.txt`. The unbounded arithmetic proof is computer-assisted, not mechanically formalized in a proof assistant.

> **Verification campaign note.** `Checks/bicyclic-extensions.txt` and the BFS enumeration described in the previous paragraph are not in the bundle. The campaign added `checks/brute_bare_theta.py` (BFS distances, exhaustive landmark sets) for the bare-theta classification.

Initial author/title/problem-number, exact-expression, public proof repository and prior-ledger searches found results on disjoint cycles and amalgamations, but did not locate the full theta classification or height criterion. The simple figure-eight argument is included for completeness and not counted as a separate novelty claim. We also exclude the distinct once-subdivided-complete-graph edge problem and the n−1 conjecture from the same survey, which have public solutions.

## Prior work and what is new

- **Z. He, "Unordered distance profiles across rooted graph attachments", Zenodo [10.5281/zenodo.24669976](https://doi.org/10.5281/zenodo.24669976), record created 30 November 2026 05:59 UTC.** Theorem 1 is the full answer to Problem 3.1 / Problem 17: local multiset dimension 1 for bipartite graphs, 2 for nonbipartite figure-eight cores, and for nonbipartite theta cores 2 iff some pair of distinct core roots passes a test on core distances, a forbidden-shift set $`F_{p,q}`$ (the same set as $`F_{rs}`$ above) and the tree heights, else 3; Appendix A gives three core landmarks for every nonbipartite theta. Its admissibility condition "$`|j|\le D`$ or $`j+D`$ even" is equivalent to the parity condition used above, because for $`|j|\le D`$ the odd-geodesic middle edge lies on the core and those shifts are already in $`F_{p,q}`$. The section "Exact height criterion with attached trees" and the figure-eight argument above are therefore the same theorem as in that record; "attaching trees never increases the dimension" is an immediate consequence of its test.
- **Simanjuntak–Hasan–Anggarawan, arXiv:2507.15071** (Theorems 5, 6, 8, 13): bipartite criterion for one landmark, the upper-bound transfer to attached trees, and the values for the two-triangle figure eight and the theta $`\Theta(1,2,2)`$ (as edge-amalgamations of triangles).
- **Farhan–Klavžar–Kuziak–Yero, arXiv:2607.10311v1**, Remark 5.20 (middle-edge collision for two landmarks at odd distance) and Theorem 5.21 (two-triangle figure eight with attached trees).
- **What this entry adds:** the closed-form classification of bare nonbipartite thetas, dimension 3 exactly for $`a=b`$, $`c-a`$ odd, or $`b=c=a+1`$, for all branch lengths. The record decides each bare theta by its pair test but does not state which $`(a,b,c)`$ give 3.

## Reproducibility (verification campaign)

- **Role.** `THEOREM-CRITICAL` for the retained theorem: the two-landmark upper bounds outside the exceptional families and the lower bound 3 on both families over all lengths are Presburger obligations discharged by Z3 (`checks/verify_bicyclic_theta.py`; the module `checks/verify_finite_clumsy_l.py` belongs to another problem and is used here only for its SMT-string helpers and the libz3 wrapper). `SANITY-ONLY`: `checks/brute_bare_theta.py`.
- **Commands** (from the repository root; Python 3.13, `z3-solver` 5.5 from `review/requirements.txt`):
  - `python3 results/graphs-and-algorithms/wave-52-4-bicyclic-local-multiset/checks/verify_bicyclic_theta.py upper` → 27 lines, each ending in solver code `-1` (UNSAT), about 1 s;
  - `… verify_bicyclic_theta.py I` and `… verify_bicyclic_theta.py II` → 6 lines each, all `-1`, about 8 s and 4 s;
  - `python3 results/graphs-and-algorithms/wave-52-4-bicyclic-local-multiset/checks/brute_bare_theta.py 18` → `max length 18 thetas 1122 values {3: 89, 2: 712, 1: 321} mismatches 0`, under 1 s.
- **Fix made by the campaign.** As shipped, the solver wrapper loaded `libz3.so.4`, which the pip `z3-solver` package does not provide (`OSError`); it now falls back to the `libz3.so` bundled in the `z3` module. The SMT encodings were not changed.
