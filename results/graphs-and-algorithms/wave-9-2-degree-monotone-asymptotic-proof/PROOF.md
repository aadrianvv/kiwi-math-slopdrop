> **ID:** `Wave 9.2` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2014
> **Target / Source:** [Caro–Lauri–Zarb, arXiv:1409.5213, Problem 7](https://arxiv.org/abs/1409.5213)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Answers the asymptotic clause of Caro–Lauri–Zarb Problem 7 (arXiv:1409.5213; Discuss. Math. Graph Theory 35 (2015); restated as Problem 14 in the 2021 dynamic survey of minimum saturated graphs): h(n,5) = 7n/6 + O(1). The upper bound (Prop. 2.8), the leaf lemma (Lemma 2.2), the star characterization of saturated trees (Cor. 2.3) and the small-component argument (Thm 2.4) are the authors'; new is the lower bound h(n,5) ≥ (7n−15)/6. The exact value of h(n,5) stays open. *(Added by the verification campaign, 2026-12.)*
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-9-2.md)

---

# The asymptotic clause of Caro–Lauri–Zarb Problem 7

**Wave 9 #2: complete proof draft for the explicitly posed asymptotic question,
not for the exact value at each n.** Let h(n,5) be the least edge count among
graphs that have no five-vertex degree-monotone path, but acquire one after
the addition of any missing edge. Degrees are recalculated after the edit.
We prove, for n≥8, that h(n,5)≥(7n−15)/6. Combined with the authors'
[Proposition 2.8](https://arxiv.org/html/1409.5213) giving h(n,5)≤7n/6+O(1)
for every n≥8, this answers their Problem 7's asymptotic clause affirmatively.

**Statement and conventions** *(added by the verification campaign)*. A path is
degree monotone if the degrees (in the current graph) of its vertices, in path
order, form a monotone sequence; $`mp(G)`$ is the largest **number of vertices**
of such a path (so $`mp(K_{1,t})=2`$). Caro–Lauri–Zarb call $`G`$
$`k`$-saturated if $`mp(G)<k`$ and $`mp(G+e)\ge k`$ for every nonedge $`e`$, and
set $`h(n,k)=\min\{|E(G)|: |V(G)|=n,\ G \text{ is } k\text{-saturated}\}`$.
Their Problem 7 (§4 of arXiv:1409.5213) reads: *"Determine $`h(n,5)`$ exactly. In
particular, is it true that $`h(n,5)=7n(1+o(1))/6`$?"* **Theorem.** Every
5-saturated graph on $`n\ge3`$ vertices has at least $`(7n-15)/6`$ edges; with
Proposition 2.8, $`(7n-15)/6\le h(n,5)\le (7n+35)/6`$ for all $`n\ge8`$, so the
answer to the "in particular" clause is yes.

Write n_j for the number of degree-j vertices. It suffices to show
n_0=0, n_1≤1, and n_2≤Σ_(j≥3)(3j−7)n_j+11.

## 1. Small components and leaves

Orient any monotone path in its nondecreasing direction. No tree component
of order at least 3 is possible: it would itself have to be 5-saturated
under internal edits, whereas [the authors' Corollary 2.3](https://arxiv.org/html/1409.5213)
says only stars can be saturated trees, and a star with an added edge
has no five-vertex path at all. The case K2 and singleton components is
excluded by the short argument in the proof of their Theorem 2.4:
if there are two such components, joining them cannot make a path of
order five. If there is exactly one, join its vertex to a maximum-degree
vertex w of a different largest-maximum-degree component. A new
increasing path crossing the added edge ends at w and has at most
three vertices; if it avoids the new edge and ends at the raised w it
was already monotone before. The changed endpoint in the small component
cannot produce a longer path there. Unchanged paths cannot help either.
Here w initially has degree at least 2, since there is another
component on at least 3 vertices.

If a remaining component contains a leaf, its maximum degree is at
least 3 (it is not a tree). By the authors' Lemma 2.2 applied **inside
this component**, its leaf must be adjacent to every maximum-degree
vertex of that component, so the maximum-degree vertex is unique.
Suppose there were two leaves anywhere. They are nonadjacent. Add an
edge joining them. Both rise to degree 2, and their only other neighbors
are the original unique maximum-degree vertices in their respective
components, all of degree at least 3. A monotone path using the new edge
can only use the two changed leaves followed by a maximum-degree
neighbor and cannot extend past that unique maximum. A path using a
changed leaf but not the new edge can only start there, and also cannot
extend past its maximum-degree neighbor. No other path is affected.
This violates saturation, proving n₁≤1. Every leaf therefore attaches
directly to a vertex of degree at least 3.

## 2. Degree-two runs

The degree-two vertices induce paths and cycles. A cycle is an entire
component, cannot have at least five vertices, and cannot be a 4-cycle
since it has an internal nonedge but fewer than five vertices. At most
one triangle component is possible: joining vertices in two triangles
makes both degree 3; any path using the new edge can prepend at most two
degree-2 vertices and must end at the second degree-3 vertex, and any
path in an individual triangle still has at most three vertices.

A path component of degree-two vertices, called a run, attaches at
both ends to vertices of degree at least 3 (possibly the same vertex).
It has at most three vertices: four successive degree-2 vertices
followed by such a neighbor is already forbidden. If two three-vertex
runs exist, join their middle vertices. Both rise to degree 3. Each
only has two old neighbors of degree 2, and the next neighbor past
either of those has degree at least 3. Thus an increasing path reaching
either center via old edges can have at most two vertices, since it
cannot arrive at the degree-2 neighbor from its high-degree neighbor.
A path crossing the new edge must end at the second changed center,
with at most three vertices; one using a center but avoiding the new
edge ends there with at most two. This is impossible by saturation.
There is at most one three-vertex run.

## 3. Charge to degrees at least three

Call a cubic vertex exceptional if it has no neighbor of degree ≥3.
At most two such vertices can attach to the unique three-vertex run.
At most one can be adjacent to the leaf. Of those not in either of
these groups, at most one exceptional cubic exists: two such vertices
u,v could be joined, rising to degree 4. Each other neighbor of u,v
has degree 2 and is on a run of at most two vertices. A nondecreasing
path reaching either changed vertex via old edges uses at most two
degree-2 predecessors (going farther would require a degree decrease).
Nor can a nondecreasing path leave a changed vertex via an old edge.
A path using the new edge thus has at most four vertices, and a path
using either changed vertex but not the edge has at most three.
This contradicts saturation.

In fact the leaf-neighbor exception is **not needed**: a degree-1
neighbor has no vertex before it other than the changed endpoint
itself, so it only shortens the preceding path. The same argument
applies to any two exceptional cubic vertices not adjacent to the
three-vertex run. Thus there are at most three exceptional cubics.

Charge each run's length to each of its two endpoints and divide the
total by two. A nonexceptional cubic has at most two run incidences.
No incident run has length three: that run followed by the cubic and
its neighbor of degree at least 3 would be a five-vertex monotone path.
So its total charge is at most four. Each exceptional cubic has charge
at most nine. A vertex of degree d≥4 normally has charge at most 2d;
the unique length-three run contributes at most two excess incidences
summed over all vertices of degree ≥4. Since d≤3d−7 for d≥4, adding the
possible triangle gives

```math
n_2 \le 2 n_3 + \sum_{d \ge 4} (3d-7)n_d + (3 \cdot 5+2)/2 + 3 \\
= \sum_{d \ge 3} (3d-7)n_d + 11.5.
```

As the counts without the constant are integers, the 11.5 may be
rounded down to 11. Finally

```math
6m-7n = \sum_{d \ge 0} (3d-7)n_d \\
\ge -4n_1 -11 \ge -15.
```

This proves the claimed lower bound. The reasoning covers all
maximum degrees.

**Scope and attribution.** The upper construction, leaf adjacency
lemma and exclusion of small tree components are prior. The new
argument is the two nonedge tests for long runs and isolated cubic
vertices, followed by the charge count. Searches for Problem 7,
h(n,5), 7/6 and degree-monotone path saturation did not locate a
prior proof of the asymptotic; the 2021 minimum-saturation survey
separately lists it as Problem 14 (B. L. Currie, J. R. Faudree, R. J. Faudree,
J. R. Schmitt, *A survey of minimum saturated graphs*, Electron. J. Combin.
Dynamic Survey DS19, 2nd ed., Oct. 2021, §“Additional topics”). Priority is not yet independently
certified. The exact value of h(n,5) for each n is not proved.

## Prior work and what is new

*(Added by the verification campaign, 2026-12.)*

- **Source.** Y. Caro, J. Lauri, C. Zarb, *The saturation number for the length of degree monotone paths*, arXiv:1409.5213 (2014); Discuss. Math. Graph Theory 35(3) (2015) 557–569, doi:10.7151/dmgt.1817. Used here: Lemma 2.2 (a leaf nonadjacent to a maximum-degree vertex of a connected graph can be joined to it without increasing $`mp`$), Corollary 2.3 (the only saturated trees on $`\ge3`$ vertices are stars), the small-component step in the proof of Theorem 2.4 ($`h(n,k)\ge n`$ for $`k\ge4`$), and Proposition 2.8 (disjoint unions of $`P_3\square K_2`$, $`K_5-e`$, $`K_4`$ give $`h(n,5)\le(7n+c)/6`$, $`c\le35`$).
- **Restatement.** Problem 14 of the dynamic survey cited above (2021), which records no progress.
- **Later work.** The other degree-monotone-path papers found (Caro–Lauri–Zarb 2014 ×2, Ramsey numbers 2015/2017, Caro–Tuza "The Albertson–Turán problem and degree-monotone paths", arXiv:2612.16388, Dec. 2026) do not treat $`h(n,5)`$.
- **What is new.** The lower bound $`h(n,5)\ge(7n-15)/6`$: the exclusion of two leaves, two triangle components, two three-vertex runs and more than three exceptional cubic vertices by single-nonedge tests, and the charging of degree-2 vertices to vertices of degree $`\ge3`$.

## Reproducibility

No computation is used or bundled; the proof is by hand.
