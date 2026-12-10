> **ID:** `Wave 24.6` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2025
> **Target / Source:** [arXiv:2508.08691 §5](https://arxiv.org/abs/2508.08691)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_06_packing_total_cones.py`](checks/check_06_packing_total_cones.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Packing total coloring of cones and complete multipartite graphs

**Published target.** [Ferme–Mesarič Štesl (2025/2026), §5](https://arxiv.org/html/2508.08691v2#S5) ask for exact packing total chromatic numbers of classical classes beyond paths and cycles, and for packing total critical classes. We give exact answers for cones over graphs of maximum degree two and for complete multipartite graphs, and classify criticality for wheels, fans, and complete multipartite graphs. We do not count the complete bipartite case as new: it is covered by the later [Ferme–Hedžet–Melicharova–Mesarič Štesl paper](https://arxiv.org/abs/2609.10107).

For any graph G, a packing total coloring is the packing coloring of its total graph $`T(G)`$. A number-1 class is a set of independent vertices of G together with a matching of edges not meeting those vertices. Color i repeats only at pairwise distance at least $`i+1`$ in $`T(G)`$.

## 1. Cones over paths and cycles

Let H be a nonempty disjoint union of paths and cycles (including isolated vertices, viewed as paths on one vertex), and $`G=K_1\vee H`$, with hub z. Put $`n=|V(H)|,\ e=|E(H)|`$. For each component on $`s`$ vertices define

```math
\begin{array}{c|c|c|c}
& A & B & \text{spoke slack}\\ \hline
P_s & \lceil(2s-1)/3\rceil & \lceil(s-1)/3\rceil & s\not\equiv1\pmod3\\
C_s & \lfloor2s/3\rfloor & \lfloor s/3\rfloor & s\not\equiv0\pmod3 .
\end{array}
```

Let $`I`$ be 1 if any component has spoke slack and 0 otherwise. If $`e>0`$, then the exact packing total chromatic number is

```math
\chi_\rho^{\prime\prime}(G)
= 2n+e+3-\sum_\mathrm{components}(A+B)-I.
```

If $`e=0`$ the cone is a star and its value is $`n+2`$.

**Proof.** The total graph of a path or cycle is the square of the path or cycle of alternating vertex and edge elements. Its independent-set number is A, by spacing selected elements at distance at least three along the alternating list. A packing of rim edges at total distance at least three has size B, by spacing their edge indices at least three along each rim path/cycle. In a cone only two base edges can have total distance three: their endpoints must be disjoint and have no cross edge in H. Thus color 2 either is a singleton (no larger than the total B if $`e>0`$) or can use at most $`\sum B`$ base edges. All colors at least 3 are singleton because the total diameter is at most three.

A color-1 class can use at most $`\sum A`$ base elements and at most one hub element (the hub or a spoke). A spoke can be added to a maximum base class iff some component has an original vertex not selected and not meeting a selected edge; this is exactly the slack column. To see the obstructions, if $`s=3q+1`$ for a path, the alternating list length is $`6q+1`$ and maximum spacing forces the positions $`0,3,\dots,6q`$. These selected vertices and edge endpoints use all $`s`$ base vertices. If $`s=3q`$ for a cycle, the alternating circular list length $`6q`$ forces spacing exactly three and again uses every base vertex. The constructions below verify slack in every other case. If no component has slack, choosing the hub as a vertex cannot beat $`\sum A`$: that would require attaining A using only edges in every component, but $`\lfloor s/2\rfloor<A`$ in each of the two forced-spacing component types. Hence the maximum color-1 size is $`\sum A+I`$.

For simultaneous attainment, label vertices of a component consecutively from 0, and let edge j mean the edge beginning at vertex j in that ordering. For every full triple $`3i,3i+1,3i+2`$, assign color 1 to vertex $`3i`$ and edge $`3i+1`$. On a path, use color 2 on every base edge whose index is 0 mod 3. If one or two vertices remain at the end of the path, select vertex $`3q`$ in color 1; in the two-remaining case the last vertex is available for a spoke. If $`s=3q`$ and we need a spoke in that component, replace the last triple's color-1 choices with its two end vertices, leaving its middle vertex available for the spoke. These changes do not affect color 2. On a cycle, use color 2 on edges $`2,5,\dots,3q-1`$ where $`q=\lfloor s/3\rfloor`$. Keep the full triples in color 1; when two vertices remain, select vertex $`3q`$, and when one remains leave it unselected. The last vertex in either leftover case is available for a spoke. The circular wrap gap of the color-2 edges is at least three. In all cases color 1 and color 2 are disjoint, and the constructions attain their respective maxima. The hub, all remaining vertices and edges, get distinct colors beginning at 3. This yields the formula since $`T(G)`$ has $`2n+e+1`$ vertices. If $`e=0`$, only color 1 can repeat in the star's diameter-two total graph, and its maximum is n (take all leaves), giving $`n+2`$. ∎

**Wheels.** For $`W_n=K_1\vee C_n`$, $`n\ge3`$, the formula simplifies to
$`\chi_\rho^{\prime\prime}(W_n)=2n+3`$.
Every wheel is packing total critical. Deleting a rim edge produces a fan with smaller value, given below. To delete any spoke, rotate an optimal coloring until that spoke is a singleton: our construction puts at most one spoke in colors 1 or 2. Distances can only increase when an edge is deleted, so that singleton's color disappears.

**Fans.** For $`F_n=K_1\vee P_n`$, $`n\ge2`$, the value is $`2n+2`$ if $`n\equiv1\pmod3`$, and $`2n+1`$ otherwise. Deleting a rim edge splits $`P_n`$ into paths with $`a+b=n`$, $`a,b>0`$. As $`A+B=s`$ on every path, the new value falls strictly unless $`a\equiv b\equiv1\pmod3`$; in that case it stays unchanged if $`n\ge5`$. For $`n=2`$ the deleted graph is a star and the value drops. The fan F3 is the diamond K_{2,1,1}, whose middle spoke can be deleted without changing the value by the multipartite calculation below. For deleting a spoke in any other fan, if $`n\equiv1`$ our construction uses none in the two reusable colors. Otherwise, our path construction and its reversal leave distinct vertices for the one used spoke (middle of the last triple versus its reflection in the case $`n\equiv0`$; the last versus the first vertex when $`n\equiv2`$). Thus any one spoke can be a singleton and its deletion drops the value. It follows that $`F_n`$ is packing total critical except for F3 and when $`n\equiv2\pmod3,\ n\ge5`$. For a connected graph of order at least two, strict decrease under deletion of each single edge implies strict decrease for every proper subgraph, since every proper subgraph omits an edge and packing total chromatic number is subgraph-monotone.

## 2. Complete multipartite graphs

Let the part sizes satisfy $`a_1\ge a_2\ge\cdots\ge a_r>0`$, $`r\ge2`$, and let $`n=\sum a_j`$, $`e=\sum_{i<j}a_i a_j`$. Then

```math
\chi_\rho^{\prime\prime}(K_{a_1,\ldots,a_r})=
n+e+1-\min\left(\left\lfloor\frac{n+a_1}{2}\right\rfloor,n-a_2\right).
```

Its total graph has diameter at most two: any two disjoint edges have a cross edge between their ends, and vertices see edges at distance at most two. Thus only color 1 repeats. Its selected vertices must come from one part. Once that part is chosen, adding another of its vertices loses at most one matching edge, so some optimum fills the part. The matching number among the remaining parts, whose total size is $`N`$ and largest size $`M`$, is $`\min(\lfloor N/2\rfloor,N-M)`$. If $`M`$ is dominant, pair each outside vertex to a distinct vertex of the dominant part. Otherwise, remove one from a largest part if needed to leave even order, arrange each part as a consecutive block in a line, and match the first half to the second half by offset exactly half the order; no block exceeds that offset. This proves the matching formula. Filling part j gives total $`\min(\lfloor(n+a_j)/2\rfloor,n-\max_{i\ne j}a_i)`$. Both entries in this minimum are maximized for $`j=1`$, proving the claim.

The connected complete multipartite graphs are critical **except** $`K_{a,1,1}`$ for $`a\ge2`$. To avoid any one edge in the maximum color-1 class, fill the largest part and choose a maximum matching among the other parts that omits that edge. Any edge incident to the largest part is already avoided. An edge in the residual multipartite graph can be forced into all maximum matchings only if that residual graph is $`K_2`$: if one end is in a nonsingleton part, use its twin to exchange endpoints or partners; if both ends are singleton parts, use a third unmatched vertex to replace it, or use another matching edge and pair its ends with the original singleton ends. The only possible exception is $`K_{a,1,1}`$ at the edge between singleton parts. For $`a\ge2`$ that deletion gives $`K_{a,2}`$ with equal packing total chromatic number by the formula. When $`a=1`$, the original is $`K_3`$ and deleting any edge makes $`P_3`$ with a smaller value.

**Prior-art limits.** The path and cycle independence identities and the complete bipartite packing result are credited as existing ingredients. Searches by title, authors, criticality and the wheel/fan/multipartite formulas did not locate the cone theorem or these criticality classifications. No general critical-graph characterization is claimed.
