# The last two exceptional edge counts for planar specialty

**Result.** For simple planar graphs let $`S(G)=\sum_{uv\in E(G)}\min(\deg u,\deg v)`$. Then the exact maxima at 31 and 32 edges are **151 and 155**, respectively. This answers the last two sizes in [Sah–Sawhney, Question 24 (2018)](https://arxiv.org/abs/1801.02532). The first value beats their suggested 149 example; the second proves optimality of their 155 example. It does not settle the sizes 10–29 in Question 24.

**Witnesses.** Append a leaf to an icosahedral graph for 31 edges: every old edge still has weight 5 and the new edge has weight 1. For 32 edges add a vertex in a triangular face, adjacent to two of its vertices. The old edge between those vertices now has weight 6, the other 29 retain weight 5, and the two new edges both have weight 2. These use 13 vertices.

## Upper bounds

Discard isolated vertices. It is enough to prove the bounds for connected graphs: if two components are nontrivial, choose an outer-face vertex from each in separate planar embeddings and identify those vertices. This preserves planarity, simplicity and edge count, and cannot decrease any edge contribution.

Write $`m\in\{31,32\}`$ and $`d_1\ge d_2\ge d_3`$ for the largest degrees. There are at least 13 vertices by the planar edge bound. As in Sah–Sawhney and McKay's earlier thread, let $`V_t=\{v:\deg(v)\ge t\}`$. Then $`S(G)=\sum_{t\ge1}e(G[V_t])`$. For $`|V_t|\ge3`$, use $`e(G[V_t])\le3|V_t|-6`$; for one or two vertices use 0 or 1. Summing the resulting bounds gives

```math
S(G)\le 6m-C,\qquad C=3d_1+2d_2+d_3.
```

At $`t=1`$ the bound $`3|V_1|-6`$ has at least one unit of slack, since $`m\le32`$ and $`|V_1|\ge13`$. Hence if $`C\ge36`$, then $`S(G)\le6m-37`$, the two desired bounds.

Suppose $`C\le35`$. Then $`d_3\le5`$ and $`d_2\le6`$ (the second bound follows from $`5d_2+1\le35`$). Therefore compared to paying 5 per edge, at most one edge produces a bonus and that bonus is at most 1.

Call a vertex *low* if its degree is at most 4. There must be a low vertex, since $`2m\le64<65\le5|V_1|`$. If there are two low vertices $`x,y`$, each contributes a total loss of at least 4 relative to paying 5, on its incident edges alone. If $`xy`$ is an edge, remove the smaller of the two assigned losses $`5-d_x,5-d_y`$ to avoid double counting. Unless both degrees are 1, the minimum possible resulting bound is 7: it is attained by degrees $`(1,4)`$ or $`(4,4)`$, as seen by substituting the four possible degrees into $`d_x(5-d_x)+d_y(5-d_y)-\min(5-d_x,5-d_y)`$. Adjacent leaves are impossible in our connected graph with more than one edge. Thus $`S(G)\le5m-7+1=5m-6`$, enough in both cases.

There remains exactly one low vertex, of degree $`d`$. There are exactly 13 vertices, since 13 other vertices of degree at least 5 would contribute more than $`2m`$. The 12 high vertices consume degree sum at least 60. If $`m=31`$, then $`d\le2`$. For $`d=2`$ all 12 high vertices have degree 5, so $`S\le155-6=149`$. For $`d=1`$ only one high vertex can have degree 6, so there is no bonus and $`S\le155-4=151`$.

For $`m=32`$, consider the four possible $`d`$.
* $`d=1`$: the 12 high degrees exceed 5 by 3 in total. The only possible distributions are one excess 3, excesses 2 and 1, or three excesses 1. They respectively give $`C=39,38,36`$, all excluded here.
* $`d=2`$: the loss from the low vertex is 6, so even with the bonus $`S\le160-6+1=155`$.
* $`d=3`$: the high degrees exceed 5 by 1, hence there is no bonus and $`S\le160-6=154`$.
* $`d=4`$: the degree sequence would be $`5^{12},4`$, excluded by Schmeichel and Hakimi, *On planar graphical degree sequences*, SIAM J. Appl. Math. 32 (1977), 598–609, Theorem 2. This is the same known obstruction used in the $`N=34`$ portion of the proof of Sah–Sawhney's Theorem 23.

## Novelty and the fixed-vertex question

For planar graphs on a fixed $`n\ge13`$ vertices, the often repeated conjectural maximum $`18n-72`$ is **already implied** by Sah–Sawhney Theorem 23. One may add edges monotonically to a triangulation with $`m=3n-6`$; their fixed-edge bound agrees, with a matching construction on the minimum number of vertices. Do not count this as an original result or assume a source saying it is open supersedes Theorem 23.

A direct ancillary equality criterion from the same layer proof: for $`n\ge15`$, an optimizer at fixed vertex count must be a triangulation of maximum degree 6, and every induced degree upper-level set for thresholds 3, 4, 5 and 6 must itself be a triangulation. Conversely these conditions suffice. To see the only non-immediate point, the third largest degree is at least 4, since otherwise the degree sum is $`\le5n-8<6n-12`$. If $`d_3\le5`$ and $`d_2\le5`$, the total degree sum forces $`d_1\ge n-7\ge8`$; then $`C\ge36`$, with equality only if $`d_1=8,d_2=d_3=4`$, incompatible with the total sum. If $`d_3\le5<d_2`$, the degree sum rules out $`d_1=d_2=6`$ at $`n\ge15`$, so $`C\ge37`$. If $`d_3\ge6`$, then $`C\ge36`$ with equality only when the largest three degrees are all 6. Thus equality forces maximum degree 6 and all indicated layer bounds to be tight. This criterion is not an extra wave entry.

Searches for the title and Question 24, both exact values, the two icosahedral augmentations and indexed Lean/agent repositories returned no matching answer to either edge-count case. The classical degree obstruction, original summation bound and 32-edge construction are credited; no priority certification is asserted.
