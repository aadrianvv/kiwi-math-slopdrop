# Spanning-tree input to the polylogarithmic approximation

## 1. Spanning trees used in the constraints

We use a polynomial-size list of spanning trees of $G$ (repetitions allowed), sampled uniformly from the list, with
$$
W=\max_{xy\in E}\mathbb E_T d_T(x,y)=\log^{O(1)}(2n).
\tag{1}
$$
Hence $\mathbb E_T d_T(x,y)\le Wd_G(x,y)$ on every pair. These are actual subgraph trees. The distributional theorem is classical; see e.g. [Abraham–Bartal–Neiman, *Nearly Tight Low Stretch Spanning Trees*, Theorem 1](https://arxiv.org/abs/0808.2017). To specify how to obtain a finite list with polynomial resources, we include a reduction using only the polynomial-time average-stretch theorem of [Elkin–Emek–Spielman–Teng, *Lower-Stretch Spanning Trees*, pp. 2–3](https://arxiv.org/pdf/cs/0411064#page=2) for simple unweighted graphs. No oracle for exact sampling from a distribution on trees is needed.

Given positive rational edge demands $p_e$ summing to one, put $m=|E|$. Replace each edge $e$ by $\lceil m p_e\rceil$ internally disjoint length-two paths on fresh intermediate vertices, obtaining a simple unweighted graph with at most $4m$ edges. In a low-average-stretch spanning tree of this graph, the two-edge paths present in full give, on suppression of their midpoints, a spanning tree $T$ of the original graph: all remaining new vertices are leaves. For each copy of $e=xy$, the sum of the two edge stretches is at least the tree distance between $x$ and $y$, namely $2d_T(x,y)$. Thus $\sum p_e d_T(e)\le B$ for a polylogarithmic $B$ independent of the demands. Here $d_T(e)$ denotes the distance between the endpoints of $e$.

Start with weights one and take $N=n^2$ rounds. In each round normalize the weights to probabilities $p_e$, take such a tree, then multiply each weight by $1+d_T(e)/n$. Total weight increases by a factor at most $1+B/n$, while for each edge the log of its weight increases by at least $d_T(e)/(2n)$. Therefore the uniform list of these $N$ trees has $W\le2B+2n\log(m)/N$. All weights have polynomial bit lengths. This argument uses edge demands, not changes in the lengths defining $d_G$.
