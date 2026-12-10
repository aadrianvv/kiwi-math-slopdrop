> **Historical supporting lemma:** Restored as a proof input for [`MONOCHROMATIC-C4-PARITY-REDUCTION.md`](MONOCHROMATIC-C4-PARITY-REDUCTION.md) and [`../PROOF.md`](../PROOF.md). Any older open/weaker status lines in this file are superseded by [`../PROOF.md`](../PROOF.md).

# A square-root upper bound for monochromatic four-cycle leaves (Wave 7 #1)

**Original target.** [Kamčev's 2020 Barbados question](https://sites.google.com/site/sophiespirkl/open-problems/2020-open-problems-for-the-barbados-graph-theory-workshop) asks to determine the minimum possible total of maximum monochromatic edge-disjoint four-cycle packings in a red/blue complete graph. Equivalently, maximize the total leave L, the number of uncovered edges.

**Partial theorem, all colorings.**

```math
\max L \le n^{3/2}/\sqrt{2} + O(n^{5/4}).
```

This supersedes our bound with leading coefficient 55/64, and the elementary coefficient 1. The lower example still has coefficient 1/2, so the original question is open. The proof uses a simultaneous exchange across up to four previously packed cycles and a weighted three-walk count, not the spectral estimate from the prior draft.

## 1. At most O(n^(3/2)) packed edges can have many supports
Let G be any n-vertex graph, and let H be the C4-free leave of a maximum C4 packing P. Call a pair of distinct vertices good if it is a nonedge of H and has at least ten simple length-three paths in H. These ten paths are edge-disjoint: distinct paths cannot share a first or last edge, since two common neighbors of a pair would give a C4. A middle edge of one cannot be first or last of another (fixed endpoints); sharing a middle edge in reverse would also give a C4 on the endpoints and the two inner vertices.

A cycle in P has at most one good edge. If it had two, discard the cycle and use the good edges to close two edge-disjoint support paths from H. The second choice avoids at most three paths meeting the first. The resulting two cycles are edge-disjoint from all retained cycles.

For every packed cycle with one good edge, mark its other three edges. **The union of H and the marked edges is C4-free.** Otherwise take a four-cycle C in that union. If C uses j marked edges then j≥1 (H is C4-free); discard the q≤j packed cycles supplying those marked edges. For each discarded cycle, use its one good edge and a three-edge support path in H to create a replacement cycle. Choose the paths greedily and avoid the H-edges of C as well as earlier paths: at most 3(q−1)+(4−j)≤9 edges of H are forbidden when any choice is made. They block at most that many of the ten support paths. Add C as well. This gives q+1 mutually edge-disjoint cycles in place of q, contradicting maximum cardinality. Note that the good edges lie in the discarded packing, not in H or in C.

If S(H) is the good-pair graph, it follows that

```math
|E(G) \cap E(S(H))| \le (\mathrm{ex}(n,C4)-e(H))/3 = O(n^{3/2}). \qquad (1)
```

No leave edges are counted on the left. This is stronger than just knowing at least three out of every four packed edges are bad.

## 2. A weighted walk count detects many good pairs
For any C4-free H on n vertices let s=2e(H)/n^(3/2). We show

```math
2e(S(H)) \ge s^2 n^2 - O(n^{7/4}). \qquad (2)
```

First delete vertices of current degree below T=ceil(n^(1/4)) until none remain; put them back as isolates and call the graph J. It is induced on the retained vertices. The number of discarded edges is at most nT, so s_J=2e(J)/n^(3/2)=s−O(n^(−1/4)). Any good pair of J lies in its retained vertex set, is still a nonedge of H, and has the same ten support paths available in H. Thus it suffices to obtain (2) for J with s_J in place of s. Both s and s_J are bounded by the usual C4-free codegree bound.

Let A and d denote the adjacency matrix and degree vector of J. For nonisolated u, the sum of the numbers of length-three walks from u, divided by d(u), is (A²d)_u/d(u). Then a symmetric pairing gives

```math
\sum_{u:d(u)>0} (A^2 d)_u / d(u) \\
= \sum_{u,w:d(u)d(w)>0} (A^2)_{uw} d(w)/d(u) \\
\ge \sum_{u,w} (A^2)_{uw} \\
= \sum_v d(v)^2. \qquad (3)
```

For the inequality use the two reciprocal ratios for the (u,w) and (w,u) terms, with equality on the diagonal; a row or column of A² at an isolate is zero.

We upper bound the left side in (3) by the number of ordered good pairs plus a small error:
* If u≠v are nonadjacent, every length-three walk from u to v is simple (a repeat would imply uv is an edge). At most d(u) paths are possible, because fixing the first intermediate vertex leaves at most one choice for the second via the codegree bound. Thus an ordered good pair contributes at most one; a non-good nonedge contributes at most 9/d(u).
* If uv is an edge, every length-three walk between them backtracks (a simple one would give a C4 with uv), and there are d(u)+d(v)−1 walks. The normalized sum over all ordered edge pairs is at most sum d + sum d²/T. For v=u, closed length-three walks count each triangle at u twice, at most d(u) because any edge of J lies on at most one triangle. Thus the normalized sum over diagonal pairs is at most n.

Hence the error is O(n²/T+n^(3/2)), using sum d²≤n(n−1)+sum d and sum d=O(n^(3/2)). By Cauchy–Schwarz, sum d²≥s_J²n². This gives (2) with the stated T, and proves the stronger intermediate statement with sum d_J² in place of s_J²n².

## 3. Combine the two colors
Write p_i=e(G_i)/binom(n,2), s_i=2e(H_i)/n^(3/2) for the two colors. Equations (1) and (2) give

```math
s_i^2 \le 1-p_i + O(n^{-1/4}).
```

Indeed almost all good pairs must be outside their host color by (1). Since p_R+p_B=1, s_R²+s_B²≤1+O(n^(−1/4)); so s_R+s_B≤sqrt(2)+O(n^(−1/4)). Multiplying by n^(3/2)/2 proves the theorem.

For a fixed density split p,1−p, the sharper density-dependent expression is

```math
L \le (\sqrt{p}+\sqrt{1-p}) n^{3/2}/2 + O(n^{11/8}),
```

using sqrt(a+e)≤sqrt(a)+sqrt(e) uniformly including a=0. Thus near-attainment of the universal upper coefficient forces asymptotically balanced host colors. It also forces each pruned leave to have small degree variance relative to n², by equality in the stronger version of (2) and in Cauchy–Schwarz. Likewise the good-pair set in each leave differs by only o(n²) pairs from the other color: the sizes are each (1/2+o(1))n² on ordered pairs, and their intersection with their host color is small.

The same proof for any fixed r≥2 colors gives L≤sqrt(r(r−1)) n^(3/2)/2+O_r(n^(5/4)), by summing s_i²≤1−p_i+O(n^(−1/4)).

## Prior and remaining obstacle
The C4-free codegree bound and the relationship between a nonedge's length-three paths and the C4s created by adding the edge are standard; see the related but different four-cycle supersaturation literature, e.g. [He–Ma–Yang, arXiv:1912.00986](https://arxiv.org/abs/1912.00986). (Verification campaign, 2026-12: the link previously given here, hexagonmath.org/2611.00751v1, points to arXiv:2611.00751, which is a quantum-chemistry paper unrelated to four-cycles; it was replaced.) [Keevash–Sudakov](https://doi.org/10.1016/S0095-8956(03)00075-3) count edges in no monochromatic copy, not a packing leave. Targeted searches did not locate the marked-cycle exchange or this upper bound for the posed packing question; no priority certification is claimed. The exact coefficient remains between 1/2 and 1/sqrt(2). A further step should exploit structure of near-equality good-pair sets and the actual host coloring, rather than only their cardinalities.
