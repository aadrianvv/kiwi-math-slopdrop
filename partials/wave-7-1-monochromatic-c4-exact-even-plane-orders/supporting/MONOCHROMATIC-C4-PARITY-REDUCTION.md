> **Release note (2026-12-09):** This reduction is closed by the companion theorem in [`../PROOF.md`](../PROOF.md) together with the three restored supporting files [`MONOCHROMATIC-C4-LINEAR-UPPER-ERROR.md`](MONOCHROMATIC-C4-LINEAR-UPPER-ERROR.md), [`MONOCHROMATIC-C4-SPARSE-COLOR.md`](MONOCHROMATIC-C4-SPARSE-COLOR.md), and [`MONOCHROMATIC-C4-MULTICYCLE-EXCHANGE.md`](MONOCHROMATIC-C4-MULTICYCLE-EXCHANGE.md). Any older remarks in §5 below describing the weighted maximum as unresolved are superseded by [`../PROOF.md`](../PROOF.md).

# An exact reduction to parity-weighted C4-free extremality

**Wave 7 #1, proof draft.** For all sufficiently large even prime powers q and n=q²+q+1, let M(n) be the worst optimum leave of a red/blue coloring of K_n. Define

```math
W(n)=\max_{F\ C_4\text{-free on }n\text{ vertices}} (e(F)+o(\bar F)/2),
```

where o counts odd-degree vertices. Then M(n) is exactly W(n) rounded up to the congruence class of binom(n,2) modulo four. An extremizing coloring can be chosen with one color C4-free. The weighted maximum W(n) is not yet evaluated.

## 1. Sparse host and dense core

Choose an extremal coloring with sparse red host G and let H be a maximum red packing leave. By the density argument in [`MONOCHROMATIC-C4-LINEAR-UPPER-ERROR.md`](MONOCHROMATIC-C4-LINEAR-UPPER-ERROR.md), e(G)=O(n^(3/2)): the extremal lower bound E+q²/2 ≥ n^(3/2)/2 activates that argument without any change. Here E=q(q+1)²/2 by [Füredi](https://doi.org/10.1006/jctb.1996.0052). The lower bound comes from the orthogonal polarity graph, in which the q² nonabsolute vertices have degree q+1, odd; n is odd, so those complement degrees are odd too.

Let X consist of vertices with red degree above n/8, let h=|X|=O(q), and Y=V minus X. Apply the blue routing in [`MONOCHROMATIC-C4-SPARSE-COLOR.md`](MONOCHROMATIC-C4-SPARSE-COLOR.md): pack C4s inside X, then cover pairs of crossing blue edges at each x with cycles through Y. There remain at most ex(h,C4) blue edges in X and at most h crossing edges. On Y the blue residual minimum degree is at least |Y|−1−n/8−17h, hence at least 5|Y|/6 for large q. Indeed the routing needs only common neighborhoods of linear size and costs at most 17h at each Y-vertex, and lowering the red threshold from n/4 only improves that argument.

Let T be the odd-degree set of the residual on Y. If |T|≥|Y|/2, the residual induced on T has minimum degree at least |T|−|Y|/6≥|T|/2 (using minimum degree at least 5|Y|/6 on Y). Dirac's theorem and even |T| give a perfect matching; deleting it leaves all degrees even. If |T|<|Y|/2, pair all of T and delete a two-edge path for each pair, using unused edges and bounded intermediate load as in the sparse-color draft, costing |T| edges in total. In both cases each vertex loses O(1) edges and the cost is at most |Y|/2. Then remove at most three edge-disjoint triangles to correct the edge-count residue modulo four, costing at most nine edges. By [Taylor](https://arxiv.org/abs/1607.06315), the resulting graph on Y has a C4 decomposition. In particular

```math
L_\mathrm{blue}\le n/2+O(1+h^{3/2}).
```

Put s=E−e(H)≥0. Comparing with M(n)≥E+q²/2 gives

```math
s\le(q+1)/2+O(1+h^{3/2})=O(q^{3/2}). \qquad (1)
```

## 2. A local count of missing codegrees forces h=O(1)

Write d(v)=d_H(v) and a(v) for the number of vertices other than v with which v has no common neighbor in H. Every pair has at most one common neighbor because H is C4-free. Thus

```math
A:=\sum_v a(v)=n(n-1)-\sum_v d(v)(d(v)-1)
\le(2q+1)(q+1+2s)=O(q(q+s)).
```

For the inequality use the tangent to t(t−1) at q+1, n−1=q(q+1), and $`\sum_v d(v)=n(q+1)-(q+1)-2s`$. The same calculation, with the quadratic remainder retained, gives

```math
\sum_v(d(v)-(q+1))^2\le (2q+1)(q+1+2s).
```

In particular max d(v)=O(q^{5/4}) by (1).

A nonedge of H is good if it has ten or more simple length-three paths in H. The marked-cycle exchange in [`MONOCHROMATIC-C4-MULTICYCLE-EXCHANGE.md`](MONOCHROMATIC-C4-MULTICYCLE-EXCHANGE.md) bounds the number of good red edges in the entire host by s/3. Hence every x in X has at least n/9 red neighbors u which are nonneighbors in H and not good, for sufficiently large q: at most max d+s/3=o(n) red neighbors are excluded. For such u, at most nine vertices w in N_H(x) can have a common H-neighbor with u. Each such common neighbor gives a simple length-three H-path from x to u (u is not adjacent to x, so the common neighbor cannot be x; u is not in N_H(x)). All other w contribute one missing ordered codegree (w,u). For fixed x these ordered pairs are distinct. Consequently

```math
(n/9)(d(x)-9)\le A,\qquad d(x)=O(1+s/q)=O(q^{1/2}).
```

Now a(x)=n−1−sum_{w in N_H(x)}(d(w)−1), since the distance-two endpoints are all distinct. The subtracted sum is O(q^{1/2}q^{5/4})=o(n). Thus a(x)≥n/2 and

```math
h\le 2A/n=O(1+s/q). \qquad (2)
```

Combining (1) and (2) gives s=O(q), then h=O(1). For example, when s≥q, the term O((1+s/q)^(3/2)) in (1) divided by s is O(s^(1/2)/q^(3/2))=o(1) by the initial s=O(q^(3/2)). This absorbs it.

## 3. Delete a low-degree vertex to eliminate the exceptions

The bounds already proved give s≤(q+1)/2+O(1) from (1), and d(x)=O(1) for every x in X. By [Firke–Kosek–Nash–Williford](https://arxiv.org/abs/1201.4912) (JCTB 103 (2013), Theorem 1), ex(q²+q,C4)≤E−q for every even q (with equality when q is a power of two); only this upper bound is used. If x exists, H−x is C4-free, so E−s−d(x)≤E−q and s≥q−d(x)=q−O(1), contradicting the preceding bound. Thus X is empty and the original blue graph has minimum degree at least 7n/8−1.

## 4. Exact parity repair and rounding

Let T be the original blue odd-degree set. If |T|<2n/5, the two-edge-path repair and triangle residue correction would give blue leave ≤2n/5+9, impossible for an extremizer because M(n)≥E+q²/2 and e(H)≤E. Hence |T|≥2n/5, and the blue graph induced on T has a perfect matching as in Section 1. Start with this matching as the blue leave. Select up to three distinct matching edges and replace each selected edge ab by a two-edge blue path awb. The intermediate vertices can be distinct and outside the selected matching endpoints: the original common neighborhoods have linear size. The replacement paths are edge-disjoint from one another and from the retained matching; a retained matching edge has neither endpoint a selected matching endpoint. Each replacement adds exactly one edge without changing the odd set. Choose between zero and three replacements so that the residual blue graph has edge count divisible by four. Its minimum degree is still 7n/8−O(1) and all its degrees are even; apply [Taylor](https://arxiv.org/abs/1607.06315). The constructed blue leave attains the smallest integer at least |T|/2 congruent to the original blue edge count modulo four.

Since red packing removes an even degree at every vertex, |T|=o(complement H). Adding the red leave e(H) changes the residue to binom(n,2) modulo four; therefore M(n) is at most e(H)+o(complement H)/2 rounded up to that residue. This is at most the rounded W(n). Conversely, use a maximizing C4-free F as red. Its whole edge set is uncovered, and blue must leave at least o(complement F)/2 edges by parity. Every total leave is congruent to binom(n,2) modulo four, so the rounded W(n) is also a lower bound. This proves equality and verifies the claim about a C4-free color in an extremizer.

## 5. What is left: a narrow weighted stability band

Write B=E+q²/2, the orthogonal polarity value. The score e(F)+o(complement F)/2 is nondecreasing under adding edges: each addition flips two vertex parities and loses at most one unit from the odd count divided by two. A polarity graph with a absolute points has score ((q+2)n−2a)/2, because n is odd, q is even, and its degrees are q at absolute points and q+1 otherwise. Every plane polarity has at least q+1 absolute points (the standard polarity bound underlying Füredi's result), so no subgraph of a polarity graph scores above B.

By the stability theorem of [He–Ma–Yang](https://arxiv.org/abs/1912.00986), for each fixed epsilon>0, a C4-free graph with deficit s≤(1/2−epsilon)q lies in a polarity graph for q sufficiently large. On the other hand, if s≥(q+1)/2 its score is at most E−s+n/2≤B even without structural information. Hence an improvement over B must come from the band (1/2−o(1))q≤s<(q+1)/2. This also proves B≤M(n)≤B+o(q), with the upper/lower bounds understood as asymptotic real inequalities, even after rounding. For q a power of two divisible by eight, B itself has the required mod-four residue. Determining whether any graph in the unresolved band improves the polarity value is the remaining question on this subsequence. Other orders remain open. No priority claim is made for this reduction.
