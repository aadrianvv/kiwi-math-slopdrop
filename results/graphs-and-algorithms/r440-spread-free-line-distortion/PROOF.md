# A spread-free polynomial-in-optimum algorithm for line distortion

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r440.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

**Theorem.** For an arbitrary $n$-point metric $(X,d)$, $n\ge2$, let $c$ be its minimum multiplicative distortion into the real line. In deterministic polynomial time one can find a noncontracting layout of distortion at most
$$
 \min\{4c^7,\,12n\}.
$$
In particular this is an $O(n^{6/7})$ approximation, without any spread parameter. For rational input the running time is polynomial in the ordinary binary input size. Neither bounded weights nor an underlying unweighted graph are required.

This is the **continuous line** target, not a bijection to prescribed positions. Compare [Bădoiu–Chuzhoy–Indyk–Sidiropoulos, *Low-distortion embeddings of general metrics into the line*](https://sidiropo.github.io/papers/line_stoc2005_full.pdf), including the polynomial hardness even on weighted trees and their polynomial-in-optimum positive result on weighted trees; [Bădoiu–Indyk–Sidiropoulos, *Approximation algorithms for embedding general metrics into trees*, §§1.1–1.2](https://sidiropo.github.io/papers/trees_full.pdf#page=2), which give a spread-dependent composition bound for the line and note the lack of a polynomial-in-optimum approximation there; and [Nayyeri–Raichel, *Reality Distortion*, Theorem 1.3](https://personal.utdallas.edu/~bar150630/distortion.pdf#page=3), whose constant-factor algorithm has running time depending on both distortion and spread. The claim is a spread-free bound with fixed polynomial running-time exponent, not a tight exponent or an improvement for every regime.

The ingredient is approximate **nested monotonicity** of distances in an order. This is related to [Chepoi–Seston's factor-16 Robinson fitting theorem](https://pageperso.lis-lab.fr/~victor.chepoi/robinson_chepoi_seston.pdf), which already supplies one way to obtain a weaker polynomial bound after a log transform and the routing lemma below. We give a short, separate tournament algorithm to obtain the displayed exponent.

## 1. Consistent comparisons, not a consistent order

Use $C\ge1$ and orient every unordered pair, writing $x\to y$ for a directed pair. Require for all distinct $x,y,z$ that
$$
 d(x,z)>C d(x,y)
 \quad\Longrightarrow\quad
 (x\to z\ \Longleftrightarrow\ y\to z).
 \tag{1}
$$
These are binary equalities up to complementation: one Boolean variable for each unordered pair suffices. Propagate signs along the equality graph, rejecting inconsistent cycles, and choose any consistent signs in the other case. Do **not** require transitivity.

Use the smallest successful $C$ among $1$ and all ratios $d(x,z)/d(x,y)\ge1$. It is at most $c$. Indeed use an optimal noncontracting line order: if $z$ were between $x$ and $y$ then $d(x,z)\le c d(x,y)$, proving (1) with $C=c$. The comparisons change only at the listed ratios, with a constraint dropped at equality. An optimum exists because in each order one may decrease all gaps to the successive original distances, keeping non-contraction by the triangle inequality.

Now run quicksort with this tournament. In each current set take any pivot $p$, put the $u\to p$ vertices before it and the $p\to u$ vertices after it, and recurse on the two sides. Write $<$ for the resulting linear order. For any two distinct vertices $x<y$, let their separator be the first pivot to separate them, including a pivot equal to either one. Thus it lies in $[x,y]$ and we have the tournament comparisons $x\to p\to y$, omitting equalities. All points between $x$ and $y$ were present in this call, since every call gives a contiguous block.

**Claim.** Each such interval has
$$
 \operatorname{diam}_d[x,y]\le 2 C^3 d(x,y).
 \tag{2}
$$

First $d(p,x),d(p,y)\le C d(x,y)$ by (1), since a distinct separator treats the two ends differently. For $x\le z<p$ we show $d(p,z)\le C^2 d(p,x)$. If $z=x$ this is immediate. Otherwise let $q$ separate $x,z$ in the earlier side of $p$. We have
$$
 x\to q\to z,\qquad x,q,z\to p,
$$
again omitting equalities. If $q\ne x$, then $q$ treats $x,p$ differently, so $d(p,q)\le C d(p,x)$; this inequality also holds if $q=x$. If $q\ne z$, then $z$ treats $q,p$ differently, so $d(p,z)\le C d(p,q)$; this also holds if $q=z$. This proves the bound. Reverse the comparisons for $p<z\le y$. All points of $[x,y]$ are thus within $C^3 d(x,y)$ of $p$, proving (2).

## 2. Routing nested intervals

More generally suppose an order satisfies
$$
 d(u,v)\le B d(a,b)\qquad(a\le u<v\le b).
$$
Set consecutive layout gaps to the corresponding metric distances. The layout is noncontracting. We prove its distortion is at most $c B^2$.

Fix any interval $I=[x,y]$, and a minimum spanning tree on its points with edge lengths $d$. Assign each consecutive gap of $I$ to a different tree edge crossing that gap in the order. This is possible by Hall's theorem: any $j$ marked gaps partition $I$ into $j+1$ nonempty blocks, and connectivity requires at least $j$ edges between different blocks. Each assigned gap costs at most $B$ times the corresponding edge length by nested monotonicity. Thus the layout interval length is at most $B$ times the spanning-tree weight. But the tree weight is at most $c\,\operatorname{diam}_d I$: order just these points according to an optimal noncontracting line embedding and telescope its gaps. Finally $\operatorname{diam}_d I\le B d(x,y)$. This proves the bound without a sum over scales or any loss depending on the spread.

Taking $B=2C^3$ from (2) gives $4c^7$. The computation uses only rational comparisons, Boolean propagation, ordering and sums of input lengths. For the other term take the better measured layout with [Matoušek, *Bi-Lipschitz embeddings into low-dimensional Euclidean spaces*, §3, Statement 3.2](https://dml.cz/bitstream/handle/10338.dmlcz/106892/CommentatMathUnivCarol_031-1990-3_19.pdf#page=6). This $12n$ bound is constructive in polynomial time: the component splits at half the maximum spanning-tree edge length (in a minimum spanning tree) are proper, and the proof uses spanning trees, traversals and recursive layouts on the disjoint components. Hence the approximation factor is at most $\min(4c^6,12n/c)=O(n^{6/7})$.

## 3. Why the older additive fitting result is relevant

For perspective take $\log d$ off the diagonal, adding a sufficiently large common constant to keep all off-diagonal dissimilarities positive. Use zero on the diagonal. Off-diagonal logarithms of the optimal noncontracting line distances shifted by the same constant minus $\frac12\log c$ give a Robinson matrix within $\frac12\log c$ in sup norm. Thus a factor-16 additive fit gives an order with $\log d(u,v)-\log d(a,b)\le16\log c$ for every nested pair, by comparing both entries with the fit. Constant-accuracy rational approximations of the logs merely introduce an absolute constant factor after exponentiation. Together with §2 this already gives $O(c^{33})$ by combining results. This is a derived comparison, not a claim that Chepoi–Seston stated a multiplicative line-embedding guarantee. The algorithm of §1 does not use additive fitting or logarithms.
