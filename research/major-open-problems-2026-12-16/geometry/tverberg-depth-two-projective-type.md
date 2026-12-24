# Projective-space topology for the depth-two Tverberg region

Independently checked research draft, 17 December 2026; priority remains provisional.

For a finite set \(P=\{p_1,\ldots,p_n\}\subset\mathbb R^d\), write \(D_2(P)\) for the points belonging to the convex hulls of two disjoint nonempty subsets of \(P\). Equivalently they admit a partition of \(P\) into two parts both containing the point in their convex hulls, since unused points can be added to either part.

**Theorem.** Suppose \(P\) is in affine general position, meaning any \(d+1\) of its points are affinely independent, and put \(r=n-d-1\ge1\). If
\[
                               n>4(r-1),
\tag{1}
\]
then \(D_2(P)\) is homotopy equivalent to \(\mathbb RP^{r-1}\). In particular it is noncontractible for \(r\ge2\) in this range. If \(n=d+3\) and \(d\ge2\), \(D_2(P)\) is in fact homeomorphic to a circle for every such set \(P\).

The projective parametrization and general path-connectedness are already in [Soberón, arXiv:2605.21305, §§2 and 6](https://arxiv.org/html/2605.21305v2). The new step here is the restricted convex-fiber description, which gives the homotopy type rather than only connectedness.

## 1. Soberón’s Radon map, recalled

Let \(A\) have columns \((p_i,1)\), let \(A_0\) be its first \(d\) rows, and let \(L=\ker A\). Every \(z\in L\) has \(\sum z_i=0\). The image of
\[
   \Phi:\mathbb P(L)\longrightarrow \mathbb R^d,\qquad
   [z]\longmapsto A_0|z|/\|z\|_1
\tag{2}
\]
is exactly \(D_2(P)\). For the proof normalize \(\|z\|_1=1\), and write \(z=z^+-z^-\) with \(z^+_i,z^-_i\ge0\), disjoint supports, and each summing to \(1/2\). The two probability vectors \(2z^+\) and \(2z^-\) both represent \(\Phi[z]\), because \(A_0 z=0\). Conversely, given disjoint probability vectors \(\alpha,\beta\) representing the same point, take \(z=(\alpha-\beta)/2\); then \(z\) is already normalized and gives that point in (2). The map is well-defined and continuous. Its source is \(\mathbb RP^{\dim L-1}\), which gives the path-connectedness assertion.

In affine general position \(\operatorname{rank} A=d+1\), so \(\dim L=r\). Moreover, no nonzero \(z\in L\) can have \(r\) or more zero entries: its support would have size at most \(n-r=d+1\), contradicting the independence of the corresponding columns. (This is the usual general-position property of the Gale rows.)

## 2. A fiber is either a point or an ordinary convex polytope

Take distinct projective points in one fiber and choose unit \(\ell^1\) representatives \(u,v\in L\). Since their images agree and \(\sum_i|u_i|=\sum_i|v_i|=1\), one has \(|u|-|v|\in L\). Assign each index to one of the four sign patterns of \((u_i,v_i)\), with either sign permitted at a zero. Under (1), at least \(r\) coordinates have one pattern. Flipping the signs of \(u\) and \(v\) individually, without changing \(|u|-|v|\), make that pattern nonnegative in both variables. Therefore \(|u|-|v|-u+v\in L\) and vanishes on at least \(r\) coordinates. By the support property it is zero, or equivalently
\[
                                      u^-=v^-=:b .
\tag{3}
\]
The support of \(b\) has cardinality at most \(r-1\), since \(u-v\ne0\) vanishes there. Also \(\sum b_i=1/2\).

For every normalized \(w\in L\), at most one orientation has negative support of size at most \(r-1\). Indeed, there are at most \(r-1\) zeros; if both sides were small then \(n\le3(r-1)\), contrary to (1). Thus the signs in (3) are coherent across the whole fiber: fix \(u\) in the orientation furnished by a distinct partner, then the argument with any other projective point of the same fiber must use that orientation of \(u\). Every projective point in this fiber has exactly one representative in
\[
 E(b)=\{z\in L: z_i=-b_i\ \text{when } b_i>0,\quad
                       z_i\ge0\ \text{when } b_i=0\}.
\]
Conversely every \(z\) in this set has \(\|z\|_1=1\), because the negative mass is fixed at \(1/2\) and \(\sum z_i=0\). Its image under (2) is \(2A_0b\), so it belongs to the fiber. The set \(E(b)\) is a compact convex polytope, and projectivization is a continuous bijection from it onto the fiber (the opposite orientation cannot have negative entries equal to the fixed nonzero \(b\)). Compactness and the Hausdorff property make this a homeomorphism. A singleton fiber is already contractible.

## 3. Topological conclusions

The range \(D_2(P)\) is a finite union of compact convex polytopes \(\operatorname{conv}(A')\cap\operatorname{conv}(P\setminus A')\) over \(A'\subset P\). It is a finite polyhedron, for example by refining along all the finitely many supporting/equality hyperplanes used to describe these polytopes, then triangulating the resulting face complex. The source \(\mathbb RP^{r-1}\) is also a finite polyhedron. Both are Euclidean neighborhood retracts. Map (2) is onto and proper by compactness, and its contractible compact fibers are cell-like. Thus [Lacher, *Cell-like mappings I*, Pacific J. Math. 30 (1969), Corollary 1.3](https://msp.org/pjm/1969/30-3/pjm-v30-n3-p14-s.pdf#page=5) gives a homotopy equivalence. In particular its mod-two cohomology ring is \(\mathbb F_2[a]/(a^r)\), \(\deg a=1\).

When \(r=2,\ d\ge2\), condition (1) holds since \(n=d+3\ge5\). Each nonsingleton fiber has \(\operatorname{supp} b=\{i\}\), \(b_i=1/2\), so there are at most \(n\) such fibers. The corresponding \(E(b)\) lies in a line in \(L\) (the \(i\)th coordinate functional is nonzero) and is a compact interval. Hence it projects homeomorphically to a proper closed arc of the projective circle. The map is a quotient map, and collapsing any finite collection of disjoint proper closed arcs of a circle yields a circle, by a monotone reparametrization constant on exactly those arcs. This proves the claimed homeomorphism.

## 4. Precise relation to the question

This answers a slice of [Patrick Schnider, Problem 5 and Question 1 in Oberwolfach Report 3/2024, p. 193](https://publications.mfo.de/bitstream/handle/mfo/4109/OWR_2024_03.pdf?sequence=4#page=57), asking when all Tverberg-depth regions \(D_k\) are contractible. The report's displayed partition formula omits the membership of the query point, but its definition of \(D_k\) and the surrounding text make that intended membership explicit; the convention here is also the usual one in [Schnider–Soberón, *Enclosing Depth and Other Depth Measures*, Combinatorica (2023)](https://doi.org/10.1007/s00493-023-00045-4). The report notes convexity in the plane below the \(n/3\) threshold and disconnected examples near large depth. The theorem here is specifically a complete homotopy-type description of the **depth-two** region in the indicated low-affine-redundancy range, not a result about all depths or about contractibility at large \(n\) for fixed \(d\). The projective parametrization, its use with cohomology and fibers, and the general connectedness implication are prior in [Soberón, *Tverberg cores and Kalai’s cascade conjecture*, arXiv:2605.21305, §2 and the proof of Theorem 6](https://arxiv.org/html/2605.21305v2) (present in the May 2026 first version as well). In the tight dimension comparison, that work detects a fiber with an antipodal connection on the sphere and uses it to find a Radon core. It does not assert contractible fibers of the projective map under (1), a projective-space homotopy type of the region, or the exact circle. Classical Gale descriptions of Radon partitions, for example [*On the number of vertices of projective polytopes*, §5](https://doi.org/10.1112/mtk.12193), concern sign patterns. Targeted searches did not locate the same homotopy result; this is not a priority certification.
