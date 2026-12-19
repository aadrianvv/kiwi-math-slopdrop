# Low coefficients of the long cubical local h-vector

This is a scoped result for [Athanasiadis, Cubical Subdivisions and Local h-Vectors, Questions 6.8–6.10](https://arxiv.org/pdf/1007.3154#page=18). Write \(L_C(\Gamma,x)=\sum_{j=0}^{d+1}L_jx^j\) for the **long** local polynomial of a cubical subdivision \(\Gamma\) of a \(d\)-cube \(C\). Then:

1. \(L_2\ge0\) for every locally quasi-geometric cubical subdivision, in every dimension; thus all coefficients are nonnegative if \(d\le4\). If its interior vertex links are flag then \(L_2\ge(d-1)L_1\) for \(d\ge2\), giving local unimodality through dimension \(4\) in that subclass.
2. Every cubical subdivision of a Buchsbaum cubical complex of dimension at most \(3\) increases the long and short cubical \(h\)-polynomials coefficientwise, **without** a locally quasi-geometric hypothesis. For locally quasi-geometric subdivisions the analogous assertion holds through dimension \(4\), and the first two and last two nonconstant long coefficients other than the Euler term cannot decrease in any dimension.

The original paper already proves short local nonnegativity in all dimensions under local quasi-geometricity (Theorem 4.3), the long local formulas and symmetry (Example 6.4 and Corollary 6.5), and unrestricted long monotonicity in dimension at most \(2\). Its Example 3.2(e) has \(L_C=-4x^2\), showing why Result 1 cannot omit the subdivision hypothesis. No all-dimensional long local positivity or full-dimensional unrestricted monotonicity is asserted. Targeted searches did not locate the dimension-three arbitrary-subdivision cancellation below.

## 1. Interior-edge accounting

For \(d\ge2\), let \(I\) and \(E\) count interior vertices and interior edges (carrier equal to \(C\)), and \(B\) count vertices in the relative interiors of the original facets of \(C\). Athanasiadis's Example 6.4 gives
\[
L_1=I,\qquad L_2=2E-(d+1)I-B.
\tag{1}
\]
Every edge incident with an interior vertex has interior carrier. Its simplicial link has nonzero top reduced homology in dimension \(d-1\) by local homology at that vertex in the ball; this requires at least \(d+1\) link vertices. Thus \(2E\ge(d+1)I\), without any quasi-geometricity.

Moreover, if \(v\) has carrier a facet \(F\) of \(C\), every noninterior edge through \(v\) has carrier \(F\) by the containment of carriers. If none of its edges were interior, choose any \(d\)-cell through \(v\) (purity). All its edges at \(v\) would have carrier \(F\), contrary to local quasi-geometricity, which forbids all the incident edge carriers of a cell at a vertex from lying in an original face of smaller dimension. Therefore \(2E\ge(d+1)I+B\), proving \(L_2\ge0\). Since \(L_0=L_{d+1}=0\) and \(L_j=L_{d+1-j}\), this settles all local long coefficients for \(d\le4\), also using the already-known \(d\le1\) formulas.

A flag simplicial complex with nonzero reduced \(k\)-homology has at least \(2(k+1)\) vertices. To see it, take an induced subcomplex minimal by vertices with this nonzero homology, and a vertex \(v\) of it. Its deletion has zero \(k\)-homology, so the Mayer–Vietoris sequence for deletion and star forces nonzero reduced \((k-1)\)-homology in its link. Use induction (two vertices when \(k=0\)). There is at least one vertex not adjacent to \(v\), since otherwise flagness makes the entire induced subcomplex a cone. Thus there are the at least \(2k\) link vertices, \(v\) and this nonneighbor. When interior links are flag, replace \(d+1\) by \(2d\) in the preceding edge count, obtaining \(L_2\ge(d-1)L_1\) under local quasi-geometricity. In dimensions \(2,3,4\) this condition with symmetry and the terminal zero entries proves unimodality (dimension \(1\) is immediate).

## 2. Arbitrary subdivisions through dimension three

Let \(K'\) subdivide a pure Buchsbaum cubical complex \(K\). For each original face \(F\) let \(I_F\) count vertices whose carrier is \(F\). In the locality formula (Athanasiadis Theorem 6.6),
\[
H_{K'}(x)-H_K(x)=\sum_{\dim F\ge1} L_F(K'_F,x)\,h(\operatorname{lk}_K F,x),
\tag{2}
\]
all simplicial link coefficients are nonnegative since links of positive-dimensional faces are Cohen–Macaulay (the hypothesis in his Corollary 4.6). For \(\dim K\le2\) every summand is already nonnegative by Example 6.4.

Now let \(\dim K=3\). For each 3-cube \(F\) the only potentially negative local coefficient is \(L_2(F)\), and (1) without quasi-geometricity gives
\[
L_2(F)\ge-\sum_{G\text{ a ridge of }F} I_G .
\]
A 2-face \(G\) has \(L_G(x)=I_G(x+x^2)\); its link is a 0-dimensional complex with \(t_G\) vertices, one for each incident 3-cube, hence \(h=1+(t_G-1)x\). Its contribution in degree two of (2) is exactly \(t_G I_G\), which cancels all negative allowances for this ridge over the incident cubes. The edge-face summands are nonnegative. Every other coefficient in (2) is already a sum of nonnegative quantities, since the only possible negative coefficient of a top cube is multiplied by \(h(\{\varnothing\},x)=1\). This proves long monotonicity. The Euler term and \(h_0\) are invariant under subdivision, so \(S_{K'}-S_K=(1+x)(H_{K'}-H_K)/x\) proves short monotonicity.

Finally for a locally quasi-geometric subdivision in Athanasiadis's sense, every restriction \(K'_F\) is locally quasi-geometric. The first result and (2) prove all-entry monotonicity when \(\dim K\le4\). In arbitrary dimension \(D\ge2\), only \(L_1,L_2\) can enter degrees \(1,2\) of (2); since the link polynomial has degree at most \(D-\dim F\), only \(L_{\dim F},L_{\dim F-1}\) can enter degrees \(D-1,D\). These are the same nonnegative coefficients by symmetry (with \(L_0=0\)).