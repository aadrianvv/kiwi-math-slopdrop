# The maximal pair intersection density of Poisson flats of codimension two

Research manuscript; independently checked, not peer reviewed. This treats the codimension-two part of the old direction-optimization problem, not the general nondivisible-codimension problem. The latter was studied by Mecke and Thomas, *Comm. Statist. Stochastic Models* 2 (1986), 273–280, and [Mecke, *Math. Nachr.* 151 (1991), 69–74](https://doi.org/10.1002/mana.19911510106). [Spodarev, *Math. Nachr.* 251 (2003), 88–100, §3.2, author PDF pp. 5–6](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.110/mitarbeiter/spodarev/publications/neighb.pdf#page=5) explicitly identifies the **nondivisible** case as open, and states that for codimension two and even ambient dimension Keutel's Jena thesis (1991/1992) already gave the value but not the complete class of extremizers. [Mecke (1988)](https://doi.org/10.1111/j.1365-2818.1988.tb04681.x) fully treats \(d=4\). [Schneider–Weil (2008), p. 163, Note 3](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=171) states the general maximization in the Grassmannian form used here. Focused searches found no subsequent resolution for odd ambient dimension in codimension two. The five-plane configuration used below belongs to the known equi-isoclinic frame family (see [Et-Taoui (2006)](https://doi.org/10.1016/S0019-3577(06)80016-9) and [Fickus–Iverson–Jasper–Mixon (2024)](https://arxiv.org/abs/2212.12617)); novelty is not claimed for its existence. We give simple coordinates for this application.

**Theorem.** For every \(d\ge4\), the maximum second intersection density of a stationary Poisson process of \((d-2)\)-dimensional affine flats in \(\mathbb R^d\), at intensity \(\gamma>0\), is
\[
             \frac{\gamma^2}{2}\left(1-\frac2d\right).                         \tag{1}
\]
A direction law achieves (1) if and only if its law \(\nu\) of normal two-planes satisfies
\[
          \int P_U\,d\nu(U)=\frac2d I_d
          \quad\text{and every two planes in \(\operatorname{supp}\nu\)
          have equal principal angles}.                                      \tag{2}
\]
Thus (2) is an exact geometric criterion for all maximizers, allowing arbitrary Borel laws, not an enumeration modulo rotations. Among the finitely supported maximizing laws the minimum support size is \(d/2\) for even \(d\), attained only by the equally weighted members of an orthogonal two-plane decomposition, and \((d+5)/2\) for odd \(d\). In particular the value and attainment in every odd dimension \(d\ge5\) are included.

## 1. Intensity and the deterministic inequality

Use the usual intensity normalization: the intensity measure on \(E+a\), \(E\in G(d,d-2)\), \(a\in E^\perp\), is \(\gamma\,dQ(E)\,da\), where \(Q\) is a probability and \(da\) is ordinary two-dimensional volume on \(E^\perp\). The intersection process counts unordered pairs in general relative position. Its intensity is the mean total \((d-4)\)-dimensional volume of their intersections in a unit \(d\)-volume observation window, with points counted when \(d=4\).

For normal planes \(U,V\), let \(s_1,s_2\in[0,1]\) be the singular values of the matrix of inner products between orthonormal bases in them, namely the cosines of their two principal angles. Write \(J(U,V)=\sqrt{(1-s_1^2)(1-s_2^2)}\). If \(U\cap V=\{0\}\), the linear map \(z\mapsto(P_U z,P_Vz)\) from \(U+V\) to \(U\times V\) has absolute determinant \(J(U,V)\), by the Gram determinant of the four basis vectors. For translations \(a,b\) the intersection of the associated flats is \(z+(U+V)^\perp\), where \((P_Uz,P_Vz)=(a,b)\). Thus integrating its \((d-4)\)-volume inside a window \(W\) against \(da\,db\) gives \(J(U,V)|W|\), by Fubini in these orthogonal coordinates. For nontrivial \(U\cap V\), compatible translations instead form a proper linear subspace, a null set, and \(J(U,V)=0\) agrees. The Poisson factorial moment formula for unordered pairs now gives the intensity as
\[
          \frac{\gamma^2}{2}\iint J(U,V)\,d\nu(U)\,d\nu(V);                    \tag{3}
\]
this is also [Schneider–Weil, Theorem 4.4.9, PDF p. 144](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=144).

Pointwise arithmetic–geometric mean gives
\[
 J(U,V)\le 1-\tfrac12(s_1^2+s_2^2)=1-\tfrac12\operatorname{tr}(P_U P_V).
\]
Its equality condition is \(s_1=s_2\), including the cases \(U=V\) or \(U\perp V\). For \(A=\int P_U\,d\nu(U)\) one has \(\operatorname{tr} A=2\) and \(\operatorname{tr}(A^2)\ge4/d\), with equality only at \(A=2I_d/d\). Integrating the pointwise inequality proves the upper bound in (1). When it is achieved the continuous nonnegative pointwise gap vanishes on the whole product of the closed support with itself: otherwise an open product neighborhood where the gap is positive has positive \(\nu\otimes\nu\)-mass. This establishes exactly (2), and also shows sufficiency.

## 2. Attainment in all dimensions

For even \(d\) choose uniformly among \(d/2\) mutually orthogonal two-planes. To deal with odd \(d\) it suffices to construct the required law in dimension five. Put
\[
 \mathcal V=\left\{x\in\mathbb R^{\binom52}:\ \sum_{j\ne i}x_{\{i,j\}}=0
                       \text{ for every }i=1,\ldots,5\right\},
\]
with its ordinary Euclidean inner product. The five constraints are independent, since a linear relation on them would have coefficients \(c_i\) with \(c_i+c_j=0\) on every edge, forcing zero using a triangle. Thus \(\dim\mathcal V=5\). For each \(i\) let \(U_i\subset\mathcal V\) consist of vectors supported on the edges of the complete graph on the other four vertices. The constraints on that complete graph assign the same value to opposite edges, with the three opposite-pair values summing to zero: these conditions give a two-dimensional solution space, equal to the full solution space by independence of its four constraints. Thus \(U_i\) is a two-plane.

For \(i\ne j\), the common support of the two edge sets is the triangle on the other three vertices. Restriction to its three edge values from either \(U_i\) or \(U_j\) is a scaled isometry onto the same mean-zero plane in \(\mathbb R^3\), since that triangle contains exactly one edge from each opposite pair and the original squared norm is twice its restricted squared norm. Moreover the cross inner product between \(U_i\) and \(U_j\) is their restricted inner product. This makes both principal cosines \(1/2\). For \(M=\sum_{i=1}^5 P_{U_i}\), therefore,
\[
 \operatorname{tr}M=10,\qquad
 \operatorname{tr}(M^2)=5\cdot2+5\cdot4\cdot(1/4+1/4)=20.
\]
Equality in the trace square bound in dimension five gives \(M=2 I_{\mathcal V}\), so the equally weighted law on the \(U_i\)'s satisfies (2).

If \(d=5+2m\), decompose the ambient space orthogonally into \(\mathcal V\) and \(m\) two-dimensional blocks. Give the five-plane law total mass \(5/d\), and each of the other blocks mass \(2/d\). Cross-block angles are both \(\pi/2\), and the projector mean on each block is \(2/d\) times its identity. This proves attainment in every odd \(d\ge5\).

## 3. Sharp minimum size of a finite extremal support

Suppose \(N\) distinct normal planes \(U_i\) have weights \(p_i>0\) in an extremizer, and take isometric inclusions \(F_i:\mathbb R^2\to U_i\). Put \(a_i=dp_i/2\). The matrix \(F=[\sqrt{a_1}F_1\ \cdots\ \sqrt{a_N}F_N]\) satisfies \(FF^T=I_d\). Hence its Gram matrix \(G=F^TF\) is an orthogonal projection of rank \(d\) on \(\mathbb R^{2N}\), with diagonal blocks \(a_i I_2\) and off-diagonal blocks scaled orthogonal matrices (also allowing the zero matrix), by (2). In particular \(0<a_i\le1\). If \(d\) is even then \(2N\ge d\); equality \(G=I_d\) forces all \(a_i=1\) and all cross inner products zero. This proves the even statement.

For odd \(d\) the complementary projection \(I_{2N}-G\) has positive odd rank \(q=2N-d\). Write it as \(H^TH\) for a \(q\)-by-\(2N\) matrix \(H\) with orthonormal rows. Each \(q\)-by-\(2\) block \(H_i\) is zero when \(a_i=1\), or is a positive multiple of an isometric inclusion of a two-plane when \(a_i<1\), by its Gram block \((1-a_i)I_2\). The nonzero block images span \(\mathbb R^q\) and are pairwise isoclinic, because each cross Gram block is still scaled orthogonal. This rules out \(q=1\) by rank. If \(q=3\), any two two-planes meet along at least a line and thus have one principal cosine one. Isoclinicity then forces both cosines one and the two planes to coincide, so their images cannot span three dimensions. Consequently \(q\ge5\), i.e. \(N\ge(d+5)/2\). The construction in §2 has exactly that support size and proves sharpness.
