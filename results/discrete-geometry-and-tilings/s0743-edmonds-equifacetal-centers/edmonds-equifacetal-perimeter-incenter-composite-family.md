# Near-regular counterexamples to the perimeter-and-incenter criterion

Edmonds [*The center conjecture for equifacetal simplices*, Adv. Geom. 9 (2009), §5.1, printed p. 569](https://doi.org/10.1515/advgeom.2009.027), Version 3, asks whether a vertex-uniform simplex whose incenter is its centroid must be equifacetal. Vertex-uniform means all vertices have the same multiset of incident edge lengths. There are counterexamples arbitrarily close to a regular simplex in every dimension \(tm-1\) with integers \(t,m\ge3\). Their squared distances can be rational. This is a family companion to the smallest counterexample in dimension seven, not a claim about the abstract finite-center conjecture (Version 2).

## 1. Ordered cyclic blocks

Take \(N=tm\) vertices \((i,x)\) for \(1\le i\le t,\ x\in\mathbb Z/m\), and choose any injective \(w:\mathbb Z/m\to\{1,\dots,m\}\). Prescribe a symmetric hollow squared-distance matrix \(D\): all off-diagonal distances squared inside a block are \(1\), and for \(i<j\) set
\[
 D_{(i,x),(j,y)}=1+\epsilon w(y-x).
 \tag{1}
\]
Here \(\epsilon>0\) is small, say \(0<\epsilon<1/(4Nm)\). Indeed, with \(P=I-\mathbf1\mathbf1^\top/N\), the centered Gram matrix \(G=-PDP/2\) differs from \(P/2\) by operator norm less than \(1/8\), using the maximum row sum of the absolute perturbation of \(D\). Therefore \(G\) is positive definite on \(\mathbf1^\perp\), has kernel exactly the constants, and has a real centered realization by \(N\) affinely independent vertices in \(\mathbb R^{N-1}\). Double centering recovers the given squared distances via \(G_{uu}+G_{vv}-2G_{uv}=D_{uv}\). The Gram matrix tends to the regular squared-distance Gram matrix as \(\epsilon\to0\). Every vertex sees the internal squared length \(1\) exactly \(m-1\) times and every cross color \(1+\epsilon w(z)\) exactly \(t-1\) times, since each other block supplies every displacement exactly once (in either orientation). Hence the simplex is vertex-uniform. Taking rational \(\epsilon\) makes all squared distances rational.

## 2. Why its incenter is its centroid

Complexify the label space and decompose it by the \(m\) characters of the cyclic translation acting simultaneously in all blocks. For each character \(\chi\) the block-index space has dimension \(t\), with basis the vectors \(\chi(x)/\sqrt m\) supported on each individual block. For \(\chi\ne1\), the centering projection is the identity and the Gram block \(G_\chi\) has diagonal \(1/2\), all strictly upper entries
\[
 z_\chi=-\frac{\epsilon}2\sum_{s\in\mathbb Z/m} w(s)\chi(s)
\]
and all strictly lower entries \(\overline{z_\chi}\). This follows directly from insertion of \(y=x+s\) into (1); for the lower entries the substitution has the opposite sign. The within-block \(J-I\) is \(-I\) on a nontrivial character. The displayed matrix is positive definite by §1. Deleting one row and its corresponding column gives exactly the same ordered matrix for any deletion, since surviving indices retain their order. Thus every diagonal entry of \(G_\chi^{-1}\) is the same by the cofactor formula.

Let \(W=\sum_s w(s)\). The trivial character gives the \(t\times t\) matrix of \(D\) with diagonal \(m-1\) and off-diagonal \(m+\epsilon W\). Thus the Gram block is
\[
 G_1=\frac{1+\epsilon W}{2}\left(I_t-\frac{\mathbf1\mathbf1^\top}{t}\right);
\]
its Moore–Penrose inverse is the reciprocal scalar times the same projection, again with constant diagonal. Transforming back to vertices, \(G^+_{(i,x),(i,x)}=\frac1m\sum_\chi (G_\chi^+)_{ii}\), because the character basis has uniformly squared modulus \(1/m\). Hence \(G^+\) has constant diagonal. If \(V\) denotes the matrix of centered vertex columns, the barycentric coordinate of a point \(z\) at vertex \(v\) is \(1/N+\langle VG^+e_v,z\rangle\), as follows by evaluating at every vertex using \(GG^+=P\). Its gradient has squared norm \(G^+_{vv}\). The origin is interior and has equal distance to all supporting facet hyperplanes, proving that the incenter is the centroid. Equivalently the minimum over facet distances is maximized at the origin, since the barycentric coordinates sum to one and their gradients have equal lengths.

## 3. All orders of blocks are rigid up to reversal

The squared length \(1\) occurs exactly on interior edges of individual blocks. Any isometry therefore permutes the recognizable cliques whole, say by a block permutation \(\sigma\), with maps \(f_i:\mathbb Z/m\to\mathbb Z/m\) into the coordinate label of the new block \(\sigma(i)\). For each \(i<j\) the distinct cross colors force, for all \(x,y\),
\[
 f_j(y)-f_i(x) = s_{ij}(y-x),\qquad
 s_{ij}=\begin{cases}+1&\sigma(i)<\sigma(j),\\-1&\sigma(i)>\sigma(j).\end{cases}
 \tag{2}
\]
Indeed the difference in (1) is measured from the smaller to the larger block before and after applying the isometry. Taking \(x=y=0\) shows all offsets are the same. Taking each variable separately zero shows both maps in every pair are affine of slope \(s_{ij}\) modulo \(m\). Because \(+1\) and \(-1\) are distinct for \(m\ge3\), all incident pairs to any block must give the same slope; the complete graph of block pairs forces one common sign. Thus \(\sigma\) is order-preserving or order-reversing. This group is not transitive on the \(t\ge3\) blocks, since the extremes cannot be sent to an interior block. The full vertex action cannot be transitive either. Equifacetal simplices are vertex-transitive by Edmonds [*The geometry of an equifacetal simplex*, Thm. 3.3](https://arxiv.org/abs/math/0408132), so these simplices are not equifacetal.