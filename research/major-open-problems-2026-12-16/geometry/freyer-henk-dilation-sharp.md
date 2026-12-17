# The sharp lattice-point dilation constant is \((2m)^n-2^n+1\)

17 December 2026. Standalone replacement for the earlier counterexample note. For a bounded set \(K\subset\mathbb R^n\) write \(G(K)=|K\cap\mathbb Z^n|\).

**Theorem.** For each pair of integers \(n\ge1\), \(m\ge2\),
\[
\max_{K}\frac{G(mK)}{G(K)}=(2m)^n-2^n+1 ,
\]
where the maximum is over all compact, full-dimensional origin-symmetric convex bodies \(K\subset\mathbb R^n\). Equality is attained with \(G(K)=1\). In particular the proposed Freyer–Henk constant \((2m-1)^n\) is too small for every \(n\ge2,m\ge2\), while it is correct in dimension one. The case \(m=1\) is tautologically one.

## 1. Upper bound

Put \(N=G(K)\), a positive odd integer by origin symmetry. Partition \(mK\cap\mathbb Z^n\) by residue classes modulo \(2m\mathbb Z^n\). For any class \(S\), the set \((S-S)/(2m)\) lies in \(K\cap\mathbb Z^n\), because \(K=-K\) and \(K\) is convex. For nonempty \(S\) of cardinality \(r\), there are at least \(2r-1\) distinct differences in \(S-S\): choose a linear functional taking distinct values on \(S\), subtract its minimizing point from every point, and also take the negatives. Thus \(r\le(N+1)/2\). This is exactly the coset argument of [Freyer–Henk, Lemma 3.3, bound (3.3)](https://link.springer.com/content/pdf/10.1007/s00454-021-00310-7.pdf#page=10). If \(N\ge3\), it gives
\[
\frac{G(mK)}{G(K)}\le \frac{(2m)^n}{2}\left(1+\frac1N\right)
\le\frac23(2m)^n < (2m)^n-2^n+1 .
\]
The last inequality is immediate from \(m^n\ge4\) except for \(n=1,m=2\), where it is \(8/3<3\).

If \(N=1\), each class has at most one point. The \(2^n-1\) nonzero classes of order two have no point: any point in such a class is \(x\in m\mathbb Z^n\setminus\{0\}\), so \(x/m\) would be a nonzero lattice point of \(K\). Hence \(G(mK)\le(2m)^n-2^n+1\).

## 2. Exact saturation: shortest representatives in generic Voronoi cells

Choose a positive definite real quadratic form \(Q\) on \(\mathbb R^n\) such that \(Q(x)=Q(y)\) for lattice vectors only when \(y=\pm x\). Such forms exist in the positive definite cone: for each \(x,y\in\mathbb Z^n\) with \(y\ne\pm x\), the equation on the matrix of \(Q\) is a proper hyperplane since \(xx^{\mathsf T}\ne yy^{\mathsf T}\); avoid their countable union. Let \(V\) be the origin Voronoi cell of \(\mathbb Z^n\) for this quadratic norm,
\[
V=\{z:Q(z)\le Q(z-v)\text{ for every }v\in\mathbb Z^n\}.
\]
It is an origin-symmetric convex body. Indeed this is an intersection of half-spaces invariant under \(z\mapsto-z\), containing a neighborhood of zero by lattice discreteness, and bounded by the inequalities for \(v=\pm e_j\), which bound all coordinates of the vector representing \(Q(z,\cdot)\). Its interior is described by strict inequalities for every \(v\ne0\): in each bounded neighborhood all but finitely many inequalities are already strict by the triangle inequality for the \(Q\)-norm, and equality in any nontrivial half-space excludes interiority.

Fix an integer \(k\ge2\). A lattice point \(x\) lies in \(\operatorname{int}(kV)\) if and only if \(Q(x)<Q(x-kv)\) for all nonzero \(v\in\mathbb Z^n\), equivalently if it is the unique shortest representative of its class modulo \(k\mathbb Z^n\). A shortest representative in each class exists by positive definiteness. In a class not fixed by \(x\mapsto-x\), genericity excludes all ties. In a nonzero class fixed by negation, every shortest representative is tied with its distinct negative. In the zero class the unique shortest point is zero. Therefore
\[
|\operatorname{int}(kV)\cap\mathbb Z^n|
=\begin{cases}
k^n,&k\text{ odd},\\
k^n-2^n+1,&k\text{ even}.
\end{cases}
\]
In particular the interiors of \(2V\) and \(2mV\) have respectively one and \((2m)^n-2^n+1\) lattice points. Take \(K=2(1-\epsilon)V\) with \(\epsilon>0\) sufficiently small. This is compact and full-dimensional, and \(K\subset\operatorname{int}(2V)\). The finitely many lattice points of \(\operatorname{int}(2mV)\) all stay in \(mK\) when \(\epsilon\) is small, because the dilates with factor \(1-\epsilon\) exhaust the interior as \(\epsilon\downarrow0\). Also \(mK\subset\operatorname{int}(2mV)\). Thus \(G(K)=1\) and \(G(mK)=(2m)^n-2^n+1\), as claimed.

For \(n=m=2\), the formula gives 13 instead of 9. A particularly elementary smooth witness is \(x^2+xy+y^2\le81/100\), whose double contains the origin and six points each of quadratic values 1 and 3. For general \(n,m\ge2\), the difference \((2m)^n-(2m-1)^n\) is at least \((2m)^{n-1}\ge 2^n\), proving strict failure of the proposed bound throughout this range.

## 3. Exact target and prior

The conjecture is the sentence immediately after Lemma 5.1 of [Freyer and Henk, *Bounds on the Lattice Point Enumerator via Slices and Projections*, DCG 67 (2022), printed p. 915](https://link.springer.com/content/pdf/10.1007/s00454-021-00310-7.pdf#page=21), also in [arXiv:2004.14097, Section 5](https://arxiv.org/pdf/2004.14097#page=19). The bound \((2m-1)^n\) is their sharp theorem on unconditional convex bodies, and the authors ask for the same constant for arbitrary symmetric convex bodies, without any lattice-vertex hypothesis. The result above gives the exact constant for this larger class. It does not address their different translation conjecture for lattice polytopes or the discrete Meyer section inequality. The identity \(\operatorname{int}(2V)\cap\mathbb Z^n=\{0\}\) for a Voronoi cell is itself standard, and is recalled, for example, in [Codenotti–Freyer, *Lattice reduced and complete convex bodies*, proof of Proposition 3.11](https://doi.org/10.1112/jlms.12982). It is not a novelty claim. Targeted searches for the exact conjecture, the sharp formula and generic Voronoi proof, and any correction or previous counterexample found no matching result. This is a priority screen, not a certification.
