# The square is the only universally Tverberg edge power

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

For a finite even set \(X\) of distinct Euclidean points and \(p>0\), let a \(p\)-optimal matching mean a perfect matching maximizing \(\sum_{ab}\lVert a-b\rVert^p\). Its balls remain the usual Euclidean balls with diameters \([a,b]\), independently of \(p\).

**Theorem.** The only exponent \(p>0\) for which every \(p\)-optimal matching of every even set in every Euclidean dimension has intersecting closed diametral balls is \(p=2\). In fact, the squared optimum has an open common intersection for distinct points. For \(p>2\) a unique counterexample already occurs on four planar points. For \(0<p<2\), a unique counterexample occurs on \(2m\) points in \(\mathbb R^m\) for every integer \(m\ge3\) such that
\[
 \left(\frac{2m}{m-1}\right)^{p/2}<2.
\]
In particular, the \(p=1\) negative side already occurs in dimension \(3\). The displayed condition is sufficient, not claimed to be the exact threshold at a fixed dimension.

The positive squared case is prior: the uncolored open result follows from [Pirahmad–Polyanskii–Vasilevskii, §6 and Remark 16](https://arxiv.org/html/2108.09795v3#S7), and the closed result also follows directly from their red–blue proof by coloring one endpoint of each uncolored optimum edge red and its mate blue. We include a two-swap proof for completeness. The [companion six-point theorem](tverberg-max-sum-matching-counterexamples.md) gives an explicit rational \(p=1\) counterexample and the negative quantitative planar assertion for ordinary lengths. The present distinction is the uniqueness of the successful exponent across all dimensions; focused searches located the squared positive results but not this power classification.

## 1. Squared length: a two-swap proof of the known positive case

For a square-optimal matching \(\{a_i b_i\}\), write \(m_i=(a_i+b_i)/2\), \(v_i=(a_i-b_i)/2\), and minimize the function
\[
G(x)=\max_i\big((x-a_i)\cdot(x-b_i)\big)
=\lVert x\rVert^2+\max_i\big(-2m_i\cdot x+a_i\cdot b_i\big).
\]
It is coercive, convex, and attains its minimum. Translate that minimizer to the origin and suppose that the minimum is \(g\ge0\). For the active indices \(i\), \(|m_i|^2-|v_i|^2=g\), so \(m_i\ne0\) since the vertices are distinct. The convex hull of the active \(m_i\)'s contains the origin: otherwise strict separation gives a short movement from the origin decreasing all active terms and by continuity keeping every inactive term below \(g\). Expanding the square of a convex combination giving zero shows that some two active midpoints satisfy \(m_i\cdot m_j<0\).

Replacing the two corresponding edges by \(a_i a_j,b_i b_j\), or by \(a_i b_j,b_i a_j\), gives two allowed alternative matchings. The mean of the two replacement squared costs is
\[
 2|m_i-m_j|^2+2(|v_i|^2+|v_j|^2).
\]
Subtracting the old squared cost \(4(|v_i|^2+|v_j|^2)\) gives
\(4g-4m_i\cdot m_j>0\). Hence at least one swap improves a square-optimal matching, impossible. Therefore \(g<0\), which is exactly a common point strictly inside all diametral balls.

## 2. Powers above two: a four-point counterexample

Take \(a=(-1,0)\), \(b=(1,0)\), \(c=(0,1+t)\), and \(d=(0,1+2t)\). For \(t>0\) the discs of \(ab\) and \(cd\) are disjoint: their intersecting-line obstruction is already that \(B(a,b)\) is below or on \(y=1\) while \(B(c,d)\) is above or on \(y=1+t\). At \(t=0\) the proposed matching has cost \(2^p\) and each of the two other matchings has cost \(2(\sqrt2)^p\). Because \(p>2\) the first is strictly greater. By continuity this persists for small positive \(t\), when all four points are distinct. The proposed matching is therefore the unique optimum.

## 3. Powers below two: the simplex and strict rearrangement

Take \(m\) as in the theorem and start with the \(m\) vertices \(u_i\) of a regular centered unit simplex, in the hyperplane \(\sum_i x_i=0\) of \(\mathbb R^m\). Distinct vertices have squared separation \(2m/(m-1)\). Hence their \(p\)-edge weight is less than \(2\). Apply a small invertible linear map to the simplex, obtaining \(a_i\) with distinct norms, still of sum zero and still satisfying all strict inequalities
\[
 \lVert a_i-a_j\rVert^p<\lVert a_i\rVert^p+\lVert a_j\rVert^p
 \qquad(i\ne j).
\]
For example start with \(u_i=\sqrt{m/(m-1)}(e_i-\mathbf1/m)\) and scale coordinate \(j\) by \(\sqrt{1+t j}\). The squared norms are distinct for \(t>0\), since their derivatives in \(t\) differ by \(\frac{m}{m-1}(1-2/m)(i-j)\) for different indices. Let \(e\) be a unit vector orthogonal to the resulting \((m-1)\)-dimensional simplex span.

Add \(m\) labeled inner points initially at the origin. Every all-cross matching (only outer–inner edges) has weight \(\sum_i\lVert a_i\rVert^p\); every noncross matching uses at least one outer–outer edge and the same number of inner–inner edges. Its weight is strictly smaller, by the inequalities above and the zero lengths of inner–inner edges. Since there are finitely many labeled matchings, this strict separation of the two classes persists when the inner points are moved a sufficiently small distance. Set them to \(b_i=z_i e\) where the \(z_i\) have sum zero and pairwise distinct nonzero absolute values; such heights can be arbitrarily small, e.g. rescale \(1,2,\ldots,m-1,-m(m-1)/2\).

For this nonzero baseline, the all-cross costs have the form \((x_i+y_j)^{p/2}\) with \(x_i=\lVert a_i\rVert^2\) distinct and \(y_j=z_j^2\) distinct. The mixed \(x,y\) derivative is strictly negative. For \(x_i<x_j\) and \(y_k<y_l\), integrating this derivative over the rectangle shows strictly higher cost for \(i\leftrightarrow l,j\leftrightarrow k\) than \(i\leftrightarrow k,j\leftrightarrow l\). Thus all-cross optimality uniquely pairs the two lists in opposite order. Relabel the heights so the unique matching is \(\{a_i b_i\}\).

Finally replace every \(b_i\) by \(b_i+\varepsilon a_i\) for sufficiently small \(\varepsilon>0\). The points are still distinct and this perturbation preserves the unique optimum by its strict finite gap. The outer and inner sums both remain zero, but each matched dot product is now \(\varepsilon\lVert a_i\rVert^2>0\). Therefore for every test point \(x\) the sum of the \(m\) diametral-ball tests is
\[
 \sum_i(x-a_i)\cdot(x-b_i)
 =m\lVert x\rVert^2+\varepsilon\sum_i\lVert a_i\rVert^2>0,
\]
where \(b_i\) denotes the perturbed inner point. Hence the closed diametral balls have no common point. For every \(p<2\) an integer \(m\) meeting the displayed condition exists because its left side tends to \(2^{p/2}<2\).
