# Both comparisons in Böröczky–Fodor–Hug Conjecture 1.6 fail near \(p=1\)

Research note, 19 December 2026. This is a counterexample to the literal statement of [Böröczky–Fodor–Hug, Conjecture 1.6, arXiv v1/v2 (2016), PDF p. 7](https://arxiv.org/pdf/1608.07084v2#page=7), preserved in the [author's copy of the Trans. AMS 371 (2019), 505–548 article, pp. 7–8](https://publicatio.bibl.u-szeged.hu/18285/1/reversestabsym-SZTE-publicatio.pdf#page=8), [DOI](https://doi.org/10.1090/tran/7299). The statement says that for a centered isotropic \(\mu\) on \(S^{d-1}\), \(1\le p<\infty\), and the regular-simplex isotropic measure \(\nu\),
\[
 |Z_p(\mu)|\ge |Z_p(\nu)|,\qquad |Z_p(\mu)^\circ|\le |Z_p(\nu)^\circ|.
\]
Centering is exactly \(\int u\,d\mu=0\) and imposes no prohibition on antipodal support. The definition in both versions is \(h_{Z_p(\mu)}(x)^p=2\int (x\cdot u)_+^p\,d\mu(u)\); below use \(\mathsf Z_p=2^{-1/p}Z_p\), which leaves the volume ratios and comparison signs unchanged.

**Claim.** In every \(d\ge2\) both inequalities are strictly reversed by the orthogonal-cross measure at \(p=1\). They persist for an interval \(1<p<1+\epsilon_d\), and with a centered isotropic non-even measure, which can have a smooth everywhere positive density. No claim is made for all interior \(p\). The endpoint logical obstruction is already an immediate consequence of the same article's Theorem B and its classical antecedents, as explained below; the direct computations fix the ratios and make the counterexamples clear.

## 1. The endpoint and its earlier implication

For every centered \(\mu\), \(2\int(x\cdot u)_+\,d\mu=\int |x\cdot u|\,d\mu\) by the zero first moment. Thus \(Z_1(\mu)\) is the absolute-value zonoid of the even isotropic measure \((\mu+(-I)_*\mu)/2\). The paper's own [Theorem B](https://publicatio.bibl.u-szeged.hu/18285/1/reversestabsym-SZTE-publicatio.pdf#page=6), crediting Ball, Barthe and Lutwak–Yang–Zhang, minimizes the first volume and maximizes the second at the orthogonal cross, strictly except for cross measures at \(p=1\). The evenization of a regular-simplex measure in \(d\ge2\) is not a cross: it has \(2d+2\) atoms. This already forces the two strict reversals. In fact equality in this true endpoint comparison for centered \(\mu\) implies that \(\mu\) itself is a cross, since its evenization is supported on \(d\) independent antipodal axes and centering then balances the two weights on each axis. A focused search found no separate correction to the literal Conjecture 1.6; this is not an exhaustive priority claim.

For a concrete planar check, the measure \(\sigma=\tfrac12\sum_{j=1}^d(\delta_{e_j}+\delta_{-e_j})\) is centered isotropic and \(\mathsf Z_1(\sigma)=[-1/2,1/2]^d\). In \(d=2\) its area is \(1\) and its polar area is \(8\). The equilateral direction measure has weight \(2/3\) per unit vertex, so its body is the regular hexagon of circumradius \(2/3\), from the three generating segments and the vanishing sum of their direction vectors. Its area is \(2\sqrt3/3>1\), whereas its polar has circumradius \(\sqrt3\) and area \(9\sqrt3/2<8\). These are the normalized \(\mathsf Z_1\) values.

## 2. Exact endpoint ratios in every dimension

Let \(u_1,\ldots,u_{d+1}\) be the regular simplex directions, with \(u_i\cdot u_j=-1/d\) for distinct indices. The measure \(\nu\) has weights \(d/(d+1)\), is centered, and is isotropic. Its \(\mathsf Z_1\) is the Minkowski sum of the segments from \(0\) to \(d u_i/(d+1)\). Each \(d\)-column determinant of the direction matrix has modulus \((d+1)^{(d-1)/2}/d^{d/2}\) by its Gram matrix. Thus by the zonotope determinant formula,
\[
 \frac{|\mathsf Z_1(\nu)|}{|\mathsf Z_1(\sigma)|}
 =\frac{d^{d/2}}{(d+1)^{(d-1)/2}}>1.
\]
For \(d=2\) this is direct, and for \(d\ge3\), \((1+1/d)^{d-1}<e<d\).

The map \(x\mapsto(x\cdot u_i)_{i=1}^{d+1}\) is \(\sqrt{(d+1)/d}\) times an isometry onto \(H=\{\sum y_i=0\}\). The polar condition there is \(\sum |y_i|\le2(d+1)/d\). To see the diagonal section volume directly, set \(m=d+1\). On an orthant with \(k\) positive coordinates, the positive and negative sums both equal \(t\in[0,1/2]\) in \(H\cap B_1^m\). Coarea for \(\sum y_i\) produces a factor \(\sqrt m\); integration over the two positive simplices gives \(\sqrt m\int_0^{1/2} t^{m-2}dt/[(k-1)!(m-k-1)!]\). Sum over the \(\binom m k\) sign sets and use Vandermonde to get section volume \(\sqrt m\binom{2d}{d}/(2^d d!)\). Since \(|\mathsf Z_1(\sigma)^\circ|=4^d/d!\), the exact ratio is
\[
 R_d=\frac{|\mathsf Z_1(\nu)^\circ|}{|\mathsf Z_1(\sigma)^\circ|}
 =\sqrt{d+1}\left(\frac{d+1}{d}\right)^{d/2}\frac{\binom{2d}{d}}{4^d}<1
 \qquad(d\ge2).
\]
Here is a direct check of the strict inequality. \(R_1=1\), and putting \(x=1/(d+1)\le1/2\) one has
\[
 \log\!\left(\frac{R_{d+1}}{R_d}\right)^2
 =2\log(1-x/2)+\frac1x\log(1-x^2)+\log\frac{1+x}{1-x}.
\]
The sum of the last two terms is \(x+\sum_{k\ge2}x^{2k-1}/(k(2k-1))\le x+x^3/(6(1-x^2))\). The first term is at most \(-x-x^2/4\). The sum is negative on \(0<x\le1/2\). Alternatively the endpoint ratios are strictly ordered by Theorem B, independently of their evaluation.

## 3. Strict failure for interior \(p\) and non-even smooth measures

The support functions for \(\sigma\) and \(\nu\) depend uniformly continuously on \(p\) near 1 on the Euclidean sphere, by joint continuity on compact sets. They are bounded away from zero there at \(p=1\), and hence nearby, so the bodies and their polars converge in Hausdorff distance as \(p\downarrow1\) and the volume comparisons remain strict. Centering and isotropy are preserved by the mixing \(\sigma_\epsilon=(1-\epsilon)\sigma+\epsilon\nu\); this is non-even for every \(\epsilon>0\) because its odd part is the nonzero odd part of \(\epsilon\nu\). Uniform support convergence as \(\epsilon\downarrow0\) again preserves the two strict comparisons for sufficiently small \(\epsilon\), even on a sufficiently small dimension-dependent closed interval starting at \(p=1\).

If desired, convolve the measure with a smooth approximate identity of rotations and add a small uniform spherical component of total mass adjusted to \(d\). All rotations preserve the zero mean and identity covariance, so this gives a centered isotropic measure with smooth strictly positive density. It can remain non-even since the starting odd part is nonzero and small regularizations converge weakly. The joint support-function convergence is uniform on the sphere and on bounded \(p\)-intervals, by equicontinuity and the fixed total mass. The strict reversal therefore survives. This deals even with the narrower interpretation of “non-symmetric” as excluding even measures.
