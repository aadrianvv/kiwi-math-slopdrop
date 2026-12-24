# Regular variation differentiates for expected random-hull face numbers

17 December 2026. Research draft, independently proof-checked.

This is a companion to *Sharp eventual monotonicity of every expected face number in polytope sampling*. It treats the positive-power regime for arbitrary sampling laws and, in §3, a piecewise-polynomial density version of the polytope logarithmic regime.

## 1. A normalization theorem for any absolutely continuous sample law

Let \(X_1,X_2,\ldots\) be iid with any probability law on \(\mathbb R^d\) absolutely continuous with respect to volume, and fix \(0\le j\le d-1\). Set \(F(n)=\mathbb E f_j(\operatorname{conv}(X_1,\ldots,X_n))\). Suppose \(F\) is regularly varying with real index \(\alpha\), that is, for every fixed \(x>0\),
\[
 F(\lfloor nx\rfloor)/F(n)\longrightarrow x^\alpha .
 \tag{1}
\]
Then for every fixed integer \(k\ge1\),
\[
 \frac{n^k\Delta^k F(n)}{F(n)}
 \longrightarrow \alpha(\alpha-1)\cdots(\alpha-k+1).
 \tag{2}
\]
In particular if \(\alpha>0\), \(F\) is strictly increasing for all sufficiently large \(n\), and the first increment is asymptotic to \(\alpha F(n)/n\). When \(\alpha=0\), (2) does not imply a sign, which is why the separate logarithmic argument is needed.

Use equation (3) of the companion, whose conic-angle proof requires only absolute continuity. In its notation the product \(\binom n{j+1}\binom{n-j-1}{s}=(n)_{\underline e}/((j+1)!s!)\) is a constant times the degree-\(e\) falling factorial, with \(e=j+1+s\le d\). Thus for complex \(z\) in \(\Re z>d\) we can interpolate by
\[
 \mathcal F(z)=
 \sum_e a_e (z)_{\underline e}\,G_e(z),
 \qquad
 G_e(z)=\int_{[0,1)}(1-v)^{z-e}\,d\mu_e(v),
 \tag{3}
\]
where \(a_e>0\), the measures are positive and finite, and the ordinary real logarithm defines the complex power. Any atom at \(v=1\) contributes zero for integer \(n>d\). Uniform absolute domination on compact subsets (and the same domination for each logarithmic derivative on a slightly smaller compact subset) gives holomorphy. The sample expectation agrees with \(\mathcal F(n)\) for integers \(n>d\). Each \(G_e(t)\) is nonnegative and decreasing for real \(t>d\).

On a fixed compact subset \(D\subset\{\Re z>0\}\), put \(a=\min_{D}\Re z>0\), \(m=\lfloor an\rfloor\). For large \(n\),
\[
 |G_e(nz)|\le G_e(m),\qquad
 |(nz)_{\underline e}|\le C_D(m)_{\underline e}
 \quad(z\in D)
\]
with \(C_D\) chosen uniformly over the finitely many \(e\). Positivity in (3) therefore bounds \(|\mathcal F(nz)|/F(n)\) by \(C_D F(m)/F(n)\), bounded by (1). Here the halfplanes \(\Re z>d/n\) eventually contain any such compact subset.

For real \(x>0\) and \(0<\varepsilon<x\), compare each \(G_e(nx)\) with its values at \(m_\pm=\lfloor n(x\pm\varepsilon)\rfloor\). For large \(n\),
\[
 \left(\min_e\frac{(nx)_{\underline e}}{(m_+)_{\underline e}}\right) F(m_+)
 \ \le\ \mathcal F(nx)\ \le\
 \left(\max_e\frac{(nx)_{\underline e}}{(m_-)_{\underline e}}\right) F(m_-).
\]
After normalization by \(F(n)\), (1) and then \(\varepsilon\downarrow0\) show pointwise convergence to \(x^\alpha\). By Montel on a compact exhaustion, followed by the identity theorem, \(\mathcal F(nz)/F(n)\to z^\alpha\) locally uniformly on \(\Re z>0\), where the branch is positive for positive \(z\). Otherwise a subsequence violating a uniform limit on some compact set would have a locally uniformly convergent further subsequence with exactly this restriction to the real ray. Cauchy's integral formula gives convergence of all fixed derivatives locally uniformly. In particular, uniformly for \(t\in[0,k]\),
\[
 \frac{n^k\mathcal F^{(k)}(n+t)}{F(n)}
 \longrightarrow \alpha(\alpha-1)\cdots(\alpha-k+1).
\]
The \(k\)-fold fundamental theorem of calculus writes \(\Delta^k F(n)\) as the integral of this derivative before normalization at \(t=t_1+\cdots+t_k\), \((t_1,\ldots,t_k)\in[0,1]^k\). This proves (2).

## 2. Applications in convex bodies; exact known scope

For uniformly sampled \(X_i\) in any full-dimensional compact convex body with \(C^2\) boundary and strictly positive Gaussian curvature, the known leading expectation is
\[
 F_j(n)\sim C_{d,j,K}\,n^{(d-1)/(d+1)},\qquad C_{d,j,K}>0
 \quad(0\le j\le d-1).
\]
See Reitzner, [*The combinatorial structure of random polytopes*](https://doi.org/10.1016/j.aim.2004.03.006), and the statement of his precise positive-constant result in Kabluchko, [*Recursive Scheme for Angles of Random Simplices, and Applications to Random Polytopes*](https://link.springer.com/article/10.1007/s00454-020-00259-z), §3.4. Thus all expected face numbers are eventually increasing, with first increment asymptotic to \(\frac{d-1}{d+1} C_{d,j,K}n^{-2/(d+1)}\). The higher differences have the corresponding alternating leading signs for each fixed order. More generally, the vertex statement holds for **every** convex body with positive generalized affine surface area, even if it has flat or singular parts. This follows directly from Efron's vertex/missed-volume identity and Schütt's generalized-affine-area asymptotic [*Random polytopes and affine surface area*](https://arxiv.org/abs/math/9302210), valid for all convex bodies. In detail, with \(|K|\) the volume, \(F_0(n)=n(1-\mathbb E|P_{n-1}|/|K|)\), and Schütt's positive leading constant gives the same exponent.

Devillers–Glisse–Goaoc–Moroz–Reitzner [arXiv:1211.7020](https://arxiv.org/abs/1211.7020), Theorem 2 and §3, proved eventual monotonicity for facets under a pure positive-power asymptotic (and for ridges via simpliciality), not the general all-face or derivative-equivalent statement. Their all-sample-size planar theorem and Aiger's [all-sample-size 3D theorem](https://arxiv.org/abs/2612.05819) cover broader parent-body classes in their dimensions. No all-sample-size assertion in higher dimensions is made here.

## 3. Polytope interiors with nonuniform piecewise-polynomial densities

In the companion's polytope-interior theorem, let the sample law \(\nu\) instead have density \(w\) relative to the uniform probability \(\nu_0\) on the parent polytope \(K\). Assume \(0<a\le w\le b<\infty\) almost everywhere and that \(w\) is polynomial on each piece of a finite polyhedral subdivision of \(K\). The conclusions on the full expansion, eventual monotonicity and sharp fixed-order differences hold, now with \(C_{d,j,K}\) replaced by a positive constant \(C_{d,j,K,w}\); no explicit flag formula for this coefficient is asserted here.

To verify the hypotheses of the expansion proof, clip each piece and use the same semialgebraic triangulation. The integral of its fixed polynomial density on a clipped simplex is semialgebraic in the listed vertices: the usual affine map from a standard simplex gives the absolute determinant times a finite sum of monomial moments and polynomial coefficients in the vertices. Hence the cap-mass function is semialgebraic. For the anchor and active draws the density product is semialgebraic as well. The sphere integration and cap-distribution preparation then proceed unchanged.

It remains to identify the leading log degree rather than assuming it. Use the positive exact mixture for both \(\nu\) and \(\nu_0\), taking the anchor and active points under \(\nu_0\) and inserting the product of \(e\) factors \(w\) for \(\nu\); this product is between \(a^e\) and \(b^e\). For the two cap masses \(v_\nu,v_0\), \(av_0\le v_\nu\le bv_0\). Normalize \(a\le1\le b\). On \(v_0\le\min(1/2,1/(2b))\), the elementary comparisons
\[
 (1-v_0)^{2b}\le 1-v_\nu\le(1-v_0)^{a/2}
\]
follow by bounding \(-\log(1-u)\) between \(u\) and \(2u\) for \(u\le1/2\), using its lower bound for all \(u<1\). The discarded region has exponentially small moments for either law. In each term raise these inequalities to \(n-e\) and compare the uniform-law expression at \(\lceil2bn\rceil\) (lower) and at \(\lfloor an/2\rfloor\) (upper); their exponents \(N-e\) are respectively at least \(2b(n-e)\) and at most \((a/2)(n-e)\). Their binomial prefactors have bounded positive ratios to the prefactor at \(n\), since the sample sizes differ by fixed scale factors and \(e\) is fixed. Summing the positive terms shows \(F_{\nu,j}(n)\asymp(\log n)^{d-1}\) by the uniform leading expectation. The full prepared expansion forces the leading exponent to be exactly zero and the leading logarithm to have degree \(d-1\) and positive coefficient. The same termwise finite-difference proof now applies. The bounded-density comparison of expected counts is through a positive angle mixture, not a monotonicity claim comparing random hulls under density changes.
