# Finite samples identify random bounded-vertex polytopes and random homothets

Draw a random full-dimensional compact convex set \(K\subset\mathbb R^d\), then conditionally draw \(m\) independent uniform points from \(K\). The data are the exact joint law of this \(m\)-tuple, with positions in the ambient coordinates recorded. [Artstein–Shapira, *J. Convex Anal.* 30 (2023), pp. 441–452, especially p. 452](https://journalofconvexanalysis.com/articles/jca30026/jca30026.pdf#page=12) specifically propose two restrictions under which finite determination might hold: a bound on the number of vertices, and a family of homothetic bodies. Both have an affirmative answer:

* In any class of full-dimensional compact convex sets of finite VC dimension \(V\), \(V+d+1\) samples determine the law of \(K\). There is no common inradius, volume lower bound or support compactness assumption. In particular for polytopes with at most \(M\) vertices, \(O_d(M\log(M+1))\) samples suffice in each fixed \(d\), and in the plane \(2M+4\) suffice. Planar sample complexity has linear order, in light of Artstein–Shapira's own independent-cap counterexamples.
* For every fixed full-dimensional convex body \(B\), **three** samples determine an arbitrary law on its positive homothets \(Z+SB\), \(S>0\), without any moment condition. For bounded mixing parameters (allowing accumulation at scale zero), **two** suffice and one does not. Thus two is the exact universal minimum in the bounded mixing class, whereas the general minimum is between two and three.

These are identifiability results, not finite-data reconstruction rates. The original paper already proves the two-sample interval case under its stated support conditions, and its Proposition 4.4 and §5 give the independent-cap lower bound mechanism. We do not claim newness for those examples. A targeted search for a finite-VC sampling identification theorem or the two named extensions did not locate an exact predecessor.

## 1. Sampling density, local anchoring and VC interpolation

Suppose probability laws \(\mu_1,\mu_2\) give the same \(m\)-sample law. Write \(|K|\) for \(d\)-volume and put \(\nu_i(dK)=|K|^{-m}\mu_i(dK)\); these are \(\sigma\)-finite. By Tonelli the joint density of the data is
\[
  F_i(x_1,\ldots,x_m)=\int\prod_{j=1}^m1_{\{x_j\in K\}}\ \nu_i(dK),
  \tag{1}
\]
and the two densities agree almost everywhere. There exists a countable dense set \(\mathcal D\) of points such that (i) every point of \(\mathcal D\) lies on \(\partial K\) for a \(\mu_i\)-null family, \(i=1,2\), and (ii) (1) agrees on every ordered \(m\)-tuple of distinct points of \(\mathcal D\). Indeed choose an infinite i.i.d. list from a smooth everywhere positive probability density on \(\mathbb R^d\); full-dimensional convex bodies have Lebesgue-null boundary, so Fubini gives (i), while absolute continuity of every distinct-index \(m\)-tuple and countable intersection give (ii). The list is distinct and dense almost surely.

For an affinely independent \((d+1)\)-tuple \(A\subset\mathcal D\), let \(E_A=\{K:A\subset K\}\). The restrictions \(\nu_i^A=\nu_i|_{E_A}\) are finite since \(|K|\ge|\operatorname{conv} A|>0\) on this event. Take \(m=V+d+1\). For any finite \(J\subset\mathcal D\) of size at most \(V\), list the distinct points of \(A\cup J\) as part of an \(m\)-tuple. If it is short, add distinct auxiliary points of \(\mathcal D\) tending to one point of \(A\), keeping all other positions fixed and avoiding repeats at each stage. The integrands are supported on \(E_A\); on that event the chosen anchor is an interior point for \(\nu_i^A\)-almost every \(K\), by (i). Thus dominated convergence on the finite restricted measures in (1) gives
\[
 \int\prod_{x\in J}1_{\{x\in K\}}\,d\nu_1^A
  =\int\prod_{x\in J}1_{\{x\in K\}}\,d\nu_2^A .
  \tag{2}
\]
This includes \(J=\varnothing\), so the total restricted masses agree. In particular neither a density value on the diagonal nor a globally integrable inverse-volume weight has been assumed.

For a finite set \(X\subset\mathcal D\), write \(y_x=1_{\{x\in K\}}\). Every function of the realized membership patterns on \(X\) is a polynomial in these bits, and can be represented in degree at most \(V\). In fact for each \(S\subset X\) with \(|S|>V\), one assignment with ones on \(T\subset S\) is missing on \(S\), so
\[
 \prod_{x\in T}y_x\prod_{x\in S\setminus T}(1-y_x)=0
\]
on the pattern set. Its top term is \(\pm\prod_{x\in S}y_x\), and the rest have smaller degree; recursively reduce every higher monomial. By (2) all finite membership distributions consequently agree under the two restricted measures. These membership bits generate the Borel structure on full-dimensional compact convex bodies: \(K\cap\mathcal D\) is dense in \(K\), its support values in a countable dense list of directions are countable suprema over these bits, and those values generate the Hausdorff Borel structure. Hence \(\nu_1^A=\nu_2^A\) for each anchor.

The countable anchor events cover every body under consideration, by choosing \(d+1\) independent points in its interior. Disjointize them in that enumeration to deduce \(\nu_1=\nu_2\). Multiplying by the Borel weight \(|K|^m\) gives \(\mu_1=\mu_2\).

If there is a uniform positive lower volume bound, \(V_0\) samples suffice, where \(V_0\) is the VC dimension after also allowing the empty set as a formal trace (no empty body is sampled). Indeed the \(\nu_i\) are then finite, and (i)–(ii) give (2) without an anchor for every **nonempty** \(J\) of size at most \(V_0\), filling slots near a point of \(J\). On patterns augmented by the all-zero pattern, the interpolation polynomial of a nonzero pattern indicator has zero constant coefficient because it vanishes at all zeros. Thus their weights agree, without first knowing the total tilted masses. Finite membership cylinders with at least one inclusion determine each finite \(\nu_i\) restricted to \(\{K:x\in K\}\), \(x\in\mathcal D\); these events cover the space, giving the result. For unrestricted placements of a polytopal family every all-zero finite trace is already realized by a remote translate.

## 2. Bounded vertex budgets

For \(M\ge d+1\), list \(M\) positions in \(\mathbb R^d\), repeating vertices as needed. A point belongs to their full-dimensional convex hull exactly when it belongs to at least one of their nondegenerate \(d\)-simplices. This is Carathéodory followed, if necessary, by extending an affinely independent smaller subset to a full affine basis among the listed vertices. A simplex containment test is the determinant sign of the affine basis and each of the \(d+1\) signed barycentric determinant numerators, allowing equalities on the boundary. Thus this membership formula has \(dM\) parameters and at most \(2(d+2)\binom M{d+1}\) polynomial sign predicates of degree at most \(d+1\). [Goldberg–Jerrum, Theorem 2.2](https://www.cs.ox.ac.uk/people/paul.goldberg/papers/GJ-ML95.pdf#page=7), gives \(V=O_d(M\log(M+1))\). In the plane the elementary upper \(V\le2M+1\) suffices: any shattered points must be in convex position. On \(2M+2\) cyclically ordered points, require alternating inclusion and exclusion. Each defining half-plane preserving the selected points can cut off at most one excluded point, since a half-plane cuts a contiguous cyclic block from points in convex position. A polygon with at most \(M\) sides cannot exclude all \(M+1\) required points.

For the comparison lower bound, cut off \(N\ge3\) tiny disjoint corner triangles of a convex \(N\)-gon by individual lines. Choose every subset of corners to put back. These \(2^N\) convex polygons are described by a common core and independently present disjoint pockets, with at most \(2N\) vertices each. This is the independent-cap model in [Artstein–Shapira §5](https://journalofconvexanalysis.com/articles/jca30026/jca30026.pdf#page=11). For \(m<N\), their signed-mixture argument assigns coefficients \((-1)^{|J|}|K_J|^m\) to \(K_J\). The total is zero by the \(N\)-th finite difference of a polynomial of degree \(m<N\), since \(|K_J|\) is an affine function of the membership bits of \(J\). The joint density contribution vanishes almost everywhere as well: after cancelling the volume powers, any \(m\)-tuple requires at most \(m<N\) specified pockets and the signed sum over all supersets cancels. The positive and negative parts normalize to distinct probability laws. This explains the linear planar order and is not a new lower-bound construction.

## 3. Fixed homothets: exact two on compact mixing laws and three in general

Let \(U_1,U_2,\ldots\) be independent uniform points in a fixed body \(B\), independent of the mixing variables \(Z,S\), and put \(X_i=Z+SU_i\), \(S>0\). The body itself uniquely specifies the parameters (use its volume for the scale and its centroid for the displacement). This part does not rely on VC complexity; indeed [Naszódi–Taschuk, Example 4](https://arxiv.org/pdf/0907.5223#page=5) exhibit a convex body in dimension three whose translates have infinite VC dimension.

**Two for bounded mixing.** Let \(D=X_2-X_1\). For a multi-index \(\alpha\) and integer \(j\ge0\), the observed law yields
\[
 \mathbb E[X_1^\alpha |D|^{2j}]
   =\sum_{\beta\le\alpha}\binom{\alpha}{\beta}
        \mathbb E[U_1^\beta|U_2-U_1|^{2j}]
        \mathbb E[Z^{\alpha-\beta}S^{|\beta|+2j}] .
 \tag{3}
\]
The coefficient for \(\beta=0\) is positive, including \(j=0\). When \(\alpha=0\), (3) gives all even moments of \(S\). Induct on \(|\alpha|\) to determine the finite signed measure \(\mathbb E[Z^\alpha;S\in ds]\). All terms with \(\beta\ne0\) use the already determined lower-degree signed measures, including odd scale moments when needed. The remaining even moments of the degree-\(\alpha\) measure determine it, since \(s\mapsto s^2\) is injective on the common compact containing the nonnegative scales. This determines all joint mixed moments in the bounded coordinates; polynomial density on the compact containing the two candidate mixing laws yields equality. No strict lower bound on the random scale is needed.

**Three with no tail assumptions.** The log-distance \(Y=\log|X_3-X_2|\) satisfies
\(Y=\log S+E\), \(E=\log|U_3-U_2|\) independent of \((X_1,S)\). The difference of the two uniform points has a bounded density and bounded support. Therefore \(E\) has finite exponential moments of both signs in some neighborhood of zero (for the negative sign integrate \(|x|^{-a}\), \(0<a<d\), against that bounded density). Its characteristic function is analytic in a strip and nonzero on a dense set of real frequencies, since its value at zero is one. Dividing the joint characteristic function of \((X_1,Y)\) by this known factor on that dense set, and extending by continuity, determines the law of \((X_1,S)\). Conditional on \(S=s\), \(X_1\) is the convolution of the law of \(Z|S=s\) with the uniform law on \(sB\). The latter characteristic function is real analytic and nonzero on a dense set since its mass is one. A common full-scale-measure set for the conditional characteristic functions can be chosen by first comparing rational vector frequencies, then using continuity. Hence conditional deconvolution gives the joint law of \((Z,S)\), with no existence of moments of \(Z\) or \(S\) assumed.

**One is insufficient.** Pick distinct positive \(s_1,s_2\). At scale \(s_1\) let the random \(Z\) be uniform in \(s_2B\); at scale \(s_2\) let \(Z\) be uniform in \(s_1B\). The two one-point sample laws are the same convolution, but the body laws differ in scale. This works with bounded mixing laws for every fixed \(B\).
