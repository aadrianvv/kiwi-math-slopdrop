# Sharp illumination of translated polars of zonotopes

Research manuscript, 17 December 2026. Independently proof-checked here; literature screening is preliminary. A separate extension of the centered crosspolytope-section theorem, not a resolution of Bezdek's Separation Conjecture for all zonotopes in all dimensions.

**Theorem.** Fix an integer \(k\ge0\), \(0\le\delta<1\), put \(r=k+1\), and set \(q=\lceil(1+\delta)r/2\rceil\). Among spanning centered zonotopes \(Z\) in dimension \(d=m-k\) with at most \(m\) segment generators, and points \(o\in\delta Z\), the maximum illumination number of \((Z-o)^\circ\) has order \(\Theta_{k,\delta}(m^q)\) as \(m\to\infty\). The identical order holds for fractional illumination. The lower examples can have \(o\in\delta\partial Z\) when \(\delta>0\). For unrestricted interior points the sharp exponent is \(r\); for even \(r\), any fixed sufficiently small \(\delta>0\) already increases the worst-case exponent by one over the centered case. Constants need not be uniform as \(\delta\) approaches an exponent jump.

By the usual polar face-separation equivalence, the same count is the worst-case number of hyperplanes needed to strictly separate every proper face of \(Z\) from \(o\), each face using some hyperplane in the family. For arbitrary interior \(o\) in this fixed-codimension family, the bound is no larger than the vertex-count bound of the shifted polar, \(O_k(m^{k+1})\). This is at most \(2^d-1\) for all sufficiently large \(d\) at each fixed \(k\), uniformly in the choice of interior point. The theorem's quantitative content is the sharp dependence on the location of \(o\).

## 1. Gauge and mask upper bound

Up to an invertible linear identification, \(Z=P_V[-1,1]^m\) for the orthogonal projection onto a codimension-\(k\) subspace \(V=\ker A\subset\mathbb R^m\): write the spanning generator map \(L:\mathbb R^m\to\mathbb R^d\), take \(V=(\ker L)^\perp\), and factor \(L\) through \(P_V\). Zero generator padding is allowed. As \(o\in\delta Z\), there is an \(a\in[-\delta,\delta]^m\) with \(P_Va=o\). The translated polar in \(V\) is the gauge ball \(K_a=\{x\in V:F(x)\le1\}\) for
\[
F(x)=\sum_i |x_i|-a\cdot x.
\]
It is compact and full-dimensional, since \(F(x)\ge(1-\delta)\|x\|_1\). On a boundary point \(x\), the directional derivative of \(F(x-tv)\) at \(t=0+\) is
\[
F(-v)-2 W_x(v),\qquad W_x(v)=\sum_{x_iv_i>0}|v_i|.
\]
The gauge is exactly affine in \(t\) for all sufficiently small \(t>0\). Therefore \(-v\) illuminates \(x\) exactly when \(2W_x(v)>F(-v)\). Suffices to light vertices: for any convex combination giving positive weight to a lit vertex, a sufficiently small move along that same direction stays a convex combination with one interior point.

Each vertex \(x\) is supported on at most \(k+1\) indices. If the nullspace of \(A\) restricted to its support had dimension at least two, there would be a nonzero vector in that nullspace annihilating the functional \(\operatorname{sgn}(x)-a\); a small positive and negative perturbation would keep the support signs and gauge, contradicting extremality.

For a signed mask \(S,\sigma\), let \(f(v)=\sum_{i\in S}\sigma_i v_i\) and consider all vertices \(x\) with \(S\subset\operatorname{supp}(x)\), \(\sigma_i=\operatorname{sgn}x_i\) on \(S\), and \(2f(x)\ge F(-x)\). A single direction illuminates every such vertex. Indeed maximize \(f(v)\) over the compact convex ball \(F(-v)\le1\). Each \(x/F(-x)\) is feasible and yields \(f\ge1/2\). If the maximum is strict, a maximizing \(v\) satisfies \(W_x(v)\ge f(v)>1/2\). At equality all maximizers have \(F(-v)=1\) by scaling, and any two cannot have opposite nonzero signs in any coordinate: their midpoint would strictly reduce the \(\ell_1\) part of \(F(-v)\), while the linear part remains affine, again allowing scaling. Take the average of \(x/F(-x)\) over the qualifying vertices. This average agrees nontrivially with each qualifying vertex at every coordinate of its own support. Each qualifying vertex at equality has at least one support coordinate outside \(S\), since \(2\|x\|_1>F(-x)\). The average therefore gives \(W_x(v)>f(v)=1/2\) for all qualifying vertices.

If \(|\operatorname{supp}(x)|=s\), the \(\lceil(1+\delta)s/2\rceil\) largest magnitudes sum to at least \((1+\delta)\|x\|_1/2\ge F(-x)/2\). Take all signed masks of sizes \(1,\ldots,q\). Their count gives the upper \(O_k(m^q)\), also for fractional illumination.

## 2. Lower bound with exact relative displacement

Partition the \(m\) indices into \(r\) nonempty classes \(G_j\) with sizes differing by at most one. Set \(V\) to equality of the \(r\) signed class sums, which imposes \(r-1=k\) independent equations, and take \(a_i=\delta\) for every \(i\). Then \(o=\delta P_V{\bf1}\), with \(P_V{\bf1}\) on \(\partial Z\): all positive rays supported at one selected coordinate from each group satisfy \(\langle P_V{\bf1},x\rangle=\sum_i x_i=h_Z(x)\). Normalize each of these \(\prod_j |G_j|\) rays to \(F(x)=1\). They are vertices: on their supports the nullspace is one-dimensional, and equality of the gauge at a midpoint forbids any opposite nonzero coordinate signs in the two endpoints, hence forbids support outside that ray's support.

Write the common signed group sum of a candidate inward \(-v\) as \(t\) (the group sum of \(v\)), let \(P_j=\sum_{i\in G_j}(v_i)_+\), and let \(i_j\) select the ray coordinate in group \(j\). The exact lighting condition becomes
\[
 \sum_{j=1}^r\bigl(P_j-(v_{i_j})_+\bigr)<\frac{r(1-\delta)t}{2},
\]
because \(\|v\|_1=2\sum_j P_j-rt\) and \(a\cdot v=\delta rt\). This forces \(t>0\), hence \(P_j\ge t\). Fix
\(r(1-\delta)/(2(r-q+1))<\gamma<1\), possible by the definition of \(q\). At least \(q\) deficits are less than \(\gamma t\); otherwise their sum is at least \((r-q+1)\gamma t\). In those groups \((v_{i_j})_+>(1-\gamma)P_j\), giving at most \(1/(1-\gamma)\) choices per such group. Thus one light covers at most \(C_{k,\delta}m^{r-q}\) of the \(\asymp_k m^r\) positive vertices just constructed. Summing this bound against any illuminating list's nonnegative weights proves the fractional and integer lower bounds. For arbitrary interior \(o\) the general \(O_k(m^r)\) follows from at most two vertices per unsigned support, and a fixed \(\delta\) with \((1+\delta)r/2>r-1\) gives the lower.

## 3. Scope and prior

[K. Bezdek (2006), §2 and Problem 4.6(ii)](https://doi.org/10.1007/s10998-006-0021-4) formulates strict face separation from **arbitrary** interior \(o\) and singles out zonotopes. The present theorem controls the sharp order in fixed generator excess and fixed relative displacement, with centered worst-case exponent strictly better for even \(k+1\). It does not settle the \(2^d\) bound when the generator excess is unrestricted. The [Martini–Soltan survey (1999), p.133](https://www.researchgate.net/publication/226984872_Combinatorial_problems_on_the_illumination_of_convex_bodies_Aequationes_Math_57_1999_no_2-3_121-152) and [Bezdek–Khan (2018), Theorem 2.18](https://doi.org/10.1007/978-3-319-78434-2_1) give known results for duals of **cyclic polytopes**, while the classical Boltyanski–Soltan zonoid theorem concerns illumination of zonoids **themselves**. Neither statement gives the translated polar counts. No priority claim beyond the related-literature check is made. 
