# Mixed volumes of random hulls as moments of horizontal lift-zonoid sections

Research draft, 17 December 2026. The statement is a distributional identity and an ordering theorem. It does **not** solve the maximal random-simplex problem among uniform convex bodies. Priority is under review.

Let $\mu$ be a Borel probability on $\mathbb R^d$, $d\ge1$, with finite first absolute moment. Let $P_n$ be the convex hull of $n$ independent samples from $\mu$. All convex sets used as mixed-volume arguments are nonempty compact convex sets, possibly lower dimensional. We use $V(L[d])=|L|$, with brackets denoting repeated arguments. Let $B=(B_1,\ldots,B_{d-j})$ be any fixed list; $V(B,L[j])$ denotes the mixed volume with these $d$ arguments.

For $0\le p\le1$ write
\[
 Z_p=Z_p(\mu)=\left\{\int x f(x)\,d\mu(x):0\le f\le1,\quad \int f\,d\mu=1-p\right\}.
\]
Thus $Z_p$ is the horizontal slice of the lift zonoid at first coordinate $1-p$, **not** the slice divided by its mass. In particular $Z_1=\{0\}$ and $Z_0=\{E X\}$. These sets are compact and convex, by weak-star compactness of the unit interval of $L^\infty$ and integrability of the coordinates. If $Q_u$ is the generalized quantile of $u\cdot X$ then
\[
 h_{Z_p}(u)=\int_p^1 Q_u(s)\,ds. \tag{1}
\]
Indeed choose the upper $1-p$ fraction of that scalar variable, splitting a threshold atom if necessary. This maximizes by pointwise comparison after subtracting the threshold times the fixed mass.

## Theorem

For $0\le j\le d$ and every integer $n>j$,
\[
 \boxed{\quad
 E V(B,P_n[j])=(n-j)\binom nj \int_0^1 p^{n-j-1} V(B,Z_p[j])\,dp .
 \quad} \tag{2}
\]
For $n\le j$ and $j\ge1$, the left side is zero by dimension. Consequences:

* Inclusion of lift zonoids implies domination of **every** such expected mixed volume, by ordinary mixed-volume monotonicity on each slice. For $j=d$ and a full-dimensional larger law, equality at even one $n>d$ under this inclusion forces equality of the laws.
* Taking $j=1$ gives the classical order-statistic support identity, since $n(n-1)\int_0^1p^{n-2}\int_p^1 Q_u(s)\,ds\,dp=n\int_0^1 s^{n-1}Q_u(s)\,ds$. For $j=d,n=d+1$ it gives $(d+1)$ times the volume of the lift zonoid, the known formula of Koshevoy–Mosler. Also $Z_{1-p}=E X-Z_p$ by complementing $f$, so $E|P_{d+2}|=(d+2)E|P_{d+1}|/2$.
* For uniform $\mu$ on $K$, every inequality $|Z_p(\mu)|/|K|\le |Z_p(\mu_\Delta)|/|\Delta|$ holding for all $p$ against a simplex would imply the corresponding comparison for all sample sizes. This stronger pointwise comparison is not proved. In particular $j=1$ does not supply it.

## A deterministic increment identity

For any polytope $P$, point $x$, $P'=\operatorname{conv}(P,x)$ and $j\ge1$,
\[
 V(B,P'[j])=V(B,P',P[j-1]). \tag{3}
\]
For polytopal $B_i$ use the representation
\[
 d V(L_1,\ldots,L_{d-1},D)=\int h_D\,dS(L_1,\ldots,L_{d-1}).
\]
At $u$ the mass of the mixed area measure is the $(d-1)$-dimensional mixed volume of the exposed faces translated into $u^\perp$. This follows by polarization of the ordinary facet area formula on a common refinement of the finite normal fans. For $d>1$ a point among these faces makes the mass zero. Wherever the exposed face of $P'$ has positive dimension, some old point of $P$ achieves the same support, including all tie cases. Thus $h_{P'}=h_P$ on the support of every mixed area measure containing a $P'$ argument. Replace $j-1$ copies in turn while retaining one $P'$; $j=1$ is tautological. Hausdorff approximation removes the polytopal restriction on the fixed factors.

Consequently, with $A_j(n)=E V(B,P_n[j])$, the exact increment is
\[
 A_j(n+1)-A_j(n)=\frac1d E\int E_X[(u\cdot X-h_{P_n}(u))_+]\,
 dS(B,P_n[j-1];u), \tag{4}
\]
where the inner sample is independent. The proof of (2) below uses the same support geometry, not a presumed sharp bound on this stop loss. In dimension one the empty area measure assigns mass one to each sign.

## Proof for absolutely continuous full-support laws on a compact convex body

Assume first that $\mu$ is absolutely continuous and its support is an entire full-dimensional compact convex body. Then $F_u(t)=\Pr(u\cdot X\le t)$ is jointly continuous, and strictly increasing between the support endpoints for unit $u$. The projection quantile $Q_u(p)$ is jointly continuous on $S^{d-1}\times[0,1]$, taking the endpoint values there: this follows by compactness, strict increase, and continuity of the support endpoints. In particular (1) is differentiable in $p$ in the uniform support-function norm, with derivative $-Q_u(p)$.

Prove (2) by induction over $j$, simultaneously for every list of fixed factors. The case $j=0$ is $n\int_0^1p^{n-1}dp=1$. In the step to $j\ge1$ first take $B_i$ polytopes; the conclusion extends to arbitrary fixed factors by continuity and boundedness.

### 1. Mark the tied face

Define a positive finite measure on the unit sphere times $[0,1]$ by
\[
 \int \varphi(u,p)\,d\mu_j
 = E\int \varphi(u,F_u(u\cdot X_1))\,dS(B,P_j[j-1];u).
\]
Here the $j$ samples are independent and general, so $P_j$ has dimension $j-1$. On every contributing normal all $j$ projected heights agree: a face of dimension less than $j-1$ has zero mixed volume with $j-1$ repeated copies. Finiteness follows from the common bounded support and the area formula tested against the unit ball.

For every $n\ge j$ and continuous $\varphi$,
\[
 E\int\varphi(u,F_u(h_{P_n}(u)))\,dS(B,P_n[j-1];u)
 =\binom n j\int\varphi(u,p)p^{n-j}\,d\mu_j. \tag{5}
\]
The exponent zero is interpreted as 1. To verify the exact tie count, fix faces of the $B_i$ and let $W$ be the span of their direction spaces. If $\dim W<d-j$, their mixed face volume with $j-1$ further arguments is zero, since the first $d-j$ factors then lie in a space of dimension less than their number. For $\dim W\ge d-j$, any $j$ sample difference vectors from $j+1$ specified samples span the quotient by $W$ almost surely: the joint sample has a density and the needed maximal minors do not all vanish identically. There are only finitely many choices. Hence no nonzero normal orthogonal to $W$ can tie $j+1$ samples. Together with the preceding dimension condition every contributing normal ties exactly $j$ sample indices. The dimension-zero factors and the empty list use the same argument with the empty span equal to zero.

Conversely, for a fixed $j$-subset $I$, take the area measure using $P_I$ in place of $P_j$. At any of its finitely many contributing normals the same mass occurs for $P_n$ if all omitted samples lie below the common supporting height: the face is unchanged. Extra ties have conditional probability zero. Every contributing normal for $P_n$ comes uniquely this way. Conditioning on $I$'s samples, the remaining probability is $F_u(u\cdot X_i)^{n-j}$ for $i\in I$. Summing the equal expectations proves (5). For $j=1$ this is simply the unique winning sample at each fixed normal.

### 2. Determine the full marked measure, not just its scalar marginal

Test (5) by $h_L(u)$ for an arbitrary compact convex $L$. Its left side is $d E V(B,L,P_n[j-1])$. By the induction hypothesis this equals
\[
 j\binom n j\int_0^1 p^{n-j}\int h_L(u)\,dS(B,Z_p[j-1];u)\,dp,
\]
using $(n-j+1)\binom n{j-1}=j\binom n j$. Comparing all $n\ge j$ therefore gives the measure identity
\[
 d\mu_j(u,p)=j\,dS(B,Z_p[j-1];u)\,dp. \tag{6}
\]
Here $d\mu_j$ and $dS$ are integration differentials, not dimension factors. Indeed the signed linear span of support functions is dense among continuous functions on the sphere. For $d\ge2$, approximate by smooth functions $f$, then choose $R$ large so that $\nabla^2_{S}f+(R+f)I$ is positive semidefinite and $R+f$ is positive. Its degree-one homogeneous extension is convex by restricting to lines off and through the origin, hence $R+f$ is a support function; subtract the radius-$R$ ball support. In $d=1$ the two signs are spanned by supports of intervals and points. Products of the spherical tests and polynomials in $p$ are then dense on the compact product by Stone–Weierstrass. The right side is a finite measure by weak continuity of mixed area measures and compactness. This proves (6). In particular the preceding order for all sample sizes with arbitrary fixed last factor determines the full tied-height measure; testing only a single fixed body would yield just a weighted marginal.

### 3. Recover the next order

In (5) take $\varphi(u,p)=Q_u(p)$. The left side equals $d E V(B,P_n[j])$. If $G(p)=V(B,Z_p[j])$, multilinearity gives
\[
 G'(p)=-\frac jd\int Q_u(p)\,dS(B,Z_p[j-1];u).
\]
For rigor telescope one copy at a time in the difference quotient, test the mixed area measures against the uniformly converging support difference quotients from (1), and use weak continuity of those measures. This derivation does not require $-Q_u(p)$ to be a support function. By (6),
\[
 E V(B,P_n[j])=-\binom nj\int_0^1 p^{n-j} G'(p)\,dp .
\]
Since $G(1)=0$, integration by parts gives (2) for $n>j$. This proves the induction.

## Arbitrary finite-first-moment laws and strict order

In any coupling of integrable $X,Y$,
\[
 \sup_p d_H(Z_p(X),Z_p(Y))\le E|X-Y|.
\]
Indeed transfer a feasible weight $f(X)$ to $E[f(X)\mid Y]$; the masses agree and the weighted vector integrals differ by at most $E|X-Y|$. Reverse the roles. Thus the right side of (2) is continuous for convergence in first Wasserstein distance, by the uniform radius bound $E|X|$. For bounded laws convolve with a shrinking uniform ball and add a vanishing mixture of a uniform distribution on a fixed larger ball containing all supports. The approximants have the required full convex support and densities. With a coupling giving convergence in probability of each point and uniformly bounded supports, the left side also converges by finite-dimensional continuity of the hull and mixed volumes.

Finally truncate first-moment samples by replacing $X$ by $X\mathbf1_{\{|X|\le R\}}$. For the coupled sample hulls, inclusion in $\sum_i[0,X_i]$, monotonicity and multilinearity dominate the left integrands by
\[
 C(B,d,j)\sum_{|I|=j}\prod_{i\in I}|X_i|.
\]
Repeated segment arguments contribute zero by dimension, and the other terms obey the bound by enclosing unit segments in the unit ball. This dominating variable is integrable by independence. Dominated convergence proves (2) without higher moment assumptions.

For strictness under lift-zonoid inclusion assume the larger law has full-dimensional affine support. Its slices for $0<p<1$ have positive volume: every nonconstant projection has distinct extremal integrals of a fixed interior mass by selecting respectively the largest and smallest fractions, so no slice lies in a hyperplane. All slices vary continuously: use the uniform Wasserstein approximation by bounded full-support laws, or the integrable absolute continuity in (1). Equality of expected $d$-volumes for $n>d$ under inclusion forces equality of volumes in every interior slice by (2), positivity of the weight and continuity. Inclusion then forces equality of all these compact convex slices. The projection quantiles coincide almost everywhere by differentiating (1), so the laws agree by Cramér–Wold.

## Primary-source overlap check

* G. Koshevoy and K. Mosler, [Lift zonoids, random convex hulls and the variability of random vectors](https://wisostat.uni-koeln.de/sites/dep_econometrics/pdf_publikationen/1998_KoshevoyM98.pdf), (4.3) gives the $j=d,n=d+1$ identity. Theorem 4.4 bounds the all-$n$ expected volume using the total lift-zonoid volume alone. Their Theorem 3.5 recovers a law from its lift zonoid.
* I. Molchanov and R. Turin, [Convex bodies generated by sublinear expectations of random vectors](https://arxiv.org/pdf/2006.02186#page=23), Example 6.7 gives the $j=1$ weighted Ulam-body identity for uniform convex bodies; see also Example 2.8 for the scalar formula.
* D. Aiger, [Monotonicity of Expected Face Numbers of Random Polytopes in $\mathbb R^3$](https://arxiv.org/pdf/2612.05819#page=8), Proposition 4.2 gives exactly $j=d=3$ for every $n\ge4$ for uniform convex bodies via an empirical lift-zonotope argument, with $w=1-p$ and $4\binom n4=(n-3)\binom n3$. That approach looks readily adaptable to higher-dimensional ordinary volumes. No novelty claim for this component. The separate all-orders mixed-volume identity with arbitrary fixed factors, marked-measure induction and finite-first-moment order corollary are the candidate additions; current searches have not settled priority.
