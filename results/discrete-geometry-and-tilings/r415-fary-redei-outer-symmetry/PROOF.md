# The outer symmetry problem of Fáry and Rédei, up to an absolute factor

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r415.md). This is not peer review or formal verification.

Proposed proof, pending independent review.

## 1. Statement

Let $K$ be a convex body (compact with interior) in $\mathbb R^n$, $n\ge1$. Write $|\,\cdot\,|$ for volume in the indicated dimension, $g_K$ for its centroid and
$$
 f_K(p)=|\operatorname{conv}(K-p,p-K)|,\qquad N=n+1.
$$
Then
$$
 \boxed{\quad
 \frac{f_K(g_K)}{|K|}
 \ \le\ \frac1{|K|^2}\int_K f_K(p)\,dp
 \ \le\ 2^n\left(2\cdot4^{-N}\binom{2N}N+\frac1{\sqrt N}\right).
 \quad} \tag{1}
$$
In particular this determines the order $2^n/\sqrt n$ of the worst minimum, the worst centroid ratio, and even the worst *mean* ratio under a uniform center.

Fáry and Rédei (1950) conjectured that $\min_{p\in K} f_K(p)/|K|$ never exceeds $\binom{n}{\lfloor n/2\rfloor}$, the value of a simplex. See [Artstein-Avidan, Einhorn, Florentin and Ostrover, *On Godbersen's conjecture*, (4), p. 2](https://arxiv.org/pdf/1408.2135#page=2), also for the references to Fáry–Rédei and to the Rogers–Shephard bound $2^n$ for *every* center in $K$ (their (6)). By Stirling, our upper bound is asymptotically $(\sqrt2+\sqrt{\pi/2})$ times the conjectured value. We do **not** prove the sharp constant or equality conjecture. The unbalanced join problem in their Conjecture 1.2 and the mixed-volume question of Godbersen are distinct. No recent mixed-volume or logarithmic Brunn–Minkowski theorem is required below.

The argument compares two integrals of a nonnegative jump across each wall of a polyhedral norm. In the first, the two input points are independent on a cone and move by opposite dilations. In the second, an optimal decomposition is fixed on that wall and the two points have the same random remainder. The second integral is smaller; critically, its jump and its normal velocity agree exactly with the first on the restricted domain.

## 2. Cone and projection

Assume first that $K$ is a polytope. In $\mathbb R^N$ let $z$ denote the last-coordinate linear functional. Set
$$
 D=\{r(p,1):r\ge0,\ p\in K\},\quad
 C=\operatorname{conv}((K,1),(-K,-1)),\quad
 B=\int_D e^{-z x}\,dx=n!|K|.
$$
Here and below $z x=z(x)$. The body $C$ is symmetric about the origin and has interior. Its norm $G$ satisfies
$$
 G(w)=\min_{a,b\in D,\ a-b=w} z(a+b). \tag{2}
$$
Indeed the two scales $z a,z b$ are precisely the nonnegative weights of the two copies in the hull, with their sum the dilation. A minimizing pair exists by compactness at bounded cost.

Write $G(w)=\max_i h_i w$ with distinct linear functions corresponding to the facets; write $h(w)=h_i$ on the interior of the $i$th cone of linearity. Identify covectors with vectors via Euclidean coordinates as needed. Under the probability density $e^{-G}/(N!|C|)$ on $\mathbb R^N$, $h(w)$ has the cone probabilities
$$
 \Pr(h=h_i)=\frac{|F_i|}{N|C|\|h_i\|},
$$
since the pyramid to facet $F_i$ has height $1/\|h_i\|$ and the density is radial for $G$. For $v=(p,1)$, projecting along $v$ onto the horizontal plane yields the hull in $f_K(p)$. A facet's projected area factor is $|h_i v|/\|h_i\|$, as seen by adjoining $v$ to a tangent unit parallelepiped and taking the absolute determinant. Almost every point of the projection is covered from the boundary twice. Thus
$$
 f_K(p)=\frac{N|C|}{2}\,\mathbb E_{\rm cone}|h v|. \tag{3}
$$
This also proves convexity in $p$, giving the first inequality of (1).

## 3. Opposite dilations

Let $X,Y$ be independent with common density $\mathbf 1_D(x)e^{-z x}/B$. Use
$$
 W=X-Y,\quad S=X+Y,\quad
 T=h(W) S-z W,\quad R=z S-G(W)\ge0 .
$$
A wall $L$ is a relatively open common codimension-one face of two full-dimensional cones of linearity, with traces $h_-,h_+$ and normal
$\nu=(h_+-h_-)/\|h_+-h_-\|$ pointing from minus to plus. Lower-dimensional intersections need not be counted. On a wall use either trace for $G$, and $T_\pm=h_\pm S-z W$.

For a bounded nondecreasing Lipschitz function $\phi$ (below a clipped linear function), define
$$
 J=\frac1{B^2}\sum_L
 \int_L\int_{\substack{y\in D\\ w+y\in D}}
 e^{-z(w+2y)}
 (\nu\cdot(w+2y))\big[\phi(T_+)-\phi(T_-)\big]\,dy\,d\mathcal H^{N-1}(w),
 \tag{4}
$$
where $S=w+2y$. Every integrand is nonnegative since $T_+-T_-=\|h_+-h_-\|\nu\cdot S$.

The vector field $(X',Y')=(X,-Y)$ has divergence zero, is tangent on the conical boundaries and yields $W'=S$, $S'=W$. In each open cone of linearity,
$$
 T'=h(W)W-z S=-R,
 \qquad (e^{-z S})'=-(z W)e^{-z S}.
$$
Consequently
$$
 J=\mathbb E[(z W)\phi(T)+R\phi'(T)]. \tag{5}
$$
For clarity, use the volume-preserving coordinates $(w,y)=(X-Y,Y)$: the field is $(w+2y,-y)$, so normal flux across $L$ is exactly $\nu\cdot S$ with the measure in (4). Integrate the divergence of the field multiplied by $\phi(T)e^{-z S}$ on the two sides and add; the wall terms from the interiors are the *negative* of the jump in (4). One can truncate at $z S\le M$ and pass to infinity since boundary errors are polynomial times $e^{-M}$. The level sets at the two kinks of a clipped linear function are null in full-dimensional pieces, or one can subdivide further at those continuous interfaces.

We record two elementary bounds:
$$
 \mathbb E|z W|=2N\,4^{-N}\binom{2N}N,\qquad
 \mathbb E R\le N. \tag{6}
$$
Indeed $z X,z Y$ are independent gamma variables with shape $N$ and rate one, so their sum has mean $2N$ and is independent of the fraction $z X/(z S)$, of density $t^{N-1}(1-t)^{N-1}/\mathrm B(N,N)$. Integrating $|2t-1|$ gives the binomial expression divided by $2N$, by differentiating $t^N(1-t)^N$.

For the second bound let $H$ be the density of $W$. For any fixed $w$ and $s\ge0$,
$$
 H((r+s)w)\ge e^{-sG(w)} H(r w)\qquad (r\ge0).
$$
Indeed, in the convolution integral translate both input points by $s a,s b$ respectively, with $a,b$ optimal for $w$ in (2); the allowed domain only grows. Hence on each ray parametrized by $G(w)=1$, the radial density of $G(W)$ is proportional to $r^{N-1}e^{-r}$ times a nondecreasing factor $e^r H(rw)$. Its mean is at least $N$, by nonnegative covariance of two increasing functions under the gamma law. This applies on almost every ray by ordinary polar integration and $G(W)\le z S$. Subtraction proves (6).

## 4. Restricting the jump

Fix $w$ in a wall and any optimal $a,b$ in (2) there. Both linear functions $h_i=h_\pm$ satisfy
$$
 h_i a=z a,\qquad h_i b=-z b,\qquad h_i(a+b)=z w. \tag{7}
$$
Indeed $|h_i u|\le z u$ for $u\in D$, and the sum of the two bounds is attained at $w=a-b$. In particular $\nu\cdot(a+b)=0$.

In the inner integral of (4) restrict to $y=b+q$, $q\in D$. Then $w+y=a+q\in D$ and
$$
 S=a+b+2q,\qquad \nu\cdot S=\nu\cdot 2q,\qquad
 T_\pm=h_\pm(2q),\qquad z S=G(w)+2z q.
$$
The translation in $y$ has determinant one. No derivative of the minimizing pair occurs; the resulting lower bound on the inner integral is independent of the pair chosen. This is why no regularity of that choice, or simplicity of the polytope, is necessary.

Introduce the finite measure
$$
 d\mu(w,q)=B^{-2}e^{-G(w)-2z q}\mathbf1_D(q)\,dw\,dq.
$$
Its mass is $\delta=N!|C|/(2^N B)=N|C|/(2^N|K|)\le1$: in the density of $W$ the same translate $y=b+q$ for each $w$ gives the marginal of $\mu$ as a pointwise lower bound. For fixed $q$, integrate by parts in $w$ with the *constant* vector field $2q$ on the cones of linearity. The density derivative is $-h(w)(2q)e^{-G(w)}$. Thus the restricted jumps just calculated sum to
$$
 J\ \ge\ \int \phi(P) P\,d\mu,\qquad P=h(w)(2q). \tag{8}
$$
Indeed the wall normal flux is $\nu\cdot 2q$ and the jump is $\phi(h_+(2q))-\phi(h_-(2q))$, exactly as above. Truncation by $G(w)\le M$ justifies integration by parts, and all terms are integrable by the exponential weights.

## 5. Conclusion

Take $\phi(s)=\max(-1,\min(1,s/(2\sqrt N)))$. Then
$|\phi|\le1$, $0\le\phi'\le1/(2\sqrt N)$ almost everywhere, and $|s|-\phi(s)s\le\sqrt N/2$. By (5), (6), (8) and $\delta\le1$,
$$
 \int |P|\,d\mu\ \le\ \mathbb E|z W|+\frac{\mathbb E R}{2\sqrt N}+\frac{\delta\sqrt N}{2}
 \ \le\ 2N\,4^{-N}\binom{2N}N+\sqrt N.
$$
Under $\mu/\delta$ the two variables are independent, $h(w)$ has the law in (3), and $2q=r(p,1)$ with $p$ uniform on $K$ independent of $r$ of mean $N$. Thus (3) gives the exact factor
$$
 \int |P|\,d\mu=\delta N\,\mathbb E_p\mathbb E_{\rm cone}|h(p,1)|
 =\frac{N}{2^n}\frac{\mathbb E_p f_K(p)}{|K|}.
$$
This proves (1) for polytopes.

For any convex body, take inscribed polytopes converging in Hausdorff distance. Volume and centroid converge by dominated convergence since the boundary is null. The corresponding hulls converge for each converging sequence of centers by continuity of translation and convex hull on compact convex sets. The integrals over the polytopes therefore converge as well, using an enclosing ball and dominated convergence. This proves (1) in general.

## Reviewed companion from the December campaign

PASS R415 upgrade lead. All marked simplex free sums (marks even boundary), optional symmetric block, products, same centroid works all t∈[0,1], including all ≤d+2 vertices. Fáry–Rédei 1950 and Artstein-Avidan et al arXiv:1408.2135 simplex formula/classical shadow method prior, R415 arbitrary fixed-excess large d prior. Verified free-sum volume independent marks by gauge Dirichlet integral including boundary mark infinite gauge, first moment centroid with factor (d_i+1)/(d+1). Unbalanced join volume separately convex along moving mark via fixed projected barycentric slice and affine top/bottom; maximum at vertex marks gives simplex. Symmetric factor fibers all homothetic so replace by crosspolytope equal volume, product inclusion and binomial modal convolution. Radon partition unique affine relation gives marked two simplices and independent intervals for zero-coefficient vertices; no arbitrary body theorem. Stewart inward note separate and not yet audited.  Stewart inner companion also PASS, independently verified. Same arbitrary marked simplex free sums, symmetric complementary block, all α,β centroid-intersection lower versus simplex; distinct from outer join. Gauge fiber chord endpoints affine when redistributing two barycentric weights; projected domains fixed; candidate overlap concave but positive part not automatically concave, resolved by swapping endpoint simplex vertices with affine transposition linear part acting as identity modulo edge line and reflection on each fiber, hence identical pointwise endpoint lengths. Nonzero common length implies concavity lower, zero trivial. Iterate to vertex marks, symmetric block replacement by equal-volume crosspolytope and Radon decomposition all d+2 vertices. Classical Stewart 1958 d2 prior and Fáry–Rédei simplex formula credit; no all-body conjecture or best-center claim. Attach both as outer/inner separately labeled results. See [fary-redei-simplex-free-sums](supporting/fary-redei-simplex-free-sums.md); [stewart-inner-symmetrization-simplex-free-sums](supporting/stewart-inner-symmetrization-simplex-free-sums.md).
