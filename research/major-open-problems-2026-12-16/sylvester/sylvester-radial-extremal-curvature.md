# Finite curvature support for maximizing one-profile random tetrahedra

Research proof candidate. Scope: the one-profile bodies produced by the triangular-base shaking reduction, not all convex bodies or yet the comparison with the tetrahedron. This proof includes the potentially unbounded endpoint slope.

**Theorem.** For \(L:[0,1]\to[0,\infty)\) continuous, concave, and nonincreasing, put
\[
 K_L=\{(x,y,t): x,y\ge0,\ 0\le x+y\le1,\ 0\le t\le L(x+y)\}.
\]
Fix a positive volume \(V=\int_0^1 q L(q)\,dq\). The expected relative volume of the tetrahedron spanned by four uniform points in \(K_L\) attains its maximum in this class. Every maximizer is piecewise affine with finitely many breakpoints. In fact every local maximizer in the \(\int_0^1q|L-\widetilde L|\,dq\) topology is piecewise affine. The number of breakpoints is not bounded here, nor is there a claim that only one hinge occurs. The [quasiconvexity obstruction](sylvester-radial-quasiconvexity-obstruction.md) explains why maximum-at-an-extreme-ray does not follow from a generic convexity argument.

## 1. Hinge measure and variational identities

Set \(H_a(q)=\min(1-a,1-q)=(1-q)-(a-q)_+\) for \(0\le a<1\). On \((0,1)\) let \(\mu=-D^2 L\). Concavity and monotonicity imply \(b=-L'_+(0)\in[0,\infty)\); the slope is bounded near 0. Integrating the monotone derivative, using Tonelli and endpoint continuity, gives
\[
 L(q)=L(1)+bH_0(q)+\int_{(0,1)}H_a(q)\,\mu(da).
\]
In particular \(\int(1-a)\,\mu(da)<\infty\), although total mass near 1 can be infinite. The volume integral of \(H_a\) is \((1-a^3)/6\). Write \(\ell_a=6H_a/(1-a^3)\) for \(a<1\) and \(\ell_1=2\). Then \(L=V\int_{[0,1]}\ell_a\,d\nu(a)\) for a probability measure \(\nu\), with \(d\nu=(1-a^3)d\mu/(6V)\) in \((0,1)\). Conversely every such mixture is admissible, including its endpoint limit by dominated convergence. Uniformly \(0\le\ell_a\le6\), and for fixed \(q<1\) it is a continuous function of \(a\in[0,1]\) and strictly positive. Weak compactness of probability measures and dominated convergence at \(q<1\) give compactness in the stated weighted \(L^1\) topology. Every resulting body has interior; \(L(q)>0\) for \(q<1\).

Write \(D(X_1,\ldots,X_4)=|\det(X_2-X_1,X_3-X_1,X_4-X_1)|\) and \(F(L)=\int_{K_L^4}D\). The expected relative tetrahedron volume is \(F(L)/(6V^5)\), so maximize \(F\) at fixed \(V\). The common bounding box bounds \(D\) and the symmetric-difference volume of two bodies is their weighted \(L^1\) distance, so \(F\) is continuous and attains a maximum. For a fixed local maximizer \(L\) define
\[
 \Phi(p)=\int_{K_L^3}D(p,X_2,X_3,X_4),\qquad
 p(q,\alpha)=(q\alpha,q(1-\alpha),L(q)),
\]
\[
 \phi(q)=\int_0^1\Phi(p(q,\alpha))\,d\alpha,\qquad
 \beta(q)=\int_0^1\partial_t\Phi(p(q,\alpha))\,d\alpha.
\]
Use Lebesgue measure in all point integrals. Smoothness of \(\Phi\) is proved next. For any continuous admissible two-sided direction \(u\) of zero volume, Fubini and differentiation of the four height limits give
\[
 F'(L)[u]=4\int_0^1 q u(q)\phi(q)\,dq,\qquad
 \left|F''(L)[u,u]-4\int_0^1q\beta(q)u(q)^2\,dq\right|
 \le 12M\left(\int_0^1q|u(q)|\,dq\right)^2. \tag{1}
\]
Here \(M\) bounds \(D\) in the common box. In the exact second derivative the four same-point terms differentiate \(\Phi\) vertically, while the 12 ordered different-point terms evaluate \(D\) with two points on their upper graphs and the other two integrated over \(K_L\), giving the bound (constant \(V^2\) can be absorbed in \(M\)). Equivalently expand each height-interval integral by the signed shell between \(L\) and \(L+\varepsilon u\). A single shell uses the first-order Taylor expansion of fixed \(\Phi\), two shells use continuity of \(D\), and three or more give \(O(|\varepsilon|^3)\). This yields (1) without differentiating a nonsmooth determinant inside a moving shell. The first formula holds also for one-sided mixture variations with a negligible endpoint value.

Put \(\bar C=V^{-1}\int qL(q)\phi(q)dq\), and \(w(a)=\int q\ell_a(q)\phi(q)dq\). Testing the variation toward \(V\ell_a\) gives \(w(a)\le\bar C\). Its \(\nu\)-average is \(\bar C\), and \(w\) is continuous (dominated convergence at every \(q<1\)), hence equality holds on \(\operatorname{supp}\nu\). Define
\[
 G(a)=\int_0^a q(a-q)(\phi(q)-\bar C)\,dq,\qquad
 G_0=\int_0^1 q(1-q)(\phi(q)-\bar C)\,dq.
\]
The hinge identity gives \(G(a)\ge G_0\) for \(a<1\), with equality at all interior support points. Moreover \(G(1)=G_0\) identically, and \(G''(a)=a(\phi(a)-\bar C)\). In particular \(\phi(a)\ge\bar C\) at each interior support point. If distinct interior support points tend to \(a>0\), including \(a=1\), continuity and the second-order Taylor expansion along that sequence give \(G(a)=G_0\), \(G'(a)=G''(a)=0\), hence \(\phi(a)=\bar C\).

## 2. Positive definite point-potential Hessian

For any compact convex body \(K\subset\mathbb R^3\) with interior, the same \(\Phi\) is \(C^2\) on \(\mathbb R^3\), with positive definite Hessian. By the affine Blaschke–Petkantschin formula for triples, with plane area power 1 (e.g. Litvak–Zaporozhets, *Random section and random simplex inequality*, [arXiv:2007.06743](https://arxiv.org/abs/2007.06743), Eq. (12), \(d=3,k=2\)), there is a constant \(c>0\) such that
\[
 \Phi(p)=c\int_{S^2}\int_\mathbb R W(e,s)|\langle p,e\rangle-s|\,ds\,d\sigma(e),\qquad
 W(e,s)=\int_{(K\cap\{x:\langle x,e\rangle=s\})^3}\mathrm{area}([X_2,X_3,X_4])^2.
\]
Point measures in \(W\) are plane Lebesgue. The second power of area is the product of the Jacobian area and the determinant base area. The weight \(W\) is bounded with uniformly bounded support in \(s\). For fixed \(e\), translate the plane back to \(e^\perp\); its section indicator converges almost everywhere as \(s\) changes, except possibly at a supporting plane whose section has positive plane area. Indeed on a plane passing through the interior the section's relative interior is in the body's interior, and the section boundary has plane measure zero; at a supporting plane with zero-area section almost every point is outside \(K\). Positive-area facets have only countably many normals: relative interiors of distinct facets are disjoint and the convex body's boundary has finite surface area. Thus for almost every \(e\), \(W(e,s)\) is continuous for every \(s\). Two differentiations of the one-dimensional absolute-value integrals, under bounded convergence over \(e\), now give the continuous Hessian
\[
 \nabla^2\Phi(p)=2c\int_{S^2} ee^{\mathsf T} W(e,\langle p,e\rangle)\,d\sigma(e).
\]
For each \(p\) an open nonempty set of normals gives a plane through \(p\) meeting the interior of a fixed inscribed ball. On that set \(W>0\); for every nonzero vector \(v\) the integrand in its quadratic form is positive on the same set minus the great circle \(e\cdot v=0\). The Hessian is positive definite, and admits uniform positive lower and finite upper eigenvalue bounds on any given compact set.

Consequently, wherever \(L\) has bounded slope on a compact interval (in particular every compact subinterval of \((0,1)\)), \(\beta\) is Lipschitz, and the distributional identity holds:
\[
 D^2\phi=B(q)dq-\beta(q)\mu(dq),\quad
 B(q)=\int_0^1 v(q,\alpha)^{\mathsf T}\nabla^2\Phi(p(q,\alpha)) v(q,\alpha)\,d\alpha,\quad
 v(q,\alpha)=(\alpha,1-\alpha,L'(q)).
 \tag{2}
\]
Here \(B\ge m/2>0\) for the compact-box lower Hessian bound \(m\), since \(\alpha^2+(1-\alpha)^2\ge1/2\). For (2) first differentiate along the Lipschitz path a.e.; the partial derivatives of \(\Phi\) along it are absolutely continuous, and \(L'\) has locally bounded variation. The product rule with continuous coefficient \(\beta\) treats both the jump part and the continuous singular part of \(\mu\). This proves (2) by testing locally and Fubini.

## 3. Exclude all accumulations at bounded-slope endpoints and in the interior

Assume a sequence of interior support points tends to \(a\), from at least one side. If \(a>0\) and the slope is finite on the accumulating side, \(\phi\) has a finite one-sided derivative there. The cubic expansion of \(G\) along the sequence, after \(G'=G''=0\), shows this derivative is zero (its cubic coefficient is \(a\phi'(a\pm)/6\)). At \(a=0\), \(G_0=G(0)=0\); the expansion
\[
 G(h)=(\phi(0)-\bar C)h^3/6+\phi'(0+)h^4/12+o(h^4)
\]
first gives \(\phi(0)=\bar C\), and then \(\phi'(0+)=0\). At an interior \(a\) concavity gives finite slopes on both sides; a bounded slope at endpoint 1 also implies \(\mu\) has finite mass near that endpoint.

If \(\beta(a)<0\), (2) makes \(\phi\) strictly convex in a punctured interval on the accumulating side. This already rules out accumulated support minima without needing the finite derivative at \(a\): \(G'\) vanishes at each interior support point, so Rolle's theorem would give infinitely many zeros of \(\phi-\bar C\) between them, impossible for a strictly convex function. If \(\beta(a)=0\) and the slope is finite, then \(|\beta(q)|\le C_1|q-a|\) and \(\mu\) is finite on this side. For the right side, integrating (2) gives
\[
 \phi'_+(a+h)-\phi'_+(a)
 \ge (m/2)h-C_1 h\,\mu((a,a+h]).
\]
For the left side use \(\phi'_-(a)-\phi'_-(a-h)\) and \([a-h,a)\). In both cases the measure tends to zero (the possible atom at \(a\) is excluded). Thus \(\phi>\bar C\) immediately on the accumulating side, using the zero one-sided derivative at \(a\). Hence \(G\) is strictly convex there, contradicting repeated minima.

If \(\beta(a)>0\), even without a bounded slope, choose a short interval \(J\) on the accumulating side with \(\beta\ge\eta>0\) there. Pick four disjoint compact sets in \(J\cap(0,1)\) of positive finite \(\mu\)-mass, about four distinct support points. A function \(c_*(z)\) constant on each of the four sets and zero elsewhere can be chosen nonzero in \(L^1(\mu)\) with its three moments against \(1,z,z^3\) zero. The continuous variation
\[
 u(q)=\int H_z(q)c_*(z)\,\mu(dz) \tag{3}
\]
vanishes off \(J\) (use the first two moments), has zero volume (use the first and third), and is nonzero since \(D^2u=-c_*\mu\). For sufficiently small \(|\varepsilon|\), the nonnegative measure \((1+\varepsilon c_*)\mu\) gives \(L+\varepsilon u\) with the same endpoint constant, slope term, and volume. First derivative is zero because \(w=\bar C\) on the curvature support and \(u\) has zero volume; this also follows from two-sided local optimality. By Cauchy–Schwarz the pair cost in (1) is at most \(12M(\int_J q\,dq)\int q u^2\,dq\), whereas the positive diagonal contribution is at least \(4\eta\int q u^2\,dq\). Taking \(J\) small is a contradiction. This completes the exclusion in the interior and at 0, and at 1 except possibly \(\beta(1)=0,\ L'(1^-)=-\infty\).

## 4. Infinite endpoint slope: weighted finite-element variation

Suppose now that \(a_j\to1\), \(\beta(1)=0\), and \(L'(1^-)=-\infty\). Put \(h=1-q\) and \(r(h)=L(1-h)-L(1)\). Then \(r\) is nonnegative, nondecreasing, concave, \(r(0)=0\), and \(r(h)/h\to+\infty\). The latter follows from the limiting slope of secants to 1. The displacement of \(p(1,\alpha)\) to \(p(1-h,\alpha)\) is \((-h\alpha,-h(1-\alpha),r(h))\). First move by \(r(h)\) vertically, then by the horizontal vector of norm at most \(h\). The mean increase of \(\partial_t\Phi\) in the first step is at least \(m r(h)\), while the absolute second-step change is at most a constant times \(h\). As \(\beta(1)=0\) and \(r(h)/h\to\infty\),
\[
 \beta(1-h)\ \ge\ c_4 r(h)>0
 \qquad (0<h\ll1). \tag{5}
\]
The lower bound may vanish at 1, so ordinary unweighted Cauchy–Schwarz with a uniform lower bound does not suffice.

By §3 every interior support point is isolated, hence a positive atom. Take four different such atoms \(1-h_i\) arbitrarily close to 1, choose coefficients at these four atoms satisfying the three moment conditions in (3), and form \(u\). It is nonzero, vanishes off the extreme chosen knots, and in the \(h\)-coordinate it is affine on each interval between consecutive *chosen* knots; other unperturbed curvature atoms cause no difficulty. For such an interval \(I=[l,b]\) of length \(\Delta=b-l\), concavity gives \(r(l+\Delta t)\ge t r(b)\) for \(0\le t\le1\). If the endpoint values of \(v(h)=u(1-h)\) are \(U,W\), respectively,
\[
 \int_0^1 t((1-t)U+tW)^2\,dt=(U^2+2UW+3W^2)/12\ \ge\ (U^2+W^2)/24.
\]
Also \((\int_I|v|)^2\le\Delta^2(U^2+W^2)/2\). Hence
\[
 \left(\int_I |v|\right)^2
 \le 12\,\frac{\Delta}{r(b)}\int_I r(h)v(h)^2\,dh .
\]
This estimate requires no lower bound for \(r(l)/r(b)\), and in particular no spacing hypothesis on the atoms. There are only three intervals between the four chosen knots. By Cauchy–Schwarz their costs add:
\[
 \left(\int|v|\right)^2
 \le 12\left(\sum_{[l,b]}\frac{b-l}{r(b)}\right)
           \int r(h)v(h)^2\,dh .
\]
Each summand is bounded by \(b/r(b)\), tending to zero uniformly as the knots approach 1. Since \(q\ge1/2\) on the support of \(u\), (5) controls the rightmost integral by a constant times \(\int q\beta(q)u(q)^2\,dq\). The pair cost in (1) is therefore an arbitrarily small multiple of the strictly positive diagonal term as the four knots approach 1. This again contradicts local maximality.

All possible accumulation points in \([0,1]\) have been excluded. The interior curvature measure consequently has finite support; the hinge representation makes \(L\) piecewise affine. This is a finite-breakpoint reduction for the radial question only. No uniform bound on the number, no tetrahedral extremality, and no solution of unrestricted three-dimensional Sylvester–Blaschke follows just from this theorem.
