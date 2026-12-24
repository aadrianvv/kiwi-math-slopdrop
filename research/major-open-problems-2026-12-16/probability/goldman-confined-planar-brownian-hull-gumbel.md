# Goldman's confined planar Brownian hull: the sharp Gumbel window

This is a distributional refinement of [the confined-hull theorem](goldman-confined-brownian-hull-sharp-hausdorff-and-parabolic-limit.md) and its [exact-radius annex](goldman-brownian-hull-exact-radial-conditioning.md). Let \(B\) be standard planar Brownian motion from a fixed interior point of the unit disk, or a bridge between fixed interior endpoints, on \([0,T]\). Write \(R_T=\sup_{t\le T}|B_t|\), \(K_T=\operatorname{conv}\{B_t:t\le T\}\), and \(H_T=d_H(K_T,B^2)\). Condition on \(R_T\le1\), or use either canonical one-sided exact law at \(R_T=1\). The result also holds in any fixed shell \(1-a/T<R_T\le1\), \(a>0\). Put \(\lambda=j_{0,1}^2\), \(q=2\sqrt2\,\lambda/(3\pi)\). Then
\[
 q T H_T^{3/2}-\frac13\log T-\frac23\log\log T
       -\log\!\left(\frac{\pi^{2/3}\lambda^{1/3}}2\right)
          \ \xrightarrow{\mathrm d}\ \mathrm{Gumbel},
 \qquad \Pr(\mathrm{Gumbel}\le x)=e^{-e^{-x}} .
\tag{1}
\]
For unit-time origin motion or origin-to-origin bridge conditioned on exact radius \(r\downarrow0\), replace \(T\) by \(r^{-2}\) and \(H_T\) by \(d_H(K_1,rB^2)/r\). [Goldman's 1998 §6, (110) and (117)](https://projecteuclid.org/journals/annals-of-probability/volume-26/issue-4/Sur-une-conjecture-de-D-G-Kendall-concernant-la-cellule/10.1214/aop/1022855880.pdf#page=21) gives the qualitative predecessor. [Bräker–Hsing–Bingham (1998)](https://doi.org/10.1239/aap/1035228070) proves the distinct independent-point Gumbel law for planar random hulls, including disks. Our Poisson interval calculation is supplied directly; it is the transfer to one continuous confined Brownian path, including exact radial conditioning, that is new. We do not claim a Gumbel theorem for general \(K\) or dimension.

## 1. Polynomially accurate cap comparisons

Use the \(L^2\)-normalized disk ground state \(\phi\). Its boundary gradient is constant, with \(|\partial_n\phi|^2=\lambda/\pi\) by Rellich, and set \(c=\lambda/(2\pi)\). Introduce a reference Poisson process on the disk of intensity \(cT\,dr\,d\theta\) in polar coordinates (no density at the single origin is needed). Write \(C(u,h)=\{z:|z|\le1,\ u\cdot z>1-h\}\). If \(A\) is avoidance of a union of at most \(k\) caps with depths at most \(h\) and \(\Lambda\) is the *exact radial* functional of equations (3)–(4) of the confined-hull theorem, then \(\Pr_{\mathrm{Pois}}(A)=\exp(-T\Lambda/2)\): along each radial segment the union has total radial length \(b(z)\), the support-direction radial coordinate on the unit circle has \(z\cdot n(z)=1\), and \(|\partial_n\phi|^2/2=c\).

At the scale \(h=O((\log T/T)^{2/3})\), the relative confinement error in this Poisson-void comparison is \(O_k(T h^2+h^{3/4}+e^{-c_1T})\), for some \(c_1>0\). To check the prefactor rate, the normalized cut ground state \(\phi_D\), zero-extended to the disk, has
\[
 1-\langle\phi_D,\phi\rangle^2
       \le(\lambda_1(D)-\lambda)/(\lambda_2(B^2)-\lambda)=O_k(h^{3/2})
\]
by Rayleigh energy and the uncut gap. Its \(L^2\)-distance is \(O_k(h^{3/4})\), by positivity. On fixed interior neighborhoods of the endpoints the difference solves
\((-\Delta-\lambda_1(D))(\phi_D-\phi)=(\lambda_1(D)-\lambda)\phi\), so interior elliptic estimates give the same pointwise rate. The integral prefactor for motion follows from \(L^2\). The gap and heat kernel remainder stay uniformly bounded as in the main theorem, and the eigenvalue exponent error is \(O_k(T h^2)\).

This comparison has a polynomial relative error also in the two exact laws. In (A) of the exact-radius annex take \(\epsilon=T^{-1/3}\), which exceeds \(h\). The normalized log probabilities at \(1,1-\epsilon,1+\epsilon\) differ from their respective uncut eigenvalue terms by \(O_k(h^{3/2}+T^{-1}),O_k(T^{-1}),O_k(\epsilon^{3/2}+T^{-1})\), after removing the common free bridge log density divided by \(T\) if needed. These are the cap shifts and uniformly bounded log prefactors. After the secant divisions, both log slopes divided by \(T\) are \(\lambda+O_k(T^{-1/6})\); this and the threshold sandwich in that annex give the relative \(O_k(T^{-1/6})\) comparison. For the fixed shell, shrink to \(s=1-a/T\); the changes of the scaled radial lengths are \(O(1/T)\) on \(O_k(\sqrt h)\) total arc length. Thus the exponent changes by \(O_k(\sqrt h+Th^2)\), and subtraction is stable since \(\Pr(R_T\le s)/\Pr(R_T\le1)\to e^{-\lambda a}<1\). Throughout, for each fixed \(k\) all allowed conditionings therefore satisfy
\[
 \big| \Pr_{\mathrm{BM}}(A)-\Pr_{\mathrm{Pois}}(A)\big|
          \le C_k T^{-1/6}\Pr_{\mathrm{Pois}}(A).
\tag{2}
\]

## 2. Poisson arcs and the critical centering

Fix a real \(x\) and let \(h=h_T(x)\) solve
\[
 q T h^{3/2}=\tfrac13\log T+\tfrac23\log\log T
                     +\log(\pi^{2/3}\lambda^{1/3}/2)+x.
\tag{3}
\]
In the Poisson model a point of radius \(r>1-h\) covers the open arc of normal directions centered at its angle and of length \(\ell(r)=2\arccos((1-h)/r)\), on which its support height is \(>1-h\). The right endpoints, or equivalently the left endpoints, form a homogeneous Poisson process of intensity \(\beta=cTh\) on the circle, with independent length marks \(\ell\) obtained from uniform \(r\in[1-h,1]\). Put \(b=2\arccos(1-h)\), the maximum possible length. At any one angle the vacancy probability is \(p_0=\exp(-\beta E\ell)\). Expansion about \(r=1\), uniformly for \(r=1-hv,\ 0\le v\le1\), gives
\[
 E\ell=\tfrac{4\sqrt2}{3}\sqrt h(1+O(h)),
 \qquad \beta E\ell=qTh^{3/2}+o(1),
 \qquad 2\pi\beta p_0\longrightarrow e^{-x}.
\tag{4}
\]
For the last identity, \(2\pi\beta=2\pi c q^{-2/3}T^{1/3}(qTh^{3/2})^{2/3}\) and \(2\pi c(3q)^{-2/3}=\pi^{2/3}\lambda^{1/3}/2\).

Let \(Z\) count unoccluded arc right endpoints, which begin uncovered gaps, apart from the trivial full-circle gap when there are no arcs. All endpoints are distinct almost surely. By the Poisson factorial moment formula, at \(m\) labelled distinct endpoints with cyclic gaps \(s_1,\ldots,s_m\) the integrand for \(E(Z)_m\) is
\[
     \beta^m\prod_{i=1}^{m}\left[\Pr(\ell<s_i)\,
                           e^{-\beta E\min(\ell,s_i)}\right].
\tag{5}
\]
Indeed each inserted arc must not cover the previous endpoint, exactly its nearest predecessor, giving the mark probabilities. For each possible background mark \(\ell\), the set of endpoints that would cover any tested direction has length \(\sum_i\min(\ell,s_i)\); this is the union of the fixed-length forward arcs based at the tested directions. The Poisson void probability gives the exponent. If all \(s_i>b\), the integrand is \((\beta p_0)^m\), on angular volume \((2\pi)^m+o(1)\).

Close gaps contribute \(o(1)\) in (5). For \(0<s\le b\), \(\Pr(\ell<s)\le Cs^2/h\) by the mark formula \(r<(1-h)/\cos(s/2)\), while \(E\min(\ell,s)\ge c_2s\) because at least half the marks have length at least a constant times \(b\). Thus
\[
 \beta\int_0^b \Pr(\ell<s)e^{-\beta E\min(\ell,s)}ds
           \le C/(h\beta^2)=O((\log T)^{-2}).
\]
For fixed \(m\), at least one gap exceeds \(b\) for large \(T\). Integrate by choosing a cyclic starting endpoint just after such a gap, paying the bounded label/order factor, and use that endpoint and the other \(m-1\) gaps as variables (unit Jacobian). The excluded gap contributes \(\beta p_0=O(1)\); for each other long gap the integrated bound is \(2\pi\beta p_0=O(1)\), and any short gap gives the vanishing factor just proved. Thus \(E(Z)_m\to(e^{-x})^m\) for each fixed \(m\), and \(Z\) converges to a Poisson variable of mean \(e^{-x}\).

## 3. Finite-difference transfer and interpolation

Take a circular equally spaced angular grid with \(M=\lceil 2\pi h^{-1/2}(\log T)^3\rceil\) places and mesh \(\delta=2\pi/M\). In either model write \(V_i\) for the indicator of a vacant cap at grid point \(i\), and \(W=\sum_i V_i(1-V_{i-1})\), with cyclic indexing. For the Poisson model \(W\le Z\), because a grid upcrossing requires an actual uncovered-gap start in the intervening grid interval. They agree if every true gap and every covering component has length \(>\delta\). The expected number of gaps of length \(\le\delta\) is at most \(2\pi\beta p_0\cdot\beta\delta=o(1)\): after a gap start, a short gap needs a left endpoint in the next \(\delta\) radians, which is a set of marks disjoint from those covering that gap start, since \(b+\delta<2\pi\). This estimate follows by the one-point Poisson formula even when the start is inserted; its own left endpoint is not in this forward interval. A short covering component before a gap start requires the inserted arc itself to have length \(\le\delta\), giving expected count at most \(2\pi\beta p_0\,\Pr(\ell\le\delta)=o(1)\). With no arcs or full coverage both counts are zero anyway. Thus \(W=Z\) with high probability. The bounded higher moments of \(Z\) and \(W\le Z\) give \(E_{\mathrm{Pois}}(W)_m\to(e^{-x})^m\).

For Brownian motion, each tested intersection of \(m\) upcrossing events expands by inclusion–exclusion into at most \(2^m\) void events of at most \(2m\) caps, each including the original \(m\) grid caps. The absolute probability difference from the Poisson model is bounded by \(2^m C_{2m} T^{-1/6}\) times the Poisson probability that those \(m\) caps are jointly vacant. To sum the errors, join the \(m\) tested angles whenever their circle distance is at most \(b\), and let \(j\) be the number of components. A representative per component gives \(j\) disjoint caps, so the common vacancy probability is at most \(p_0^j\). There are at most \(C_m M^j(1+b/\delta)^{m-j}\) labelled tuples of this type, since other angles are within \(mb\) of their representatives. Hence the sum of the reference void probabilities is at most \(C_m\sum_j (M p_0)^j(1+b/\delta)^{m-j}\), which grows at most as a power of \(\log T\): \(b/\delta=O((\log T)^3)\) and \(Mp_0=O(1/(\beta\delta))=O((\log T)^2)\). It follows that \(E_{\mathrm{BM}}(W)_m-E_{\mathrm{Pois}}(W)_m\to0\) for each fixed \(m\). Thus \(W\) has the same limiting Poisson law (equivalently apply the two Bonferroni bounds to \(\Pr(W=0)\) and send their finite orders to infinity).

The grid has no vacant point if and only if \(W=0\) except when the whole grid is vacant; the latter probability is bounded by a single vacancy probability tending to zero by (2). For the exact radius and the other proposed conditionings the Brownian hull is a subset of the unit disk, so \(H_T=\sup_u(1-h_{K_T}(u))\). A grid vacancy at depth \(h\) forces \(H_T\ge h\). Conversely, a depth-\(h\) vacancy in any direction implies one on the nearest grid direction at depth \(h-C\delta\sqrt h-C\delta^2\), by containment of the smaller cap in the larger (the height shift at its normal is quadratic in the angle and tangential coordinates in a depth-\(h\) cap are \(O(\sqrt h)\)). This shift costs \(O(Th\delta)=o(1)\) in \(qTh^{3/2}\). Equivalently use grid depths \(h_T(x\pm\eta)\), whose gap dominates \(C\delta\sqrt h\) for each fixed \(\eta>0\), then send \(\eta\downarrow0\). The limit probability of no grid vacancy is \(e^{-e^{-x}}\), proving (1).
