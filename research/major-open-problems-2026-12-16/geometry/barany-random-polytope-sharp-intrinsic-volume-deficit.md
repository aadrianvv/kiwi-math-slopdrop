# The slowest intrinsic-volume approximation by uniform random polytopes

In [Bárány, *Intrinsic volumes and \(f\)-vectors of random polytopes*, Math. Ann. 285 (1989), 671–699, printed p. 675](https://www.renyi.hu/~barany/cikkek/34.pdf#page=5), the proposed bounds for arbitrary convex bodies interpolate between the smooth-body rate \(n^{-2/(d+1)}\) and the polytope rate \(n^{-1/(d-j+1)}\). In particular he singles out the prediction that the expected surface-area deficit in dimension three has order \(n^{-1/2}\) for every convex body. This prediction is false: the circular double cone has rate \(n^{-2/5}\), and no convex body can have a slower decay in this dimension. More generally the worst possible exponent of decay in dimensions \(d\) and \(1\le j<d\) is \(2/(2d-j+1)\).

Precisely, let \(K\) be any full-dimensional compact convex body in \(\mathbb R^d\), \(P_n\) the convex hull of \(n\) independent uniform points of \(K\), and \(V_j\) the usual intrinsic volumes (in particular \(V_{d-1}\) is half the surface area). Set \(\gamma=2/(2d-j+1)\). There are constants depending only on \(d,j\) such that
\[
 0\le \frac{V_j(K)-\mathbb E V_j(P_n)}{V_j(K)}
 \le C_{d,j}\,n^{-\gamma}.
 \tag{1}
\]
For \(K=K_{j,d-j}:=\{(x,z)\in\mathbb R^j\times\mathbb R^{d-j}: |x|+|z|\le1\}\) there is a matching lower bound \(c_{d,j}n^{-\gamma}\). This is a fixed body for each \(d,j\), not a sequence of bodies depending on \(n\). For all intermediate \(j\ge2\) the sharp exponent \(\gamma\) is strictly smaller than both rates in the historical proposal. For \(j=1\) the sharp exponent agrees with the older mean-width bound [Bárány, p. 675, (3.11), crediting Schneider](https://www.renyi.hu/~barany/cikkek/34.pdf#page=5); the new discrepancy starts at \(j=2\). The different \(j=d\) case is classical and is not part of this claim.

**Prior scope.** Bárány's own [Theorems 2–4, printed p. 674](https://www.renyi.hu/~barany/cikkek/34.pdf#page=4) already compare the expected deficit with the intrinsic volume of the floating-body approximation and give the correct smooth-body and fixed-polytope orders. In particular his Theorem 4 already proves the fixed-polytope order for all \(j<d\), notwithstanding an ambiguous later summary in [Reitzner's 2006 Oberwolfach contribution, printed p. 3325](https://ems.press/content/serial-article-files/46086?nt=1#page=5). Those results did not make these two classes extremal among all bodies. The uniform-sampling input below is the classical Groemer bound, recorded in [Bárány's 2008 survey §6, (6.3)](https://www.renyi.hu/~barany/cikkek/113.pdf#page=6); the smoothing, random boundary sampling, and face-number results in the literature concern different observables or sampling laws.

## 1. Uniform upper bound by retaining a uniform part of every shadow

Write \(m=d-j\), let \(E\) be any \(j\)-plane, and put \(D=P_EK\). The law \(\mu_E\) of the projection of one uniform point has density
\[
 f_E(y)=|K\cap(y+E^\perp)|_m/|K|_d .
\]
This follows by orthogonal Fubini, and \(\int_D f_E=1\). Choose \(y_0\in D\) with \(f_E(y_0)\ge 1/(2|D|_j)\). For \(0<\epsilon\le1/2\), put \(D_\epsilon=(1-\epsilon)D+\epsilon y_0\). For \(y=(1-\epsilon)y_1+\epsilon y_0\) in \(D_\epsilon\), take any lift \(x_1\in K\) of \(y_1\). By convexity the fiber of \(K\) over \(y\) contains \((1-\epsilon)x_1+\epsilon(K\cap(y_0+E^\perp))\). Hence \(f_E(y)\ge\epsilon^m/(2|D|_j)\). In particular \(\mu_E\) is the mixture of the uniform law on \(D_\epsilon\) with weight
\[
p_\epsilon=\tfrac12\epsilon^m(1-\epsilon)^j\ge 2^{-j-1}\epsilon^m
\]
and a residual probability measure with weight \(1-p_\epsilon\).

Label points independently by this exact mixture. The count \(N\) from the uniform part is binomial \((n,p_\epsilon)\); conditional on \(N\) the selected points are independent uniform points of \(D_\epsilon\). Their hull is contained in the projected full hull. For any \(j\)-body \(A\) and \(N\ge j+1\), the known uniform-point bound states that its mean missed \(j\)-volume is at most \(C_j|A|_j N^{-2/(j+1)}\); see (6.3) above, by scaling. The case \(j=1\) follows directly from order statistics of intervals. A binomial Chernoff bound gives \(\mathbb P(N<np_\epsilon/2)\le e^{-np_\epsilon/8}\); use the whole volume when \(N\) falls below this threshold. For \(n p_\epsilon\ge 2(j+1)\) this gives
\[
 \frac{\mathbb E\, |D\setminus P_E P_n|_j}{|D|_j}
 \le j\epsilon+C_j(n\epsilon^m)^{-2/(j+1)}
                    +e^{-c_j n\epsilon^m}.
\]
Take \(\epsilon=n^{-2/(2m+j+1)}\), for all sufficiently large \(n\); enlarge the dimension-only constant for the remaining \(n\). The bound is uniform in \(E\) and \(K\). Apply Kubota, \(V_j(K)=\binom dj\kappa_d/(\kappa_j\kappa_{d-j})\int |P_EK|_j\,dE\), where \(dE\) is Haar probability and \(\kappa_k\) is the \(k\)-ball volume, to obtain (1).

## 2. A fixed join gives the sharp lower bound

For \(K_{j,m}\) use the orthogonal splitting into its \(x\)- and \(z\)-spaces. There is an open neighborhood \(\mathcal U\) of the \(x\)-space in the Grassmannian on which \(A=P_E|_{\mathbb R^j}\) is an isomorphism with \(|\det A|\ge c>0\), and \(T=A^{-1}P_E|_{\mathbb R^m}\) has norm at most \(\rho<1\). In the \(x\)-coordinates on the shadow the projected points are \(y=x+Tz\). Their support is exactly the unit \(j\)-ball, since \(z=0\) gives the whole ball and
\[
 |y|\le |x|+\rho|z|\le1-(1-\rho)|z| .
\]
Under the unit-Jacobian change \((x,z)\mapsto(y,z)\), possible \(z\) above \(y\) thus satisfy \(|z|\le(1-|y|)/(1-\rho)\). The shadow density is at most \(C(1-|y|)^m\), uniformly on \(\mathcal U\). Any unit ball cap of height \(h\) has volume at most \(C_j h^{(j+1)/2}\), by the cross-section radii \(\sqrt{1-(1-s)^2}\le\sqrt{2s}\) at depths \(0\le s\le h\), so its probability mass is at most \(C h^{m+(j+1)/2}\).

For a point \(y\) of depth \(1-|y|\le b n^{-2/(2m+j+1)}\) in the unit ball, use the cap through \(y\) with outer normal \(y/|y|\). Choose fixed \(b>0\) small so this cap has probability mass at most \(1/(2n)\). With probability at least \(1/2\) it contains no sample point, in which case all projected points lie strictly below its hyperplane and their hull misses \(y\). Integrating over the shell gives expected missed \(j\)-volume at least \(c n^{-2/(2m+j+1)}\) in these coordinates, uniformly for \(E\in\mathcal U\). Changing back multiplies by \(|\det A|\ge c>0\). Since \(\mathcal U\) has positive Haar measure, Kubota gives the desired lower bound for the fixed body. For \(d=3,j=2\) this body is the ordinary double cone over a disk and its exponent is \(2/5\), rather than \(1/2\).
