# The exact fixed-\(k\) exponential threshold for Bárány–Füredi \(k\)-convexity

Bárány and Füredi, *On the shape of the convex hull of random points*, PTRF **77** (1988), 231–240, [Theorem 2.1, printed p. 232](https://www.renyi.hu/~barany/cikkek/30.pdf#page=2), asked about the threshold for \(k\)-convexity of independent uniform samples from the unit ball in growing dimension. A sample is \(k\)-convex in their sense if the hull of every subset of at most \(k\) sample points is a face. The exponential threshold is given here for every fixed \(k\ge2\). In particular the limit asserted in their displayed (2) is reversed: at \(N=\lfloor(1+1/(4k))^d\rfloor\) the probability tends to **zero**, not one. Their separate 1-convexity bounds and heuristic are not used in this argument. The critical polynomial scale at fixed \(k\ge2\) is not determined here.

**Theorem.** For a fixed integer \(k\ge2\), put
\[
 a_k=\frac{(k-1)^{k-1}}{k^k},\qquad b_k=\sqrt{1+a_k}.
\]
For \(N=N_d\) independent uniforms in \(B^d\), the probability of \(k\)-convexity tends to one if \(\limsup N_d^{1/d}<b_k\), and tends to zero if \(\liminf N_d^{1/d}>b_k\). In particular the \(k=2\) threshold base is \(\sqrt5/2\), strictly below \(9/8\).

Below, probabilities are for the labeled independent sample; ties and affine degeneracies have probability zero. The property is hereditary when sample points are deleted: each supporting hyperplane for a specified face still supports the smaller hull at exactly that face, unless the smaller hull is entirely that face, in which case it remains an (improper) face. It suffices to prove both assertions for \(N=\exp(\alpha d+o(d))\) with \(0<\alpha<\infty\), on opposite sides of \(\log b_k\); general sequences follow by comparison with fixed exponents. Put \(D=d-k+1\).

## 1. Below the threshold: a weighted projected-volume bound

A specified \(k\)-tuple is a face precisely when a hyperplane through its affine span strictly separates it from the other points. In fact in general position there is no other sample point in its affine span, and every face of a polytope is exposed. Orthogonally project along the direction of the affine span onto its \(D\)-dimensional perpendicular complement. The tuple collapses to a point of radius \(h\) and its nonface event is exactly containment of this point in the hull of the projected remaining \(n=N-k\) points. By invariance, the conditional failure probability depends only on \(h\), since for each fixed plane the projected law has density proportional to \((1-|y|^2)^\beta\) on \(B^D\), with \(\beta=(k-1)/2\).

Let \(F_d\) be the CDF of the distance \(h\) from the origin to the \(k\)-point affine span. [Bárány–Füredi Proposition 8.1, crediting Miles](https://www.renyi.hu/~barany/cikkek/30.pdf#page=7), gives
\[
 F_d(t)=\frac{\int_0^t x^{D-1}(1-x^2)^A\,dx}{Z},\qquad
 A=\frac{(k-1)(d+1)}2,\qquad
 Z=\int_0^1 x^{D-1}(1-x^2)^A\,dx .                       \tag{1}
\]
Equivalently this follows by affine Blaschke–Petkantschin: the \(k\) slice measures and simplex-volume factor of power \(D\) together scale by \((1-h^2)^{(k-1)(d+1)/2}\), and translation of the affine plane has radius measure \(h^{D-1}\,dh\). Thus the failure probability is the expected hull mass of the \(D\)-dimensional radial probability with density \((1-|y|^2)^A/(|S^{D-1}|Z)\); when computing this mass one can take the projected hull in a fixed \(\mathbb R^D\) and draw the radial test point independently.

Let \(p_d(h)=c_d\int_h^1(1-t^2)^{(d-1)/2}\,dt\), \(c_d=\kappa_{d-1}/\kappa_d\), be the cap mass; it is also the projected law's one-coordinate cap mass. Write \(R_d(h)=(d+1)h p_d(h)/[c_d(1-h^2)^{(d+1)/2}]\). Integration by parts gives \(h\le R_d(h)\le1\) and \(R_d(h)=1+O_{h_0}(1/d)\) uniformly on \(h_0\le h<1\) for any \(h_0>0\).

On the event that the projected hull contains the origin in its interior, decompose it into pyramids with their apex at zero. In a facet at positive distance \(h\), each point \(y\) has \(|y|\ge h\), so the unnormalized radial mass of its pyramid is at most \(h |F|_{D-1} L_d(h)\), with
\[
                       L_d(h)=\int_0^1 t^{D-1}(1-t^2 h^2)^A\,dt.
\]
Indeed pyramid coordinates \(t y\) have Jacobian \(h t^{D-1}\). The missing origin event, by Wendel's formula in dimension \(D\), has probability at most \(e^{-c n}\) here. We upper bound the expected pyramid sum by taking all \(D\)-tuples whose short-side cap is empty, without the origin condition.

For clarity, the affine Blaschke–Petkantschin factor for \(D\) facet vertices is \((D-1)!\) times their simplex volume. The slice mass at height \(h\), before scaling tangential coordinates, is \(c_d(1-h^2)^{(d-1)/2}\). After rescaling by \(\sqrt{1-h^2}\) it has beta shape \(\beta\) in dimension \(D-1\), coordinate variance \(1/(D+2\beta+1)=1/(d+1)\). The mean squared simplex volume in that slice at unit scale is \(D!/[((D-1)!)^2(d+1)^{D-1}]\) by expanding the square of the augmented-column determinant. The square supplies an extra factor \((1-h^2)^{D-1}\). It follows that the expected upper bound for the hull mass is
\[
 \binom nD \frac{D c_d^D}{(d+1)^{D-1}Z}
 \int_0^1 h L_d(h)(1-h^2)^{D(d-1)/2+D-1}(1-p_d(h))^{n-D}\,dh .
\]
This is the weighted version of the usual expected signed-facet volume integral (cf. [Kabluchko–Temesvari–Thäle, Remark 2.12](https://arxiv.org/pdf/1707.02253#page=8)). Changing variable \(B=p_d(h)\) removes one factor \(c_d(1-h^2)^{(d-1)/2}\). The remaining power is \((D-1)(d+1)/2\), so the cap expression and \(h^D L_d(h)/Z=F_d(h)\) give the bound for a specified tuple
\[
 \mathbb P(\text{not a face})
 \ \le\ \mathbb E\!\left[
 F_d(h(B))\,R_d(h(B))^{1-D}\mathbf1_{\{B<1/2\}}\right]+e^{-c n},
 \quad B\sim\operatorname{Beta}(D,n-D+1),\quad h(B)=p_d^{-1}(B).           \tag{2}
\]
Here \(D\binom nD\mathrm B(D,n-D+1)=1\) and the beta variable is the \(D\)-th of \(n\) uniform order statistics.

For any \(\delta\in(0,\alpha)\), the probability that \(B\) lies outside \([e^{-(\alpha+\delta)d},e^{-(\alpha-\delta)d}]\) is \(e^{-\Omega_\delta(d^2)}\) or smaller. At the lower end use the binomial upper-tail union bound \(\binom nD B^D\); at the upper end \(nB\) is exponentially larger than \(D\), so use a binomial Chernoff bound. The integrand in (2) never exceeds \((DZ)^{-1}=e^{O_k(d)}\), since \(F_d(h)\le h^D/(DZ)\) and \(R_d(h)\ge h\). On the good beta interval, \(h\) stays bounded away from 0, and \(h^2\le 1-e^{-2(\alpha+\delta)}+o(1)\), by the cap integral (or its uniform integration-by-parts estimate on compact subintervals of \((0,1)\)). The factor \(R_d(h)^{1-D}\) stays bounded there.

Put \(q(\alpha)=1-e^{-2\alpha}\). For every fixed \(q\in(0,1/k)\), the Laplace principle in (1), with unique unrestricted maximizer \(x^2=1/k\) and maximum on \(x^2\le q\) attained at \(q\), gives
\[
 \frac1d\log F_d(\sqrt q)\longrightarrow -I_k(q),
 \qquad
 I_k(q)=-\frac12\log\frac{q(1-q)^{k-1}}{a_k}.                        \tag{3}
\]
The same conclusion holds when \(q\) tends to a fixed point of this interval by monotonicity and continuity of \(I_k\). Applying (3) in (2) and taking \(\delta\downarrow0\) gives \(\limsup d^{-1}\log\mathbb P(\text{not a face})\le-I_k(q(\alpha))\) if \(q(\alpha)<1/k\). The identity
\[
                I_k(q(\alpha))-k\alpha
                  =-\tfrac12\log\frac{q(\alpha)}{a_k(1-q(\alpha))}
\]
shows that this difference is positive below \(\log b_k\), where \(q(\alpha)<a_k/(1+a_k)<1/k\). A union bound over the at most \(N^k\) tuples proves all \(k\)-point subsets are faces with probability tending to one. Each such face is a simplex, so this also proves the same for all subsets of size less than \(k\).

## 2. Above the threshold: rare near-regular groups of directions

Split the points into two independent halves. The second hull contains \(rB^d\) with probability tending to one whenever \(r^2<q(\alpha)\). Indeed choose \(r'>r\) still satisfying \({r'}^2<q(\alpha)\), and a Euclidean spherical net of mesh less than \(r'-r\) and size \(\exp(O(d))\). In each net direction the chance that the support is below \(r'\) is at most \(\exp[-\lfloor N/2\rfloor p_d(r')]\), with the exponent \(\lfloor N/2\rfloor p_d(r')\) growing exponentially in \(d\). Use a union bound and the 1-Lipschitz support function of a hull in \(B^d\).

Choose \(q\in(0,\min(q(\alpha),1/k))\) with \(I_k(q)<k\alpha\); this is possible by continuity and the identity above, or by \(q\uparrow 1/k\) if \(q(\alpha)\ge1/k\). Set \(\rho=(kq-1)/(k-1)\in(-1/(k-1),0)\). For \(1\le j\le k\), let \(C_j=(1-\rho)I_j+\rho\mathbf1\mathbf1^{\mathsf T}\), set \(J_j=-\tfrac12\log\det C_j\), and note \(J_k=I_k(q)\). The function
\[
 f(t)= t\log(1-\rho)+\log(1+t\rho)
\]
is strictly concave for \(-1\le t\le k-1\), and \(f(-1)=0\). Its chord slope \(f(t)/(t+1)\) strictly decreases. Consequently \(J_j/j\) is strictly increasing in \(j\), and \(J_j<j\alpha\) for every \(j\le k\).

The unit directions in the first half are independent and uniform. Call a \(k\)-tuple good if their Gram entries off the diagonal are all within \(\eta\) of \(\rho\), with a fixed sufficiently small \(\eta>0\). For any fixed \(m\), the joint density of the off-diagonal entries of the Gram matrix of \(m\) independent uniform directions in \(S^{d-1}\) is
\[
            c_{d,m}\det(G)^{(d-m-1)/2}\mathbf1_{\{G\succ0\}},
            \qquad c_{d,m}=d^{O_m(1)}.                         \tag{4}
\]
To see this, condition sequentially on earlier directions. The first \(j-1\) orthogonal coordinates of the \(j\)-th direction have density proportional to \((1-|z|^2)^{(d-j-1)/2}\), with normalizer \(\Gamma(d/2)/[\pi^{(j-1)/2}\Gamma((d-j+1)/2)]\); the transformation to the Gram entries has inverse Jacobian \(\det G_{j-1}^{-1/2}\). The ratio \(1-|z|^2=\det G_j/\det G_{j-1}\) then telescopes in the product. Stirling's formula bounds the normalizers polynomially above and below.

For a pair of tuples sharing \(j\) points, their full Gram determinant is at most the product of the two \(k\)-tuple Gram determinants divided by the common \(j\)-tuple determinant. This follows by the Schur complement on the common block followed by the block determinant inequality for the two remaining groups. Thus for any small \(\epsilon>0\) choose \(\eta\) so (4) gives
\[
 \mathbb P(\text{good tuple})\ge e^{-d(J_k+\epsilon)},\qquad
 \mathbb P(\text{both good with intersection }j)
                 \le e^{-d(2J_k-J_j-\epsilon)}\quad (1\le j<k)
\]
for all large \(d\). The lower bound integrates a fixed positive-volume neighborhood of the positive definite \(C_k\); the upper integrates over a bounded cube, using the determinant bound and continuity at the indicated common blocks. Disjoint tuple events are independent. If \(W\) counts good tuples, the diagonal contribution to \(\operatorname{Var}W/(\mathbb E W)^2\) is at most \((\mathbb E W)^{-1}\to0\), while each overlap-\(j\) contribution is at most a constant times \(N^{-j}e^{d(J_j+3\epsilon)}\to0\) after taking \(\epsilon\) small. Thus there is a good tuple with probability tending to one.

For a good tuple \(R_i U_i\), take convex coefficients proportional to \(R_i^{-1}\). The resulting point has norm at most \(|k^{-1}\sum_{i=1}^k U_i|\), because \(R_i\le1\). This direction average has squared norm at most \(q+\eta\) by the Gram condition. Choose \(\eta\) small enough that \(q+\eta<r^2<q(\alpha)\). The chosen point is in the interior of the independent second hull of background points, so the tuple cannot be a face. This proves the upper side of the theorem.

Finally \(a_k\le1/(2k)\) for \(k\ge2\), by the binomial inequality \((1+1/(k-1))^{k-1}\ge2\). Hence \(b_k\le\sqrt{1+1/(2k)}<1+1/(4k)\). This yields the reversal of the published (2) for every fixed \(k\ge2\). The known fixed-dimensional formulas for beta-polytope face expectations and the Gaussian projected-simplex neighborliness theory concern different outputs or sampling laws.

## Where the original fixed-k estimate fails

On [printed p. 239, following (18)–(20)](https://www.renyi.hu/~barany/cikkek/30.pdf#page=9), the authors choose \(t_0^2=1/(1.1k)\) and \(N\) of exponential rate \(\log(1+1/(4k))\). In the notation of (3), writing \(q_0=10/(11k)\), their \(B_1(t_0)=F_d(t_0)\) has decay rate
\[
 I_k(q_0)=-\tfrac12\log\!\left[\tfrac{10}{11}
  \left(\frac{1-q_0}{1-1/k}\right)^{k-1}\right]
  <\tfrac12\log(11/10)<1/20.
\]
But \(\binom Nk\) has exponential growth rate \(k\log(1+1/(4k))\ge k/(4k+1)\ge 2/9\). Thus even \(\binom Nk B_1(t_0)\) grows exponentially; multiplying by \(\binom{N-k}{s}\) cannot give the required \(o(1)\). This identifies the failure of the stated calculation independently of rounding \(N,s\). It does not concern the article’s separate \(k=1\) bounds.

For the exact polynomial critical scale and its limiting nonface law, see the [companion Poisson-window theorem](barany-furedi-fixed-k-convexity-poisson-window.md).
