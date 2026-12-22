# Poisson critical window for every fixed \(k\) in the Bárány–Füredi ball model

This gives the polynomial scale, exact limiting probability and rare nonfaces for every fixed \(k\ge2\) in [Bárány–Füredi (1988), §2, printed p. 232](https://www.renyi.hu/~barany/cikkek/30.pdf#page=2). It extends the fixed-\(k\) exponential threshold and complements the separate \(k=1\) window. The paper's asserted high-probability clause (2) is false for every fixed \(k\ge2\), as already follows from the exponential threshold; the theorem below is a sharper replacement in exactly their uniform-ball sampling model.

**Theorem.** Fix \(k\ge2\). Define
\[
 a=\frac{(k-1)^{k-1}}{k^k},\quad b=\sqrt{1+a},\quad
 q_*=\frac{a}{1+a},\quad m=\frac1a-(k-1),\quad
 \gamma=\frac{1+3m}{2(k+m)}.
\]
Let \(N/(b^d d^\gamma)\to C\in(0,\infty)\), let \(X_1,\ldots,X_N\) be independent uniforms in \(B^d\), and set \(n=N-k,\ D=d-k+1\). For a \(k\)-set \(S\) of indices write \(h_S=\operatorname{dist}(0,\operatorname{aff}(X_i:i\in S))\); let \(I_d\) be the set of \(k\)-sets not defining faces of the sample hull. Put
\[
 \begin{split}
 f(q)&=\tfrac12\big[\log q+(k-1)\log(1-q)\big],
 &w(q)&=q^{-(k+1)/2}(1-q)^{(k-1)/2},\\
 L_k(q)&=\sqrt{\frac{|f''(1/k)|}{2\pi}}\,
                 \frac{w(q)}{w(1/k)f'(q)},\quad 0<q<1/k,
 &\Lambda_k(C)&=\frac{L_k(q_*)}{k!}
          \left(\frac{e}{\sqrt{2\pi a}}\right)^{m} C^{\,k+m}.
 \end{split}
\]
Write \(p_d\) for the uniform ball cap mass at height \(h\) and define \(h_d(\tau)=p_d^{-1}(\tau d/n)\) for any fixed \(\tau>0\) and large \(d\). Then
\[
 \mathbb E\big|I_d\ \triangle\ \{S:h_S<h_d(e^{-1})\}\big|\longrightarrow0,
 \qquad |I_d|\ \xrightarrow{\rm law}\ \operatorname{Poisson}(\Lambda_k(C)),
 \qquad \mathbb E|I_d|\longrightarrow\Lambda_k(C).
\]
In particular the probability of \(k\)-convexity tends to \(\exp[-\Lambda_k(C)]\). That probability tends to 1 or 0 if \(N/(b^d d^\gamma)\to0\) or \(\infty\), respectively. The scope is fixed \(k\), not \(k\) growing with \(d\).

## 1. Endpoint and cap saddle

By the affine Blaschke–Petkantschin formula, equivalently the known [Miles formula as in Bárány–Füredi Proposition 8.1](https://www.renyi.hu/~barany/cikkek/30.pdf#page=7), the distribution function of \(h_S\) is
\[
 F_d(h)=\frac{\int_0^h t^{D-1}(1-t^2)^A\,dt}{Z_d},\quad
 A=\tfrac12(k-1)(d+1),\quad Z_d=\int_0^1t^{D-1}(1-t^2)^A\,dt.
\]
In \(q=t^2\) the integrand is \(e^{df(q)}w(q)/2\). A quadratic Laplace expansion at the unique interior maximum \(1/k\) for the denominator and an endpoint expansion for the numerator give, uniformly in compact subintervals of \((0,1/k)\),
\[
 F_d(\sqrt q)\sim d^{-1/2} L_k(q)\exp\{d[f(q)-f(1/k)]\}.                  \tag{1}
\]
For the endpoint expansion, put \(q-t=u/d\) in the \(q\)-coordinate numerator; the local limit is \(e^{-f'(q)u}\) and its integral is \(1/f'(q)\). Exponential gaps discard the region away from the endpoint and from the denominator maximizer. The possible weight singularity at zero does not change this: restrict first to a fixed small positive coordinate and bound the dropped integral by the explicit \(t^{D-1}\) integral, with exponentially smaller rate. The denominator Gaussian normalization follows from \(f''(1/k)=-k^3/[2(k-1)]\).

With \(c_d=\kappa_{d-1}/\kappa_d\sim\sqrt{d/(2\pi)}\), where \(\kappa_j=|B^j|\), put
\[
 R_d(h)=\frac{(d+1)h p_d(h)}{c_d(1-h^2)^{(d+1)/2}}.
\]
Integration by parts gives \(h\le R_d(h)\le1\) and, uniformly on compact \(h\)-intervals in \((0,1)\),
\[
 R_d(h)=1-\frac{1-h^2}{(d+3)h^2}+O(d^{-2}),\qquad
 p_d(h)\sim\frac{(1-h^2)^{(d+1)/2}}{h\sqrt{2\pi d}}.                 \tag{2}
\]
For fixed \(\tau>0\), put \(q_d=h_d(\tau)^2\); the cap formula first gives \(q_d\to q_*\), then
\[
 \frac d2\log\frac{1-q_d}{1-q_*}
      =(\tfrac32-\gamma)\log d+\log\!\left(\frac{\tau\sqrt{2\pi a}}{C}\right)+o(1).
\]
Since \(2(1-q_*)f'(q_*)=m\), \(f(1/k)-f(q_*)=k\log b\), and \((k+m)\gamma=(1+3m)/2\), (1) implies
\[
 \binom Nk F_d(h_d(\tau))\longrightarrow K_k(C)\tau^{-m},\qquad
 K_k(C)=\frac{L_k(q_*)}{k!}(2\pi a)^{-m/2} C^{\,k+m}.                \tag{3}
\]
This holds uniformly for \(\tau\) in compact positive intervals.

## 2. Exact weighted pyramid mean

Project along the \(k\)-tuple's span. Its affine span collapses to a point of radius \(h_S\) in dimension \(D\), and the independent projected cloud of \(n\) points has beta density proportional to \((1-|y|^2)^\beta\), \(\beta=(k-1)/2\). The tuple is a nonface exactly when that point is in the projected hull, by strict separation and general position. The probability of this event is the mean hull mass of the radial density \((1-|y|^2)^A/(|S^{D-1}|Z_d)\). This can be computed without conditioning on tuple orientation because the projected cloud's law is rotationally invariant in every such plane.

The origin lies inside the projected hull except with probability \(e^{-\Omega(n)}\), by Wendel's formula. On origin containment, integrate the radial density over the facet pyramids. Drop the origin event in the pyramid sum by allowing all \(D\)-tuples with empty short cap. This changes the expected mass by at most \([1+\binom nD]e^{-\Omega(n)}\): outside origin containment each candidate pyramid has probability mass at most 1. The error remains negligible after multiplying by \(\binom Nk\).

At facet height \(h>0\) the facet is a scaled simplex in a plane. The primary interpretation of its contribution is as follows. Let \(Y_1,\ldots,Y_D\) have beta shape \(\beta\) in \(B^{D-1}\), tilted jointly by the squared volume of their simplex, and independently take uniform barycentric coordinates \((\lambda_1,\ldots,\lambda_D)\) on the standard simplex. Set \(U=\sum_i\lambda_iY_i\). A uniformly sampled point in the facet has squared norm \(h^2+(1-h^2)|U|^2\). With
\[
 L_d^{(0)}(h)=\int_0^1 t^{D-1}(1-t^2h^2)^A\,dt,
\]
let \(T_d(h)\) be the average, over this tilted simplex and the barycentric point, of
\[
 \frac{\int_0^1 t^{D-1}[1-t^2(h^2+(1-h^2)|U|^2)]^A\,dt}{L_d^{(0)}(h)}.    \tag{4}
\]
In particular \(0\le T_d(h)\le1\). The volume square comes from one facet-volume factor in the affine Blaschke–Petkantschin Jacobian and the other in the pyramid integration. The scaled slice's unnormalized measure contributes \(c_d(1-h^2)^{(d-1)/2}\) per point. The squared simplex supplies a scaling factor \((1-h^2)^{D-1}\) and its unit-scale expectation is \(D!/[((D-1)!)^2(d+1)^{D-1}]\) by the square of the augmented-column determinant: the scaled beta slice has tangential coordinate variance \(1/(d+1)\).

In the resulting integral for the mean, change variable \(B=p_d(h)\). The remaining power of \(1-h^2\) after differentiation is \((D-1)(d+1)/2\); use (2), \(h^D L_d^{(0)}(h)/Z_d=F_d(h)\), and \(D\binom nD\mathrm B(D,n-D+1)=1\). As in the weighted-facet upper bound for the exponential threshold, but now with (4) retained, one obtains the exact main term
\[
 \mathbb E|I_d|
   =\binom Nk\mathbb E\left[F_d(h(B)) R_d(h(B))^{1-D} T_d(h(B))
               \mathbf1_{\{B<1/2\}}\right]+o(1),
 \quad B\sim\operatorname{Beta}(D,n-D+1),\quad h(B)=p_d^{-1}(B).           \tag{5}
\]
This is a weighted form of the standard [signed facet formula, e.g. Kabluchko–Temesvari–Thäle, Remark 2.12](https://arxiv.org/pdf/1707.02253#page=8).

**Barycentric correction.** Under the tilted simplex law in (4), \(d|U|^2\to2\) in probability. To verify it, whiten the augmented columns as \(V_i=(\sqrt{d+1}Y_i,1)\in\mathbb R^D\), so \(\mathbb E V_i V_i^{\mathsf T}=I_D\). Relative to the original independent law, the tilted marginal on \(r\) distinct columns, for \(1\le r\le4\), has density
\[
             \frac{\det([\langle V_i,V_j\rangle]_{i,j\le r})}{(D)_r}.
\]
Indeed, conditional on them, integrate the remaining columns' squared determinant after projecting onto their orthogonal complement, giving \((D-r)!\) times their squared column volume. This density is uniformly bounded for fixed \(r\) by Hadamard, since \(|V_i|^2\le d+2\) and \(D=d-k+1\).

Write \(O_{ij}=Y_i\cdot Y_j\). Under independence before tilting, \(\mathbb E|O_{ij}|^p=O_p(d^{-p/2})\) for \(i\ne j\) by the one-coordinate sphere moments and radii at most one. Under the tilt,
\[
 \mathbb E O_{12}^2=O(d^{-1}),\quad
 |\mathbb E O_{12}O_{13}|=O(d^{-5/2}),\quad
 |\mathbb E O_{12}O_{34}|=O(d^{-4}).
\]
The first bound uses the bounded marginal. For the other two expand the determinant with entries \(Y_i\cdot Y_j+1/(d+1)\), up to a bounded overall factor. A term surviving each independent \(Y_i\mapsto -Y_i\) must give odd selected dot-degree at each endpoint of odd degree in the observable. Any such index in a permutation term has two off-diagonal incidences, so exactly one must be a selected dot and one a constant \(1/(d+1)\). For \(O_{12}O_{13}\) this forces at least one dot and one constant in the determinant. For \(O_{12}O_{34}\) it forces two dots and two constants. Hölder and the dot moment bound give the claimed orders, including any repeated dot factors.

Uniform barycentric coordinates are normalized independent exponentials. Thus \(d\sum\lambda_i^2\to2\); each fourth-order mixed barycentric moment is \(O(D^{-4})\). The tilted marginal norm deficit has mean \(O(d^{-1})\) by the bounded marginal and the beta radius law, so \(d\sum \lambda_i^2(1-|Y_i|^2)\to0\) in mean. The second moment of \(d\sum_{i\ne j}\lambda_i\lambda_j O_{ij}\) is bounded by a constant times
\(d^2D^{-4}[D^2d^{-1}+D^3d^{-5/2}+D^4d^{-4}]=o(1)\).
This proves the barycentric claim.

Uniformly for \(h\) in compact neighborhoods of \(\sqrt{q_*}\) below \(1/\sqrt{k}\), the probability density proportional to \(t^{D-1}(1-t^2 h^2)^A\) in (4) concentrates at \(t=1\). Its logarithmic derivative is at least \(c d\) on \(0<t\le1\), by \(h^2<1/k\) with a fixed margin. Consequently the factor
\[
       \left[1-\frac{t^2(1-h^2)|U|^2}{1-t^2 h^2}\right]^A
\]
converges in probability to \(e^{-(k-1)}\), uniformly there; it is bounded between zero and one. This proves \(T_d(h)\to e^{-(k-1)}\). At \(h^2\to q_*\), (2) gives \(R_d(h)^{1-D}\to \exp[(1-q_*)/q_*]\), so their product tends to \(e^m\).

Finally \(n B/d\to1\) in probability; (3) therefore identifies the limit of the integrand in (5), multiplied by \(\binom Nk\), as \(K_k(C)e^m\). Uniform integrability can be checked as follows. On a fixed compact height interval about \(\sqrt{q_*}\), \(|d\log F_d(h)/d\log p_d(h)|\) is bounded by some fixed \(M\), since \(F'_d/F_d=O(d)\) by integrating on a height interval of length \(1/d\) just below \(h\), and \(p_d/|p_d'|=O(1/d)\). Hence
\(F_d(h(B))/F_d(h_d(1))\le\max(1,(d/(n B))^M)\) there. The latter has a uniform moment strictly larger than one by the inverse beta moments, and \(R_d(h)^{1-D}\) is bounded there. Off that compact interval the beta order statistic needs an exponential relative deviation, which has probability \(e^{-\Omega(d^2)}\) or smaller by a binomial tail bound. The scaled integrand there is at most \(\binom Nk/(D Z_d)=e^{O(d)}\), using \(R_d(h)\ge h\) and \(T_d\le1\). This proves
\[
                            \mathbb E|I_d|\longrightarrow K_k(C)e^m.   \tag{6}
\]

## 3. Conditional absorption and matching of the nonfaces

For any sequence \(r=r_d\to \sqrt{q_*}\) with \(n p_d(r)/d\to\tau>e^{-1}\), the point \(r e_1\) belongs to the projected beta hull with probability tending to one. Here is the Gaussian cone argument in the projected dimension, to make its invariance under the projection explicit. For projected points \(Y_i=(u_i,V_i)\), use the longitudinal mark \(b_i=\gamma_d(r-u_i)\) with \(\gamma_d=d r/(1-r^2)\). By (2), \(n\mathbb P(b_i\le b)/d\to\tau e^b\) uniformly on bounded \(b\)-intervals. On any fixed band \([-L,L]\), there are \(O(d)\) points with high probability. Conditional on the \(b_i\), the transverse vectors can be written
\[
 V_i=\sqrt{1-u_i^2}\,T_i G_i/\|G_i\|,\qquad
 T_i^2\sim\operatorname{Beta}((D-1)/2,\beta+1),
\]
with independent Gaussian rows \(G_i\in\mathbb R^{D-1}\) and independent \(T_i\). Uniformly over that band \(T_i=1+o_{\mathbb P}(1)\) and \(\|G_i\|/\sqrt d=1+o_{\mathbb P}(1)\) by the beta and chi-square exponential tails and union bounds. Wendel gives that the origin is in the background hull with high probability. Any strict separator then has positive longitudinal coefficient and, on normalizing it to \(1\), would for some rescaled transverse \(v\) imply \(G_i\cdot v<b_i+\epsilon\) throughout the band, with high probability for any fixed \(\epsilon>0\).

Set \(Q=\{z\ge0:\sum_i(b_i+\epsilon)z_i\le0\}\). A nonzero \(z\in Q\cap\ker G^{\mathsf T}\) rules out those strict inequalities. Conditionally on the marks the kernel is Haar of codimension \(D-1\) when the band has enough rows. The statistical dimension of \(Q\), divided by \(d\), tends in probability to
\[
 \inf_{\lambda\ge0}\ \tau\int_{-L}^L e^s\,\mathbb E(H-\lambda(s+\epsilon))_+^2\,ds,
\]
where \(H\) is standard normal. Indeed the polar is \(\mathbb R_-^M+\mathbb R_+(b+\epsilon)\) with \(M\) rows; use the corresponding Gaussian squared-distance infimum. The empirical sum over marks and independent auxiliary real Gaussians converges on compact \(\lambda\)-intervals by a finite mesh, variance \(O(1/d)\) after normalization, and a tight Lipschitz bound from the first Gaussian moment. A fixed negative subband with auxiliary Gaussians nonnegative makes the criterion coercive uniformly with high probability, and comparison with its value at zero supplies uniform integrability. This also justifies taking conditional expectation in the auxiliary Gaussians. The full integral is \(2\tau e^{-\epsilon}\lambda^2e^{1/(2\lambda^2)}\) for \(\lambda>0\), with minimum \(\tau e^{1-\epsilon}>1\) when \(\epsilon\) is small. A sufficiently large finite \(L\) retains a minimum \(>1\), by coercivity on a negative subband, exclusion of a neighborhood of zero using large positive \(s\), and uniform monotone convergence on the remaining compact \(\lambda\)-interval. The [conic Crofton formula](https://arxiv.org/pdf/1303.6672) and the [intrinsic-volume variance bound \(\operatorname{Var} V_Q\le2\delta(Q)\), Theorem 4.5](https://arxiv.org/pdf/1308.5265), then give intersection with probability tending to one since \(\delta(Q)>d(1+c)\) and \(M=O(d)\) with high probability. This uses the conditional Haar kernel before combining with the unconditionally high-probability normalization events, not conditional independence of those events. This proves conditional absorption.

Let \(\mathcal J_d=\{S:h_S<h_d(e^{-1})\}\); by (3), \(\mathbb E|\mathcal J_d|\to \Lambda_k(C)=K_k(C)e^m\). For fixed \(t\in(0,\Lambda_k(C))\), let \(r_d=F_d^{-1}(t/\binom Nk)\). Monotone inversion in (3) gives \(n p_d(r_d)/d\to e^{-1}(\Lambda_k(C)/t)^{1/m}>e^{-1}\). Thus the probability that a fixed \(k\)-tuple remains a face conditionally on distance \(r_d\) tends to zero. Since \(F_d(h_S)\) is uniform, integrate this conditional probability over \(0<t<\binom Nk F_d(h_d(e^{-1}))\) to obtain \(\mathbb E|\mathcal J_d\setminus I_d|\to0\) by bounded convergence (extend by zero outside the integration range). Equation (6) then gives the same for \(I_d\setminus\mathcal J_d\).

## 4. Poisson law for the low-distance tuples

Conditional on \(h_S<h_d(e^{-1})\), the affine span distance tends to \(\sqrt{q_*}\) in probability by (1). Given its affine plane, the \(k\) rescaled coordinates in its unit \((k-1)\)-ball have density proportional to their simplex volume to power \(D\), by affine Blaschke–Petkantschin. This probability concentrates on arbitrarily small neighborhoods of the regular maximum simplex shapes. Indeed the squared augmented determinant equals \(k\) times the determinant of their centered covariance sum, whose trace is at most \(k\). The arithmetic–geometric mean bound is sharp only if their centroid is zero, each point has unit norm, and the covariance sum is scalar, which forces the regular Gram matrix. Compactness gives a volume gap away from its maximum set, and positive-volume neighborhoods just inside the ball have simplex volumes arbitrarily near maximum. Thus the original points have radial norms tending to one and their directional Gram matrix tending to the positive definite equicorrelation matrix \(C_k\) with off-diagonal \(\rho=(kq_*-1)/(k-1)<0\).

Keep only tuples of \(\mathcal J_d\) whose directional Gram is in a fixed small tolerance of \(C_k\). The expected number discarded tends to zero. Put \(C_j=(1-\rho)I_j+\rho\mathbf1\mathbf1^{\mathsf T}\) and \(J_j=-\tfrac12\log\det C_j\). Then \(J_k=k\log b\), and \(J_j<j\log b\) for every \(j<k\), by strict concavity of \((j-1)\log(1-\rho)+\log(1+(j-1)\rho)\) as a function of \(j-1\) and its value 0 at \(j-1=-1\).

For two retained tuples sharing \(j\) points, their full Gram determinant is bounded by the product of their two tuple Gram determinants divided by their common Gram determinant, by Schur complementation. As a reminder, the off-diagonal Gram entries of any fixed number \(l\) of independent uniform spherical directions have density proportional to \(\det G^{(d-l-1)/2}\) on positive definite correlation matrices, with a polynomially bounded prefactor. This follows by successively taking the first \(i-1\) orthogonal coordinates of the \(i\)-th direction; the Jacobians \(\det G_{i-1}^{-1/2}\) and the ratios \(\det G_i/\det G_{i-1}\) telescope. For the retained events in an overlap, this density and the determinant bound give probability at most \(e^{-d(2J_k-J_j-\epsilon)}\), with arbitrarily small fixed \(\epsilon>0\) after choosing the tolerance sufficiently small. Summing over \(O(N^{2k-j})\) pairs gives \(o(1)\) using \(J_j<j\log b\).

The retained tuple indicators have a dependency graph consisting of overlaps of vertex sets. Their sum has bounded mean tending to \(\Lambda_k(C)\). Each marginal is \(O(N^{-k})\) by (3); the sum of products of marginals over dependent pairs is \(O(N^{-1})\), and the sum of joint probabilities over distinct dependent pairs is \(o(1)\) as above. The [Arratia–Goldstein–Gordon Poisson approximation, Theorem 1](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf#page=2) gives the Poisson limit. Removing the Gram cutoff does not change it, by the discarded expectation; matching the nonfaces in §3 transfers it to \(I_d\).

Almost surely all sample subsets are in general position, so all \(k\)-tuples are faces exactly when the sample is \(k\)-convex. Heredity under deletion and comparison with fixed \(C\downarrow0\) or \(C\uparrow\infty\) give the two off-window limits.
