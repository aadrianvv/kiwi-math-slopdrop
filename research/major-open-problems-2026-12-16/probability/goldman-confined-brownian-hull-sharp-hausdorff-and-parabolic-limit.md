# Goldman's confined Brownian hull: sharp Hausdorff scale and the local parabolic limit

Let \(K\subset\mathbb R^d\), \(d\ge2\), be a fixed convex body with \(C^2\) boundary and positive principal curvatures. Let \(K_T\) be the convex hull of standard Brownian motion from a fixed interior point, over \([0,T]\), **conditioned to stay in \(K\)**. The results are also valid for a Brownian bridge between fixed interior endpoints with the same confinement. Write \(\phi>0\) for the \(L^2(K)\)-normalized ground state of the Dirichlet operator \(-\Delta\), \(x(u)\) for the point of outer normal \(u\), and \(\kappa(x)\) for Gauss curvature. Put
\[
  p=\frac{d+1}{2},\qquad \alpha=\frac{d-1}{d+1},\qquad
  c_d=\frac{2^{(d+1)/2}\kappa_{d-1}}{d+1},\qquad
  q(u)=\frac{c_d}{2}\frac{|\partial_n\phi(x(u))|^2}{\sqrt{\kappa(x(u))}},
  \qquad q_*=\min_{u\in S^{d-1}}q(u)>0 .
\]
Here \(\kappa_j\) is the volume of the unit \(j\)-ball. Then
\[
 \boxed{\quad
 \frac{d_H(K_T,K)}{\left[\alpha\log T/(q_*T)\right]^{1/p}}
 \ \longrightarrow\ 1
 \quad\text{in conditional probability} .\quad}                       \tag{1}
\]
For the directional deficit \(D_T(u)=h_K(u)-h_{K_T}(u)\), \(T^{1/p}D_T(u)\) has limiting survival function \(e^{-q(u)t^p}\). At any distinct fixed normals these limiting variables are independent. At angular separation \(T^{-1/(d+1)}\) they instead have the joint parabolic limit in §3. These facts also give
\[
 T^{1/p}\int f(u)D_T(u)\,dS(u)\longrightarrow
       \Gamma(1+1/p)\int f(u)q(u)^{-1/p}\,dS(u)
                      \quad\text{in conditional }L^2                    \tag{2}
\]
for every fixed bounded measurable \(f\) and unnormalized spherical area \(dS\). In particular (2) determines the first mean-width deficit.

**Older problem and conditioning.** [Goldman, *Annals of Probability* 26 (1998), §6, p. 1747, (107)–(108)](https://projecteuclid.org/journals/annals-of-probability/volume-26/issue-4/Sur-une-conjecture-de-D-G-Kendall-concernant-la-cellule/10.1214/aop/1022855880.pdf#page=21) studies qualitative circularity of the planar small Brownian hull under conditioning on an exact value of its radial maximum. Here confinement is a positive-probability event. For unit-time motion or bridge from 0 in the ball \(rB^d\), Brownian scaling gives \(T=r^{-2}\) in (1). The same results hold if the radial maximum is restricted to **any fixed natural shell** \(r-c r^3<M\le r\), \(c>0\), as shown in §5; we do not claim a result for a particular version at \(M=r\). For the planar disk, with \(j_{0,1}\) the first positive zero of \(J_0\), (1) gives the unscaled equivalent
\[
 d_H(K_1,r B^2)\ \sim_{\Pr}\ 
        r^{7/3}\left[\frac{\pi}{\sqrt2\,j_{0,1}^{\,2}}\log(1/r)\right]^{2/3}.
\]
The reflecting-wall model of [Chupeau–Bénichou–Majumdar (2015)](https://arxiv.org/abs/1412.2649) is different, as is Gaussian pooling of independent whole paths. The new conclusions concern one continuously sampled, confined path and its exact extreme/support constants, not just qualitative roundness.

## 1. Uniform spectral shift for a finite union of shallow cuts

Let \(D\) be the interior of what remains of \(K\) after removing at most \(k\) caps
\(C_i=\{y\in K:y\cdot u_i>h_K(u_i)-h_i\}\), where \(0\le h_i\le h\) and \(k\) is fixed. Write \(\lambda=\lambda_1(K)\) for the first eigenvalue of \(-\Delta\). Translate so \(0\in\operatorname{int}K\). For \(z\in\partial K\) the removed portion of its radial segment is \(tz\), \(1-b(z)<t\le1\), where \(b=\max_i b_i\) and
\[
 b_i(z)=
 \begin{cases}
 1-\dfrac{h_K(u_i)-h_i}{u_i\cdot z},&u_i\cdot z>h_K(u_i)-h_i,\\
 0,&\text{otherwise}.
 \end{cases}
\]
Uniformly, \(0\le b\le Ch\), its support consists of at most \(k\) boundary patches of radius \(C\sqrt h\), and its tangential derivative has norm at most \(C\sqrt h\) almost everywhere. These follow from the positive-curvature quadratic height bound, the smooth normal map and \(u_i\cdot z\) bounded strictly away from zero wherever \(b_i>0\). The derivative bound holds for the maximum as well, including cuts with touching/overlapping traces; no differentiated ridge is needed.

Choose a fixed smooth collar cutoff \(\psi\) equal to one at zero and zero beyond one, and send \(tz\) to \([t-b(z)\psi((1-t)/\sqrt h)]z\), with the identity off the radial collar. The resulting map \(F=\mathrm{id}+V\) is bi-Lipschitz from \(K\) onto the closure of \(D\), by the strictly increasing radial map and \(\|DV\|_\infty=O(\sqrt h)\). Its derivative is the identity off a set of volume \(O_k(h^{d/2})\). Pull the Dirichlet energy and square norm to \(H^1_0(K)\), writing these bilinear forms \(a_F,m_F\). At the ground state, the expansion of the Jacobian and inverse derivative gives
\[
 \begin{split}
 Q_F&=(a_F-\lambda m_F)(\phi,\phi)\\
    &=\int_K\big[(\operatorname{div} V)(|\nabla\phi|^2-\lambda\phi^2)
                   -2\nabla\phi\cdot DV\,\nabla\phi\big]+O_k(h^{p+1/2})\\
    &=\int_{\partial K} |\partial_n\phi(z)|^2\, b(z)\,z\cdot n(z)\,dS_K(z)
                          +O_k(h^{p+1/2})
      =:\Lambda(C_1,\ldots,C_k)+O_k(h^{p+1/2}).                         \tag{3}
 \end{split}
\]
The second-order error is the squared derivative bound times collar support volume, \(O(h\,h^{d/2})\), since \(\phi\) and its gradient are bounded. The linear integrand is the divergence of \(V(|\nabla\phi|^2-\lambda\phi^2)-2(V\cdot\nabla\phi)\nabla\phi\), by \(\Delta\phi=-\lambda\phi\). On the boundary \(\nabla\phi=(\partial_n\phi)n\) and \(V=-bz\). This integration by parts is valid for Lipschitz \(V\), with the usual trace, and \(\phi\in W^{2,r}(K)\) for every finite \(r\) on this \(C^2\) domain; it does not require the rim of a cut to be smooth.

We check that eigenfunction readjustment has that same smaller error. On the old \(L^2\)-orthogonal complement of \(\phi\), \(a_F-\lambda m_F\) is uniformly coercive in \(H^1_0\), from the unperturbed gap and \(O(\sqrt h)\) operator-form perturbation. For \(w\) in this complement,
\[
 |(a_F-\lambda m_F)(\phi,w)|\le C_k h^{(d+2)/4}\|w\|_{H^1},
\]
by subtracting the unperturbed eigen-equation and using the \(O(\sqrt h)\) coefficient error only on its \(O_k(h^{d/2})\) support. Testing with \(\phi\) gives \(\lambda_1(D)-\lambda\le Q_F/m_F(\phi,\phi)=Q_F+O_k(h^{p+1/2})\). For the normalized new state \(a\phi+w\), completing the square gives the lower bound \(a^2Q_F+c\|w\|_{H^1}^2-O_k(h^{p+1/2})\), decreasing \(c>0\) as needed. Since \(Q_F=O_k(h^p)\), \(a^2=O(1)\), and the upper bound is \(O_k(h^p)\), this first gives \(\|w\|_{H^1}^2=O_k(h^p)\). The mass normalization then gives \(a^2=1+O_k(\sqrt h)\). Therefore
\[
                 \lambda_1(D)-\lambda=\Lambda(C_1,\ldots,C_k)+O_k(h^{p+1/2}).
                                                                          \tag{4}
\]
The exact functional \(\Lambda\) is additive on disjoint boundary traces of the caps. In local radial coordinates the Jacobian is \(t^{d-1}z\cdot n(z)\). In particular, when all cap patches approach the same \(x\in\partial K\), \(\Lambda=|\partial_n\phi(x)|^2|\bigcup_i C_i|+o(h^p)\), by continuity of the normal derivative and \(0\le b\le Ch\). For a single cap with depth \(h\),
\[
             \tfrac12\Lambda(C(u,h))=q(u)h^p(1+o(1))                    \tag{5}
\]
uniformly over \(u\), by the uniform quadratic graph of \(\partial K\) at \(x(u)\). The tangent integral \(\int[1-\mathrm{II}_{x(u)}(w,w)/2]_+\,dw\) is \(c_d/\sqrt{\kappa(x(u))}\).

## 2. Interpreting eigenvalues as cap-avoidance probabilities

The event that all tested caps are avoided is confinement in the intersection of their complementary halfspaces with \(K\). Boundary-only touches do not change the probabilities: the maximum in any fixed linear direction has an atomless law (also for the bridge), and contact of \(\partial K\) at a time strictly before \(T\) forces immediate crossings of an outer supporting plane by the strong Markov property. Boundary contact at exactly \(T\) has probability zero for motion, or is excluded by the interior terminal point for a bridge.

Write \(P_{T,K}\) for the conditioned path law. The survival probability for the cut body is the killed heat semigroup applied to \(1\), with exponent \(-T\lambda_1(D)/2\); for a bridge take the killed transition density divided by the free density. The leading coefficients are respectively \(\phi_D(x)\int_D\phi_D\) and \(\phi_D(x)\phi_D(y)\) before the free-density division. They converge to the corresponding \(K\) coefficients as \(h\to0\), uniformly over the cap lists. Indeed \((1-Ch)K\subset\overline D\subset K\), so eigenvalue monotonicity supplies a uniform gap and \(\lambda_1(D)\to\lambda\). The normalized positive eigenfunctions extended by zero to \(K\) converge in \(H^1_0(K)\) by the gap. Interior elliptic estimates on fixed neighborhoods then give pointwise convergence at the fixed endpoints. The spectral remainder is uniform: for motion smooth the starting point by the killed heat kernel at time 1, whose \(L^2\) norm is bounded by the free Gaussian heat kernel, and apply the gap to the remaining semigroup; for a bridge do this at both endpoints. Thus whenever \(h\to0\) and \(T h^{p+1/2}\to0\),
\[
       P_{T,K}(\text{all listed caps avoided})
          =(1+o(1))\exp[-T\Lambda(C_1,\ldots,C_k)/2],                    \tag{6}
\]
with a **relative** uniform error for each fixed maximum number of caps. In particular disjoint boundary traces give pairwise probability ratios tending uniformly to one. For a single cap, (4)–(5) and the uniform heat bound give \(P_{T,K}(D_T(u)\ge h)\le C e^{-c T h^p}\) for all small fixed \(h\) as well, without the assumption \(Th^{p+1/2}\to0\); for larger \(h\) use monotonicity and the deterministic diameter bound. This gives uniform bounds of every positive moment on \(T^{1/p}D_T(u)\).

## 3. The local process of support deficits

Put \(h=T^{-1/p}\). At a fixed \(u\), let \(Q\) be the positive matrix of the second fundamental form at \(x(u)\) on \(u^\perp\). For \(z\in u^\perp\), define \(u_T(z)=(u+\sqrt h\,z)/|u+\sqrt h\,z|\). Let \(\Pi\) be a Poisson process on \(u^\perp\times[0,\infty)\) of intensity \(\tfrac12|\partial_n\phi(x(u))|^2\,dw\,ds\). Then the finite-dimensional laws of \(D_T(u_T(z))/h\) converge to those of
\[
           Y(z)=\inf_{(w,s)\in\Pi}
                     \left[s+\tfrac12(w-Q^{-1}z)\cdot Q(w-Q^{-1}z)\right].
                                                                         \tag{7}
\]
For the proof use \(x(u)+\sqrt h\,w-h t u\) as local coordinates. The body becomes \(t\ge w\cdot Qw/2+o(1)\); the second-order support expansion is
\(h_K(u_T(z))-x(u)\cdot u_T(z)=h\,z\cdot Q^{-1}z/2+o(h)\), obtained by maximizing \(z\cdot w-w\cdot Qw/2\) in the uniformly bounded window. A cut at depth \(h\,a\) therefore removes
\(t<a+z\cdot w-z\cdot Q^{-1}z/2+o(1)\). After shifting \(s=t-w\cdot Qw/2\), cap-union volume divided by \(h^p\) converges to the volume of the union of subgraphs in (7) of height limit \(a\); all graphs have uniformly bounded supports for fixed \(z,a\), and their boundaries are Lebesgue-null. Equations (3) and (6) give the limiting joint survival probabilities, the Poisson void probabilities in (7). This is a finite-dimensional assertion, not a pathwise Poisson representation of boundary visits.

A single direction gives (5) with \(a=t\). Distinct fixed directions have disjoint shrinking boundary patches, so their limiting deficits are independent by (6). The uniform higher moment bounds from §2 and bounded convergence off the null diagonal in the spherical covariance integral yield (2).

## 4. The maximal deficit

Set \(H_T=[\alpha\log T/(q_*T)]^{1/p}\). Because both sets are compact convex and nested, \(d_H(K_T,K)=\sup_u D_T(u)\). For \(h=(1+\varepsilon)H_T\), use a spherical net of mesh \(\delta\sqrt h\). If a cap at \(u\) of depth \(h\) is avoided, some net direction \(v\) has an avoided cap of depth \((1-\eta)h\), with \(\eta>0\) arbitrarily small and \(\delta\) fixed sufficiently small depending on \(\eta,K\). Indeed for every \(y\) in that smaller cap, \(|y-x(v)|\le C\sqrt h\), and \(h_K(u)-u\cdot x(v)\le C|u-v|^2\) by the uniform support expansion. Then
\(h_K(u)-u\cdot y\le(1-\eta)h+C\delta h+C\delta^2 h<h\).
The net count is \(O_\delta(h^{-(d-1)/2})=T^{\alpha+o(1)}\). Equations (5)–(6) bound each probability by \(T^{-\alpha (1+\varepsilon)^p(1-\eta)^p+o(1)}\). Choose \(\eta\) small so the union probability tends to zero.

For \(h=(1-\varepsilon)H_T\), fix an open spherical patch where \(q(u)\le q_*+\eta\). It exists by continuity, even if the minimizing direction is isolated. Pack \(\asymp h^{-(d-1)/2}\) directions there, separated by \(C\sqrt h\) with \(C\) sufficiently large that their depth-\(h\) caps have disjoint boundary traces, using the uniformly invertible Gauss map. For small \(\eta\), (5)–(6) make the expected count of avoided caps diverge: \((q_*+\eta)(1-\varepsilon)^p<q_*\). By (6), the pair probabilities are uniformly \((1+o(1))\) times the products, so the count has variance at most its mean plus \(o(1)\) times its squared mean. There is an avoided cap with probability tending to one. This proves (1); the error \(T h^{p+1/2}\) indeed tends to zero at both logarithmic thresholds.

## 5. Relation to the small-round-hull conditioning

In the unit ball \(\kappa(x)=1\) and Rellich's identity gives \(|\partial_n\phi|^2=2\lambda/(d\kappa_d)\), constant. For \(M_T=\max_{t\le T}|B_t|\) and fixed \(c>0\), the ball heat asymptotic gives
\(\Pr(M_T\le1-c/T)/\Pr(M_T\le1)\to e^{-\lambda c}\), also for a bridge from 0 to 0. Keep the cap planes fixed relative to the unit ball, and also compute their avoidance under \(M_T\le s=1-c/T\). On scaling \(sB^d\) up to \(B^d\), the depths become \((h_i-c/T)_+/s\) and the time becomes \(T/s^2\). For a fixed number of caps the exact radial collar integral in (3) changes by \(O(h^{(d-1)/2}/T)\): the pointwise radial depths change by \(O(1/T)\) on the same \(O(h^{(d-1)/2})\)-area union of slightly enlarged patches. This changes the exponent by \(o(1)\), including the time factor \(s^{-2}\); (4)'s error is still \(o(1)\) in the exponent at all test scales above. Hence the same relative cap avoidance probability (6) holds under \(M_T\le s\) and under \(M_T\le1\). Subtracting the two joint probabilities and dividing by the shell probability preserves (6), since \(1-e^{-\lambda c}>0\). The same arguments then give (1), (2) and (7) in that shell (the moment bound follows also by dividing the upper bound under confinement by the limiting positive shell fraction). Scaling back to unit time gives \(r-c r^3<M\le r\) and the stated disk constant.
