# The König–Koldobsky surface-area comparison fails in every dimension \(d\ge3\)

Research draft, 18 December 2026. The counterexamples are origin-symmetric, positively curved \(C^\infty\) bodies of revolution. Both can be arbitrarily close to the unit ball in \(C^2\) radial norm.

[König–Koldobsky, *On the maximal perimeter of sections of the cube*, 2018 preprint, §1 p. 2 and §4](https://arxiv.org/pdf/1806.08659#page=2) ask whether inequalities between the surface areas of all corresponding central hyperplane sections of two origin-symmetric convex bodies imply the same inequality between their full surface areas. Their cube comparison is negative in dimensions \(d\ge14\). [Gardner's September 2026 update, pp. 12–13](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=12) records that threshold, alongside the distinct isomorphic problem. This is the surface-area comparison, not the classical volume Busemann–Petty problem or a numbered single-body question of Busemann and Petty.

**Theorem.** For each \(d\ge3\) and every fixed section dimension \(2\le k\le d-1\), there are origin-symmetric smooth positively curved convex bodies \(K,L\) in \(\mathbb R^d\), arbitrarily \(C^2\)-close radially to the unit ball, such that
\[
 \mathcal H^{k-1}(\partial K\cap S)<\mathcal H^{k-1}(\partial L\cap S)
    \quad\text{for every }S\in\operatorname{Gr}(d,k),\qquad
 \mathcal H^{d-1}(\partial K)>\mathcal H^{d-1}(\partial L).                 \tag{1}
\]
For \(k=d-1\), this answers the original comparison negatively in every dimension where it is nontrivial. The examples can depend on \(k\). No counterexample is claimed in a fixed higher-derivative neighborhood.

## 1. Linearized weights and the tame-free inverse needed here

Use invariant probability measures on spheres, the Grassmannian and the incidence fibers. Put \(n=d-1,\ m=k-1,\ s=m/2\). For radial function \(r\), write \(\mathcal S(r)\) for the total surface area divided by \(|\mathbb S^{d-1}|\) and \(\mathcal P(r)(S)\) for the section perimeter divided by \(|\mathbb S^{k-1}|\). On \(V=S\cap\mathbb S^{d-1}\) the radial area element is \(r^{m-1}(r^2+|\nabla_Vr|^2)^{1/2}\). Differentiating and integrating by parts on \(V\) gives
\[
 T_r f(S)=D\mathcal P(r)f(S)=\int_V w_{m,r}(S,x)f(x),\qquad
 w_{m,r}=r^{m-1}\left[\frac{mr-\operatorname{tr}B}{D}
                      +\frac{r|b|^2+B[b,b]}{D^3}\right],                  \tag{2}
\]
where \(b=\nabla_Vr,\ B=\nabla_V^2r,\ D=(r^2+|b|^2)^{1/2}\). The same formula for \(V=\mathbb S^{d-1}\) with \(n\) instead of \(m\) defines \(w_{n,r}\), so \(D\mathcal S(r)f=\langle w_{n,r},f\rangle\). In particular (2) is smooth in the first two radial jets and linear in the Hessian.

Write \(Ff(S)=\int_V f\). The squared singular values of \(F\) on even degree \(2j\) are
\[
 \lambda_{2j}=\frac{(1/2)_j((d-k)/2)_j}{((d-1)/2)_j(k/2)_j}
                 \asymp (1+j)^{-m}.
\]
This is the zonal harmonic calculation in [the companion Gardner proof, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/geometry/gardner-central-section-perimeters-generic-local-uniqueness.md). The rotation Casimir has the same eigenvalue on each source harmonic space and on its image. Define \(F^\dagger\) as the inverse on the normalized orthogonal image families and zero on their complement. Thus \(F:L^2\to H^s\), \(F^\dagger:H^{j+s}\to H^j_{\rm even}\) for all \(j\), and \((F^\dagger)^*:H^j_{\rm even}\to H^{j-s}\) on the target. They intertwine rotations, and \(F^\dagger F=I\) on even source functions. All Sobolev norms here can use the rotation Casimir. Constants and averages are preserved by \(F,F^\dagger\).

On the even source let \(A_r=F^\dagger T_r\). We need that \(A_1=mI\), that \(A_r\) is invertible for \(r\) sufficiently \(C^2\)-close to 1, and that its inverse and adjoint inverse preserve smoothness. Here are the estimates, also used in [the Rusu companion, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/geometry/rusu-nonball-exact-central-section-perimeters.md). If \(M_S\) is the projection matrix, write \(b=(I-xx^\top)M_S\nabla r\), \(\operatorname{tr}B=\operatorname{tr}(M_S\nabla^2r)\) and \(B[b,b]=b^\top\nabla^2r\,b\), with the sphere Hessian extended by zero radially. This extends the weight in (2) smoothly in the matrix variable. Take a cut-off Fourier series in a fixed matrix box. Its coefficients for the difference from the constant weight \(m\) decay, in the supremum norm of coefficient functions of \(x\), as \(C_N(1+|\nu|)^{-N}\|r-1\|_{C^2}\) for every \(N\), by differentiating only in the matrix variable. Apply \(F:L^2\to H^s\), multiply by the matrix exponential (polynomial multiplier norm growth in \(\nu\)), then apply \(F^\dagger:H^s\to L^2\) and sum. This proves
\[
             \|A_r-mI\|_{L^2_{\rm even}\to L^2_{\rm even}}
                      \le C\|r-1\|_{C^2}.                                 \tag{3}
\]
Rotation commutators give the same estimate with the weight differentiated along the simultaneous rotation of the two variables. Consequently for fixed smooth \(r\) the commutators at every finite order are \(L^2\)-bounded. Rotation difference quotients in \(A_rf=g\) give \(f\in H^1\) for \(g\in H^1\), by the uniform low-norm inverse bound. Moving any order-\(j\) rotation word past \(A_r\) introduces only lower-order rotation derivatives of \(f\); their \(H^1\) bounds use one further commutator, so the same argument proves \(f\in H^{j+1}\) successively. It applies also to \(A_r^*\), because the rotation generators are skew-adjoint and taking adjoints preserves the commutator norm bounds. For the fixed smooth family \(r=1+\eta u\), all commutators of \(A_r-mI\) are \(O_j(|\eta|)\) in \(L^2\) up to any fixed order \(j\). Moving rotation words through the operator shows the same \(O_j(|\eta|)\) bound for \(A_r-mI\) and \(A_r^*-mI\) in \(H^j\to H^j\). This also gives their norm-convergent inverse expansions at any fixed Sobolev order for small \(|\eta|\). No Nash–Moser theorem is needed for the construction below.

## 2. A near-ball background with a nonzero second-jet response

Let \(e=e_d\), \(\tau=x_d\), \(q(S)=\|P_S e\|^2\). For \(r_0=1+\eta \tau^2\) with \(\eta>0\) sufficiently small, define
\[
 v_0=(A_{r_0}^*)^{-1}w_{n,r_0},\qquad
 p_0=(F^\dagger)^*v_0 .
\]
These are smooth, axially invariant, and \(T_{r_0}^*p_0=w_{n,r_0}\). We compute \(p_0\) to first order at \(\eta=0\).

For even \(r\), one has \(A_r^*1=T_r^*1=\mathbb E_{S\ni x}w_{m,r}(S,x)\), by disintegrating incidence and preserving means. If \(r=1+h\), (2) has linearization
\[
 w_{m,1+h}=m+m(m-1)h-\operatorname{tr}B_h+\text{quadratic remainder},
\]
and analogously with \(n\) and \(\Delta h\) for the full weight. The conditional mean tangent projection for a uniform \(m\)-plane at \(x\) is \((m/n)I\). Hence the entire linear Hessian cancels in
\[
        w_{n,1+h}-\frac n m A_{1+h}^*1
                 =n(n-m)h+\text{quadratic remainder}.                    \tag{4}
\]
Along the fixed smooth direction \(h=\eta\tau^2\), the remainder is \(O_j(\eta^2)\) in each fixed \(H^j\). Combining (4) with the inverse bounds of §1 gives \(v_0=n/m+\eta n(n-m)\tau^2/m+O_j(\eta^2)\). Also
\[
 F^*q=\frac m n+\frac{n-m}{n}\tau^2,\qquad F(x_d^2)=q/k.
\]
The first identity is the same conditional tangent projection computation, and the second is the mean squared coordinate in a \(k\)-plane. Thus \((nq-m)/(n-m)\) is in the finite-dimensional \(F\)-image and is carried by \(F^*\) to \(\tau^2\), so it equals \((F^\dagger)^*\tau^2\). We conclude, taking the Sobolev order above sufficiently high, that
\[
          p_0(S)=\frac n m+\eta\frac n m(nq(S)-m)+O(\eta^2)
                    \quad\text{uniformly on }\operatorname{Gr}(d,k).    \tag{5}
\]

Now vary \(r_0\) by an even axial profile \(h(\tau)\), and consider the signed response
\[
 \mathcal R_h=w_{n,r_0+h}-w_{n,r_0}
                     -(T_{r_0+h}^*-T_{r_0}^*)p_0 .                      \tag{6}
\]
As a pointwise linearization in the three axial jets of \(h\), denote the coefficient of \(h''(\tau)\) by \(C_\eta(\tau)\). At an equatorial point \(x_d=0\), \(r_0=1,\ r_0'=0\); the ambient coefficient in (2) is \(-1\), and the sectional coefficient is \(-q(S)\), since \(x\) is perpendicular to \(e\) and \(|\nabla_V\tau|^2=q(S)\). Therefore
\[
 C_\eta(0)=-1+\mathbb E_{S\ni x}[p_0(S)q(S)]
          =\frac{2(n-m)}{n+2}\eta+O(\eta^2)>0.                            \tag{7}
\]
Indeed, conditionally on \(S\ni x\) at the equator, \(q\) is the squared projection of a unit vector onto a uniform \(m\)-plane in an \(n\)-space, so \(\mathbb E q=m/n\) and \(\mathbb E q^2=m(m+2)/(n(n+2))\). Substitution in (5) gives (7). This positive response at a slightly nonconstant background replaces the exact cancellation at the ball.

The coefficient \(C_\eta(\tau)\) is smooth near the equator: (2) is a smooth function of the jets and of incidence, and the conditional integration over \(S\ni x\) can be transported by smooth rotations in local \(x\) charts. For small \(\eta\) its first derivative and the two lower-jet coefficients are bounded uniformly, by the same fixed-order estimates yielding (5) with any specified finite derivative bound.

## 3. Testing the second jet by nonnegative cap data

Fix a smooth cutoff \(\chi\ge0\) on \([0,\infty)\), equal to 1 on \([0,1/4]\) and zero on \([1,\infty)\). Define \(g_a(S)=a^{-k}\chi(q(S)/a^2)\) for \(a>0\) small. Its support is a tube of thickness \(O(a)\) around \(\operatorname{Gr}(d-1,k)\), the zero set of \(q\). To make the norm estimate precise, near \(S_0\) in that zero set use graphs \(X:S_0\to S_0^\perp\) and \(b=X^\top e\); then \(q=b^\top(I+X^\top X)^{-1}b\). The vector \((I+X^\top X)^{-1/2}b\) gives smooth normal coordinates since its derivative in \(b\) is invertible at \(b=0\). The support thus has measure \(O(a^k)\); derivatives of order \(j\) are \(O_j(a^{-k-j})\). Interpolation of integer Sobolev estimates yields
\[
         \int g_a\le C,\qquad \|F^\dagger g_a\|_2
                         \le C\|g_a\|_{H^s}\le C a^{-k+1/2}.             \tag{8}
\]

We also use the exact scaling of this inverse profile near the equator. The orbits of \(O(d-1)\) fixing \(e\) in \(\operatorname{Gr}(d,k)\) are indexed by \(q\); for \(0<q<1\) a plane is the span of a horizontal \((k-1)\)-plane and the unit vector \(\sqrt q\,e+\sqrt{1-q}\,v\) with horizontal \(v\) orthogonal to that plane, and the two endpoint orbits are immediate. Since \(F(\tau^{2j})=c_{j,k}q^j\) with \(c_{j,k}>0\), invariant polynomials are in the image and dense in the invariant data space. Hence \(FF^\dagger g=g\) on all smooth invariant data.

For an even zonal \(f(x)=\phi(\tau^2)\) the beta law of one spherical coordinate gives
\[
           Ff(S)=c_k q^{1/2-s}
                      \int_0^q\phi(v)v^{-1/2}(q-v)^{s-1}\,dv .           \tag{9}
\]
This Volterra transform is locally injective on each \(0<q<Q\): subtract two profiles, compose the resulting zero fractional integral of order \(s\) with one of order \(J-s\) for an integer \(J>s\) using the beta convolution identity, and differentiate \(J\) times. The differentiated function is locally integrable at zero by the factor \(v^{-1/2}\).

Write \(F^\dagger g_a\) as an even smooth profile in \(\tau\). By (9), replacing \(q\) by \(a^2 Q\) and the integral variable by \(a^2 v\) shows that
\[
                  (F^\dagger g_a)(a t)=a^{-k}f_*(t),\qquad |t|<2,        \tag{10}
\]
where the smooth even \(f_*\) is independent of \(a\). For instance fix a reference \(a_0<1/3\) and take \(f_*(t)=a_0^k(F^\dagger g_{a_0})(a_0t)\); (9) and its local injectivity give (10) for every small \(a\). This profile cannot be affine on \((-2,2)\). If it were, evenness would make it constant and its locally computed transform would be constant for \(0<Q<4\), contradicting the change of \(\chi(Q)\) from one to zero. Choose a fixed even \(\varphi\in C_c^\infty((-2,2))\) with \(\int_{\mathbb R}\varphi''(t)f_*(t)\,dt<0\), possible by integrating against the nonzero even second derivative. Put \(h_a(\tau)=\delta a^2\varphi(\tau/a)\).

The support belt has measure \(O(a)\) and the three axial jets have sizes \(O(\delta a^2),O(\delta a),O(\delta)\). Expanding (6) pointwise in those jets by (2), the second-jet coefficient differs from \(C_\eta(0)\) by \(O(a)\) on the belt, and lower-jet and quadratic terms are \(O(\delta a+\delta^2)\); outside the belt the difference vanishes. Thus
\[
 \|\mathcal R_{h_a}-C_\eta(0)h_a''\|_2\le C\delta(a+\delta)a^{1/2},
 \qquad \|h_a''\|_2\le C\delta a^{1/2}.                                  \tag{11}
\]
As sphere measure has a smooth positive axial density at zero, (10) gives
\[
 \langle h_a'',F^\dagger g_a\rangle
       =\delta a^{1-k}\left(c_d\int\varphi''(t)f_*(t)\,dt+o(1)\right)
       \le -c\delta a^{1-k}.                                             \tag{12}
\]

## 4. From the negative derivative to strict inequalities

Let \(r=r_0+h_a\) and \(v=(A_r^*)^{-1}w_{n,r}\). From \(A_r^*v_0=T_r^*p_0\) one has \(v-v_0=(A_r^*)^{-1}\mathcal R_{h_a}\). Apply (3) and (11): in \(L^2\),
\[
 v-v_0=\frac{C_\eta(0)}m h_a''+\mathcal E,\qquad
 \|\mathcal E\|_2\le C\delta a^{1/2}
       [\,a+\delta+(\eta+\delta)(\eta+a+\delta)\,].                        \tag{13}
\]
Choose \(\eta>0\) small, then \(\delta>0\) small compared with \(\eta\), and then \(a>0\) small compared with \(\eta\). The square bracket is as small a fixed multiple of \(\eta\) as desired. Combining (7), (8), (12), and (13) gives
\[
 \langle v,F^\dagger(g_a+1)\rangle
 \le C_0-c_0\eta\delta a^{1-k}.
\]
Here \(\langle v_0,F^\dagger(g_a+1)\rangle=\langle p_0,g_a+1\rangle=O(1)\) by (5), (8), and the extra pairing of \(v-v_0\) with 1 is bounded using (13). Since \(k\ge2\), the displayed upper bound is negative for sufficiently small \(a\).

Take \(f=A_r^{-1}F^\dagger(g_a+1)\), smooth, even and axially invariant. Its section derivative is exactly \(T_rf=g_a+1\): their difference is invariant and killed by \(F^\dagger\), whose invariant range was verified in §3. Its full area derivative is \(D\mathcal S(r)f=\langle v,F^\dagger(g_a+1)\rangle<0\). For this fixed smooth \(f\), differentiability of the section area formula is uniform in \(S\), and \(g_a+1\ge1\). Thus for all sufficiently small \(t>0\) the body of radial function \(r+t f\) has strictly larger perimeters in every given section and strictly smaller total area than the body of radial function \(r\). The starting radial function is as \(C^2\)-close to 1 as desired, by the choices of \(\eta,\delta\), and the final one is too by taking \(t\) small. Positive curvature and convexity persist in this neighborhood: the degree-one gauge \(|x|/r(x/|x|)\) has positive Hessian transverse to the radial line, so its unit sublevel set is a positively curved convex body. Both radii are even and axial. This proves (1).
