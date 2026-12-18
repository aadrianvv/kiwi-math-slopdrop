# The local phase boundary for Lutwak's affine quermass ordering

Research manuscript, December 18, 2026. No claim about global validity in dimensions below the known counterexamples.

For a full-dimensional convex body \(K\subset\mathbb R^n\), set
\[
 I_j(K)=\left(\int_{G_{n,j}}\left[
 \frac{|P_F K|_j}{\kappa_j(|K|/\kappa_n)^{j/n}}\right]^{-n}dF\right)^{-1/n},
 \qquad 1\le j\le n-1
\]
using Haar probability. Fix \(1\le m<k\le n-1\), and write \(T_{m,k}=(m+2)(k+2)-2\). The relevant comparison is \(I_m^{1/m}\ge I_k^{1/k}\).

* If \(n<T_{m,k}\), this inequality holds throughout a sufficiently small \(C^2\) support-function neighborhood of each ellipsoid, with equality only for ellipsoids. In fact, in an affine slice removing harmonic degrees \(0,1,2\), its logarithmic gap is at least \(c_{n,m,k}\|h_K-1\|_{H^1}^2\).
* If \(n=T_{m,k}>10\), there are smooth, origin-symmetric, strongly convex counterexamples arbitrarily close to the ball. The first nonzero term along the standard zonal quartic is cubic, not quadratic. This covers every equality triple except \((n,m,k)=(10,1,2)\).
* If \(n>T_{m,k}\), the counterexamples are the existing Chen–Li–Wang theorem. The boundary case \((10,1,2)\) is left open even locally; global \(n<T_{m,k}\) is not asserted.

The original question is Lutwak's affine Alexandrov–Fenchel conjecture, recorded as [Gardner, *Geometric Tomography*, Problem 9.5, with author status update pp. 48–49](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=49). [Chen–Li–Wang, April 2026, Theorem 1.1 and Proposition 3.2](https://arxiv.org/html/2604.26828v1) previously found the quartic-direction quadratic coefficient and refuted the ordering when \(n>T_{m,k}\); their theorem requires strict inequality. Their further low-dimensional global positive results are untouched. [Milman–Yehudayoff](https://arxiv.org/pdf/2005.04769) establish comparison with top dimension for all convex bodies, and the standard affine invariance of \(I_j\). This draft proves a quantitative positive local statement and an exact new boundary obstruction only.

## 1. Full diagonalization of the local Hessian

Let \(Y\) be a spherical harmonic of degree \(\ell\ge1\), with \(\lambda_\ell=\ell(\ell+n-2)\) and normalized \(L^2\) norm. Let \(R_jY(F)\) mean its average on the unit sphere of \(F\). By Chen–Li–Wang Proposition 3.2, the coefficient of \(t^2\|Y\|_2^2\) in the logarithmic \(m\)-to-\(k\) gap at \(h=1+tY\) is
\[
 q_\ell=\tfrac12(k-m)\left(\frac{\lambda_\ell}{n-1}-1\right)
 -\tfrac12(n+1)(s_m-s_k),
 \quad
 s_j=j\frac{\|R_jY\|_2^2}{\|Y\|_2^2}.
 \tag{1}
\]
For odd \(\ell\), \(R_jY=0\). For \(\ell=2a\), the exact value is
\[
 s_j(a)=j\,\frac{(1/2)_a((n-j)/2)_a}{((n-1)/2)_a(j/2)_a}.
 \tag{2}
\]
Indeed, the rotationally invariant normal operator of \(R_j\) acts by a scalar on each harmonic degree. To compute it, choose \(F\) uniformly and two independent uniform unit points \(u,v\in F\); conditioning on \(u\), the scalar is the average of the normalized degree-\(2a\) zonal harmonic at \(s=u\cdot v\), with \(\mathbb E s^{2b}=(1/2)_b/(j/2)_b\). For \(\alpha=(n-2)/2\), the Gegenbauer polynomial is
\[
 C^\alpha_{2a}(s)=(-1)^a(\alpha)_a/a!\,{}_2F_1(-a,a+\alpha;1/2;s^2).
\]
Integrate the finite expansion termwise, use terminating Vandermonde
\({}_2F_1(-a,a+\alpha;j/2;1)=(-1)^a((n-j)/2)_a/(j/2)_a\),
and divide by \(C^\alpha_{2a}(1)=(2\alpha)_{2a}/(2a)!\). This gives (2), also for \(j=1\) by \(s=\pm1\). The same argument gives orthogonality of distinct harmonic degrees after the \(R_j\) transform.

For \(\ell=4\), Chen–Li–Wang derive
\[
 q_4=\frac{3(n+4)(k-m)((m+2)(k+2)-n-2)}
                 {2(n-1)(m+2)(k+2)}.
 \tag{3}
\]
Here is the key fact that no higher mode reverses this local sign when \(n\le T_{m,k}\). From (2)
\[
 s_j(a+1)=t_j s_j(a),\qquad
 t_j=\frac{(2a+1)(n-j+2a)}{(n-1+2a)(j+2a)} .
\]
The \(t_j\) decrease in \(j\), with \(t_1=1\); the \(s_j(a)\) also decrease in \(j\), by canceling the initial \(j\) in the denominator of (2). Hence \(D_a=s_m(a)-s_k(a)\ge0\) and
\[
 D_{a+1}-D_a=(t_m-1)D_a+s_k(a)(t_m-t_k)
 \le s_k(a)(t_m-t_k).
\]
For \(a\ge2\), \(s_k(a)\le s_k(2)\le3/(k+2)\). The increment of the Laplace term in \(2q_{2a}\) is \(2(k-m)(n+4a)/(n-1)\). Divide the possible adverse increment \((n+1)s_k(a)(t_m-t_k)\) by \((k-m)(n+4a)/(n-1)\). Using
\[
 t_m-t_k=
 \frac{(2a+1)(n+4a)(k-m)}
 {(n-1+2a)(m+2a)(k+2a)}
\]
and \(n+1\le(m+2)(k+2)\), this quotient is at most
\[
 \frac{3(2a+1)(m+2)}{(m+2a)(k+2a)}\le \frac32 .
\]
The last inequality uses \(k\ge m+1\) and
\((m+2a)(m+2a+1)-2(2a+1)(m+2)=m^2-m+4a^2-6a-4\ge0\).
Thus \(q_{2a+2}>q_{2a}\) for every \(a\ge2\) in this whole range. All odd degrees \(\ell\ge3\) have positive \(q_\ell\) by (1). When \(n<T_{m,k}\), (3), these strict inequalities, and (1) at large \(\ell\) imply \(q_\ell\ge c(1+\lambda_\ell)\) for all \(\ell\ge3\); for the large-degree claim, \(s_j(a)\le s_j(2)\le1\). At equality \(n=T_{m,k}\) the kernel after affine normalization is exactly the entire fourth harmonic space.

## 2. Non-infinitesimal \(C^2\)-local proof

Use scale and an invertible linear map close to the identity to set the constant and second-harmonic coefficients of \(h_K-1\) to zero, then translate to set the first-harmonic coefficient to zero. To see solvability of the first step, the differential of \(h_{(1+b)e^A B_n}\) at \(b=0,A=0\), with \(A\) traceless symmetric, is \(b+u^\top A u\), an isomorphism onto the constant plus second harmonics. Finite-dimensional implicit inversion, uniformly for nearby \(C^2\) supports, gives the claimed normalization. The finite harmonic coefficient map is continuously differentiable in the transformation parameters: differentiate the homogeneous support away from zero, or change variables on the sphere in the finitely many coefficient integrals. The transformed support remains \(C^2\)-close, and \(I_j\) is unchanged by affine maps. Set \(h=1+f\) in this slice, \(\delta=\|f\|_{C^2}\).

For each \(F\in G_{n,j}\), \(h|_{\mathbb S^{n-1}\cap F}\) is the projected support. For \(j\ge2\) its normalized volume is
\[
 1+j R_j f+\frac j2 R_j\big((j-1) f^2-|\nabla_F f|^2\big)+{\cal E}_{j,F},\qquad
 |{\cal E}_{j,F}|\le C_j\delta\,R_j(f^2+|\nabla_F f|^2).
 \tag{4}
\]
The quantitative error in (4) is useful since a bare \(O(\delta^3)\) would not yield uniform \(H^1\) stability for high frequencies. Here is the mixed-determinant proof. In the exact mixed-volume polynomial each term of degree \(\ell\ge3\) is a dimensional constant times
\(\int f\,{\mathcal D}(B[f][\ell-1],I[j-\ell])\), where \(B[f]=\nabla_F^2 f+f I\) and \(\mathcal D\) is the mixed determinant on the \((j-1)\)-sphere tangent space. This follows by symmetry of mixed volumes (the polarization extends to \(f=h-1\), a difference of two support functions). In this integrand contract one \(B[f]\) against the symmetric mixed cofactor \(T\) made with the remaining \(\ell-2\) factors and identities. It is divergence-free: \(B[f]\) is Codazzi on the unit sphere and the alternating generalized Kronecker delta expression gives cancellation of the derivative of each factor by antisymmetry. Thus integrate by parts:
\[
 \int f\, T^{ab}(f_{;ab}+f g_{ab})
 =\int\big(f^2\operatorname{tr}T-T(\nabla_F f,\nabla_F f)\big).
\]
The cofactor bound is \(O(\delta^{\ell-2})\); sum over the finite degrees. The same polarization fixes the linear and quadratic terms in (4), with the second integration by parts giving the displayed gradient. For \(C^2\) rather than smooth supports, smooth by rotation convolution and pass to the limit in all terms. A great subsphere is totally geodesic, so the \(C^2\) bound is uniform in \(F\). For \(j=1\) its projected length normalization is exactly linear \(1+R_1 f\).

Expanding the negative power and the logarithm in (4), then averaging \(F\), gives the sum of the diagonal Hessian terms (1) with an error bounded by \(C\delta\|f\|_{H^1}^2\). Explicitly the difference between \(v_j-1\) and its linear term is bounded by \(C R_j(f^2+|\nabla_F f|^2)\), the sup norm of \(v_j-1\) is \(O(\delta)\), and its square and that of its linear term are bounded by \(C R_j(f^2+|\nabla_F f|^2)\). These bound all power expansion cross terms and remainders upon averaging. The averaged linear term vanishes, so the extra log remainder is also bounded as stated. The full-volume normalization contributes the same additive term to \(\log I_j^{1/j}\) for every \(j\) and cancels in the difference. Finally \(\int R_j f^2=\|f\|_2^2\) and \(\int R_j|\nabla_F f|^2=((j-1)/(n-1))\|\nabla f\|_2^2\) by disintegration over the tangent Grassmannian. These are the same quadratic contributions as in (1), and mutual harmonic orthogonality gives the claimed diagonal sum. For \(n<T_{m,k}\) shrink \(\delta\) and use the coercive bound from §1. Equality then gives \(f=0\) in the slice, i.e. precisely an ellipsoid before normalization.

## 3. The cubic obstruction at equality

Use Chen–Li–Wang's zonal quartic
\[
 Y(u)=u_1^4-\frac6{n+4}u_1^2+\frac3{(n+2)(n+4)}
\]
and \(h_t=1+tY\), an even positive-curvature support for all small \(|t|\). If \(F\) is a random \(j\)-plane and \(\rho=|P_F e_1|^2\), its restriction is \(1+t f(x)\) with \(x\) the coordinate along \(P_F e_1\) on its unit sphere and
\[
 f(x)=\rho^2x^4-\frac6{n+4}\rho x^2+\frac3{(n+2)(n+4)}.
\]
The squared coordinate \(x^2\) has the usual sphere moments \((1/2)_r/(j/2)_r\), and \(\mathbb E\rho^r=(j/2)_r/(n/2)_r\) independently in this disintegration. For a rotational support \(h(x)\) the curvature radii are \(h-xh'\) in the \(j-2\) transverse tangent directions and \(h-xh'+(1-x^2)h''\) in the meridional direction. Thus the normalized projected volume is the average of
\((1+t f)(1+t A)^{j-2}(1+t B)\), where \(A=f-x f'\), \(B=A+(1-x^2)f''\). For \(j=1\), \(x^2=1\), \(A=B\), and the formal expression cancels to \(1+t f\), the correct length normalized by \(\kappa_1\).

For reproducibility, the first three coefficients \(a_1,a_2,a_3\) of the projected volume, given \(\rho\), are the \(x\)-averages of
\[
\begin{aligned}
 & (j-2)A+f+B,\\
 & \binom{j-2}{2}A^2+(j-2)(f+B)A+fB,\\
 & \binom{j-2}{3}A^3+\binom{j-2}{2}(f+B)A^2+(j-2)fBA .
\end{aligned}
\]
The cubic coefficient contributing to \(\log I_j^{1/j}\) after dropping its common ambient-volume term is
\[
 C_j=\frac{1}{j}\mathbb E_\rho
    \left[a_3-(n+1)a_1a_2+\frac{(n+1)(n+2)}6a_1^3\right].
 \tag{5}
\]
There are no additional cross terms in the logarithm at this order because the average of \(a_1\) vanishes. Here, for example, \(a_1=j[3\rho^2/(j(j+2))-(6/(n+4))\rho/j+3/((n+2)(n+4))]\). Applying the two listed moment formulas to (5), put \(z=j+2\) and
\(c_n=288(n+1)/[n(n+2)^3(n+4)^4(n+6)(n+8)(n+10)]\). Then
\[
 C_j=c_n(A_n z^2+B_n z+C_n+D_n/z+E_n/z^2),
\]
where the \(j\)-independent \(C_n\) cancels and
\[
\begin{aligned}
 A_n&=(n+4)^3(7n+2),\\
 B_n&=-(n+4)(88n^3+607n^2+1154n+320),\\
 D_n&=(n+2)(n+4)(n^4-87n^3-677n^2-1506n-800),\\
 E_n&=6(n+2)^3(n+4)^3.
\end{aligned}
\]
This is just finite polynomial expansion in \(x^2,\rho\) and exact substitution of their moments; the displayed ingredients specify it without numerical quadrature.

At the boundary put \(u=m+2,v=k+2\), so \(uv=n+2\). The difference is \(c_n(u-v)[(u+v)(A_n-E_n/(n+2)^2)+B_n-D_n/(n+2)]\). The two coefficients in the bracket reduce to \((n+4)^3(n-10)\) and \(-(n+4)^3(n-10)(n+3)\). Since \(n+3-u-v=(m+1)(k+1)\), this is exactly
\[
 C_m-C_k=
 \frac{288(k+1)(k-m)(m+1)(n-10)(n+1)}
 {n(n+2)^3(n+4)(n+6)(n+8)(n+10)} .
 \tag{6}
\]
The lower-order terms vanish by (3) and the vanishing first variation. All these expansions on the compact incidence bundle have uniform \(O(t^4)\) remainder at cubic order, by positivity and polynomial dependence of projected volumes on this support perturbation. For \(n>10\) the coefficient in (6) is positive and a small negative \(t\) gives a strict counterexample. In the sole remaining boundary triple \(n=10,m=1,k=2\), (6) vanishes; no conclusion in that triple is inferred.
