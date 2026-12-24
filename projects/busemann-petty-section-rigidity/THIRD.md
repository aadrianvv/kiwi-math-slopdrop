# A sharp section-data volume bound at the optimal Sobolev order

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r463.md). This is not peer review or formal verification.

Proposed proof, pending independent review.

## 1. The estimate

[Busemann–Petty (1956), Problem 3, p. 90](https://journals.msp.org/mscand/article/download/2869/2868/2900#page=3) asks:

> To find an estimate from above for \(V\) in terms of \(A(u)\) such that the equality sign characterizes the ellipsoids.

The authors suggest that such a bound would involve derivatives. Here \(n\ge3\), \(K=-K\) is a convex body in \(\mathbb R^n\), \(V=|K|\), and \(A(u)=|K\cap u^\perp|_{n-1}\) for unit \(u\). Our estimate uses only these central-section data. It does not require measurements on parallel translates or recovery of the body before evaluating the bound. We give also a precise sense in which its derivative order is necessary.

Let \(p=n-2\), \(s=p/2\), \(B=B_2^n\), \(\kappa_j=|B_2^j|\), and let \(\sigma\) be spherical probability on \(S^{n-1}\). For each unit \(v\), let \(\omega_v\) be ordinary spherical area, **not** probability, on \(S^{n-1}\cap v^\perp\). For \(y\) on that sphere put
\[
 F_{v,y}(t)=(1+t^2)^{-1/2}
        A\!\left(\frac{y+tv}{\sqrt{1+t^2}}\right),\qquad t\in\mathbb R.
\]
Use \(\widehat F(\tau)=\int e^{-it\tau}F(t)\,dt\) in the \(L^2\) sense. Define
\[
 {\cal E}_A(v)=\int_{S^{n-1}\cap v^\perp}
          \int_{\mathbb R} |\tau|^p|\widehat F_{v,y}(\tau)|^2
                           \frac{d\tau}{2\pi}\,d\omega_v(y).
 \tag{1}
\]
Write \({\cal E}_B\) for this number with \(A\equiv\kappa_{n-1}\), independent of \(v\). For even \(n\) the inner integral is simply \(\int|F_{v,y}^{(s)}|^2\) with weak derivatives. For odd \(n\), \(s=l+1/2\), it equals
\[
 \frac1{2\pi}\int_{\mathbb R}\int_{\mathbb R}
     \frac{|F_{v,y}^{(l)}(t)-F_{v,y}^{(l)}(t')|^2}{|t-t'|^2}\,dt\,dt'
\]
by Plancherel and \(\int_{\mathbb R}|e^{i a h}-1|^2 dh/h^2=2\pi|a|\). These interpretations hold for almost every \(y\) at each \(v\); finiteness of (1) is proved below.

**Theorem.** One has
\[
 \boxed{\quad
 \frac{V}{\kappa_n}\le
 \left(\int_{S^{n-1}}
    \left(\frac{{\cal E}_A(v)}{{\cal E}_B}\right)^{-n/p}\,d\sigma(v)
 \right)^{-p/(n+p)} .
 \quad}
 \tag{2}
\]
Equality holds exactly for ellipsoids. The right side defines a smooth functional near ball data in \(H^s_{\rm even}(S^{n-1})\). No estimator defined on a neighborhood of the ball data in \(H^a_{\rm even}\), twice Fréchet differentiable there, can majorize \(V/\kappa_n\) on all nearby section data with equality at the ball if \(a<s\).

The geometric inequality used here is classical: (2) follows from the Lutwak–Zhang polar centroid inequality once the section energy is identified. We do not claim a new centroid inequality, Radon transform inversion, or necessity of derivatives for arbitrary nonsmooth estimators.

## 2. The section energy is a directional moment

We claim the explicit identity
\[
       {\cal E}_A(v)=\frac{8(2\pi)^{n-2}}{n-1}
                         \int_K|\langle v,x\rangle|^{n-2}\,dx.
 \tag{3}
\]
Let \(N\) be the norm with unit ball \(K\), and on \(v^\perp\) define
\[
                       G_v(z)=N(v+z)^{-(n-1)} .
\]
This is in \(L^2\), though not in \(L^1\) in general. For fixed \(y\), parametrize the central plane normal to \(y+tv\) by \(x=b(v-ty+z)\), \(b\in\mathbb R\), \(z\in v^\perp\cap y^\perp\), omitting a null set. Its Jacobian is \(|b|^{n-2}\sqrt{1+t^2}\). Integrating in \(b\) over \(|b|\le N(v-ty+z)^{-1}\) gives
\[
              F_{v,y}(t)=\frac2{n-1}
                        \int_{v^\perp\cap y^\perp} G_v(z-ty)\,dz .
 \tag{4}
\]
The integral converges since the plane of integration has dimension \(n-2\).

For \(G_{v,R}=G_v\mathbf1_{\{|z|\le R\}}\), use (4) to define \(F_{v,y,R}\). By Fubini its transform in \(t\) is \(2\widehat G_{v,R}(-\tau y)/(n-1)\), with the same Fourier convention. Hence by polar integration in \(v^\perp\), counting both signs of \(\tau\), and Plancherel in dimension \(n-1\),
\[
       \int\!\!\int |\tau|^{n-2}|\widehat F_{v,y,R}(\tau)|^2
                          \frac{d\tau}{2\pi}\,d\omega_v(y)
         =\frac{8(2\pi)^{n-2}}{(n-1)^2}
                            \int_{v^\perp}|G_{v,R}|^2 .
\]
This identity holds also for differences of cutoffs, giving convergence in the weighted \(L^2\) norm on the left. Furthermore \(F_{v,y,R}\to F_{v,y}\) in the unweighted \(L^2(d\omega_v\,dt)\) by monotone pointwise convergence and domination by \(C_K(1+t^2)^{-1/2}\). Plancherel in \(t\) thus identifies the weighted limit as the actual \(L^2\) transform, by restricting to compact annuli \(0<c\le|\tau|\le C\).

Finally parametrize \(\mathbb R^n\) up to a null set by \(x=b(v+z)\), \(z\in v^\perp\), with Jacobian \(|b|^{n-1}\). Integrating \(|b|^{n-2}\) on \(K\) now gives
\[
   \int_K|\langle v,x\rangle|^{n-2}dx
             =\frac1{n-1}\int_{v^\perp}N(v+z)^{-2(n-1)}\,dz .
\]
This proves (3) including its constant.

## 3. Applying the centroid inequality

For \(1\le p<\infty\) the \(L_p\) centroid body \(\Gamma_p K\) has support
\[
 h_{\Gamma_p K}(v)^p=
       \frac{\int_K|\langle v,x\rangle|^p dx}{c_{n,p}V},\qquad
 c_{n,p}=\kappa_n^{-1}\int_B |x_1|^p dx .
\]
In this normalization \(\Gamma_p B=B\). We use
\[
                  V\,|(\Gamma_p K)^\circ|\le\kappa_n^2
 \tag{5}
\]
with equality exactly at centered ellipsoids, the Lutwak–Zhang inequality; see [Campi–Gronchi, (1) and (6), pp. 1–3](https://www3.diism.unisi.it/~campi/files/lavori/centroid.pdf#page=3). Equivalently for this application use the stronger \(L_p\) Busemann–Petty centroid inequality \(|\Gamma_p K|\ge V\) of Lutwak–Yang–Zhang, with the same equality cases, proved also in [Campi–Gronchi, Theorem 1.1](https://doi.org/10.1006/aima.2001.2036), followed by Blaschke–Santaló.

By (3) at \(p=n-2\),
\[
     {\cal E}_A(v)/{\cal E}_B=(V/\kappa_n)h_{\Gamma_p K}(v)^p .
\]
The integral on the right in (2) before the outside power therefore equals
\((V/\kappa_n)^{-n/p}|(\Gamma_p K)^\circ|/\kappa_n\).
By (5) this is at most \((V/\kappa_n)^{-1-n/p}\) with the stated equality cases, proving (2).

## 4. Exact Sobolev threshold

Use spherical harmonic multipliers to define the \(H^a\) norm, weighting the squared \(L^2(\sigma)\) norm in degree \(j\) by \((1+j(j+n-2))^a\). The equatorial probability transform \(R\) has on even degree \(j\) the eigenvalue
\[
        \lambda_j=(-1)^{j/2}
                   \prod_{i=0}^{j/2-1}\frac{2i+1}{n-1+2i},
                 \qquad |\lambda_j|\asymp_n(1+j)^{-s}.
\]
For the formula average a homogeneous harmonic polynomial at an equator via Gaussian moments in that hyperplane. The trace-free tensor of the polynomial kills the identity part of each pairing \(I-uu^{\mathsf T}\); divide by the radial moment. The estimate follows by gamma ratios. Thus \(R:L^2_{\rm even}\to H^s_{\rm even}\) is an isomorphism. By polar integration \(A=\kappa_{n-1}R(\rho_K^{n-1})\).

To verify the endpoint regularity, put \(q=R^{-1}(A/\kappa_{n-1})\) for abstract even data in \(H^s\). By (3) and polar integration, on actual section data
\[
       {\cal E}_A(v)/{\cal E}_B
        =\frac{\int|\langle v,u\rangle|^p q(u)^2\,d\sigma(u)}
                   {\int|\langle v,u\rangle|^p\,d\sigma(u)}.
\]
Indeed \(n+p=2(n-1)\). The right side defines a continuous quadratic map \(H^s_{\rm even}\to C(S^{n-1})\), with value 1 at ball data. Composing with the powers and average in (2) gives the claimed smooth extension near those data. This argument for regularity does not require using the inverse transform to evaluate (1).

For necessity, fix an even degree \(j\ge2\) and a real spherical harmonic \(Y_j\) of that degree with \(L^2(\sigma)\) norm one. Use the radial perturbations
\[
              \rho_\pm^{n-1}=1\pm\varepsilon Y_j.
\]
They define origin-symmetric convex bodies for sufficiently small \(\varepsilon>0\) depending on \(j\): the reciprocal radii converge in \(C^2\) to 1, so are support functions of positively curved polars by the positive spherical Hessian plus identity criterion. Their data are \(A_0\pm\varepsilon\kappa_{n-1}\lambda_jY_j\), \(A_0=\kappa_{n-1}\), whereas
\[
      V_\pm/\kappa_n
        =\int(1\pm\varepsilon Y_j)^{n/(n-1)}\,d\sigma
        =1+\frac{n}{2(n-1)^2}\varepsilon^2+o_j(\varepsilon^2).
\]
If a twice Fréchet differentiable upper estimator on \(H^a_{\rm even}\) touches at \(A_0\), add its Taylor inequalities on these two data, divide by \(\varepsilon^2\), and let \(\varepsilon\downarrow0\) at fixed \(j\). Boundedness of its Hessian gives
\[
          \frac{n}{(n-1)^2}\le C |\lambda_j|^2(1+j(j+n-2))^a
\]
with \(C\) independent of the degree. Sending \(j\to\infty\) forces \(a\ge(n-2)/2\).
