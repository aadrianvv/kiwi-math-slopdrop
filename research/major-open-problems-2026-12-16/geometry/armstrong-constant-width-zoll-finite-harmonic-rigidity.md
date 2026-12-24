# Local rigidity in Armstrong's constant-width Zoll question at every fixed bandwidth

[Armstrong, *Curves on surfaces of constant width* (1966), §3 Question 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EAA46F69EB4404C5823D370EAB93E60C/S0008439500052516a.pdf/curves-on-surfaces-of-constant-width.pdf#page=7), also Croft–Falconer–Guy A35(vii), asks whether the sphere is the only smooth surface of constant width all of whose geodesics are closed. The unrestricted problem is still stated as open in [Wilkinson, *Geometry, Dynamics, and Rigidity* (2026), p. 10 n.12](https://math.uchicago.edu/~wilkinso/papers/GDRFinalDraft6-4-2026.pdf#page=30) ([publisher](https://press.princeton.edu/books/hardcover/9780691289939/geometry-dynamics-and-rigidity)). We give a second-order obstruction at the round sphere and prove local rigidity in every fixed spherical-harmonic bandwidth, not arbitrary smooth rigidity.

**Theorem.** Normalize the width to \(2\) and translate the convex body so the linear part of its support function vanishes. Write \(h=1+f\); then \(f\) is odd. For each fixed \(m<\infty\), there is a neighborhood of \(1\) in the space of support functions of spherical-harmonic degree at most \(m\) in which the only bodies all of whose intrinsic geodesics are closed are balls. More generally, a constant-width deformation of the round sphere cannot consist of such metrics, even along a sequence approaching the round metric, if the first nonzero support perturbation (in \(C^5\)) is a spherical polynomial. Higher-order terms in this last assertion need not have bounded bandwidth.

The distinction from ordinary Zoll deformation theory is essential: the infinitesimal Zoll condition is oddness and [Guillemin (1976)](https://doi.org/10.1016/0001-8708(76)90139-0) constructs an intrinsic Zoll deformation in every such infinitesimal conformal direction. Here the extrinsic width constraint fixes the even quadratic-order radial term. Focused exact searches did not locate this finite-bandwidth obstruction.

## 1. Second-order lengths of the continued great circles

Use the norm \(\delta=\|f\|_{C^5(\mathbb S^2)}\) and take it sufficiently small. The support parametrization is \((1+f)u+\nabla f(u)\) at outward normal \(u\). Its direction is \(e=u+\nabla f(u)+O_{C^2}(\delta^2)\). Writing the same surface as \(r(e)e\) gives
\[
 r(e)=1+f(e)-\tfrac12|\nabla f(e)|^2+O_{C^2}(\delta^3).
\tag{1}
\]
Indeed the modulus at \(u\) is \(1+f(u)+|\nabla f(u)|^2/2+O_{C^2}(\delta^3)\), and inversion of the direction map changes \(f(u)\) by \(-|\nabla f(e)|^2+O_{C^2}(\delta^3)\). Taylor estimates are uniform since the map is \(C^3\)-close to the identity and all the displayed derivatives of \(f\) are \(O(\delta)\).

If all geodesics are closed, [Gromoll–Grove](https://doi.org/10.1007/BF01389300) implies they are simple with a common prime length \(L\); [Weinstein's volume formula](https://doi.org/10.4310/JDG/1214432547) gives \(\operatorname{area}=L^2/\pi\). In this case one can also see the formula directly: the geodesic flow acts freely with period \(L\) on \(T^1\mathbb S^2\cong\mathbb{RP}^3\); its oriented quotient is a two-sphere (its fundamental group is a quotient of \(\mathbb Z/2\)), and its Euler number has absolute value \(2\). The geodesic contact form has fiber integral \(L\), while its contact volume is \(2\pi\operatorname{area}\); the circle-bundle curvature formula gives contact volume \(2L^2\). In particular \(L=2\pi+O(\delta)\).

Fix a round great circle \(e(s)\), \(s\in[0,2\pi]\), with unit normal \(n\), and take the perturbed unit-speed geodesic from the same initial point and tangent direction in the radial sphere coordinates. Over its period \(L\), the smooth geodesic ODE of the induced metric \(r^2g_{\rm round}+dr\otimes dr\) keeps it \(O_{C^2}(\delta)\) from the round one, uniformly in the initial frame. Its great-circle longitude is strictly increasing and makes exactly one turn (it is close to the round longitude and closes), hence the geodesic is a periodic normal graph
\[
 x(s)=e(s)\cos w(s)+n\sin w(s),\qquad \|w\|_{C^2}=O(\delta).
\]
Set \(g_n(s)=D f(e(s))[n]\), with \(n\) a unit tangent to the sphere at \(e(s)\). Then (1) and \(|x'|^2=\cos^2 w+(w')^2\) give the length expansion
\[
 L=2\pi+\int_0^{2\pi}\left[\tfrac12\bigl((w')^2-w^2\bigr)+w g_n-\tfrac12 g_n^2\right]\,ds+O(\delta^3).
\tag{2}
\]
In detail, the radial factor contributes \(f(e)+w g_n-|\nabla f(e)|^2/2\), and the radial derivative in the induced length adds \(f'(e)^2/2\), leaving \(-g_n^2/2\). The integral of the linear term \(f(e)\) vanishes by oddness. The remainder is uniform in all frames.

The graph is stationary, so \(w''+w=g_n+O_{L^2}(\delta^2)\). This follows by differentiating the graph length Lagrangian underlying (2): at \(w=w'=0\) its first-order transverse derivative is \(g_n\), and the round linearized Euler equation is \(w''+w=0\); the Taylor error in the equation is \(O(\delta^2)\) using (1) and the uniform \(C^2\) graph bound. The \(\pi\)-periodicity of \(g_n\) follows by differentiating the oddness of \(f\) at the antipodal circle points. Thus \(g_n\) has no \(k=\pm1\) modes, and in (2) we can replace \(w\) by \(w_0=(1+\partial_s^2)^{-1}g_n\) on the complement of those modes. Indeed the \(k=\pm1\) part makes zero contribution, and the inverse bounds the remaining difference in \(H^2\) by \(O(\delta^2)\), giving at most \(O(\delta^3)\) in the quadratic expression. With \(g_{n,k}=(2\pi)^{-1}\int e^{-iks}g_n(s)\,ds\), integration by parts and Parseval now give
\[
 L=2\pi-\pi\,\mathcal Q_f(n)+O(\delta^3),\qquad
 \mathcal Q_f(n)=\sum_{\substack{k\in2\mathbb Z\\ k\ne0}}\frac{k^2}{k^2-1}|g_{n,k}|^2 .
\tag{3}
\]
This necessary approximate constancy of \(\mathcal Q_f\) applies to every smooth enough \(f\); the bandwidth enters only below.

## 2. A nonzero highest harmonic for every spherical polynomial

Let \(f\) be a real odd spherical polynomial with top harmonic \(H_\ell|_{\mathbb S^2}\), where \(H_\ell\) is homogeneous harmonic of odd degree \(\ell\ge3\). We show that \(\mathcal Q_f\) is the restriction of a polynomial of degree at most \(2\ell\) whose top homogeneous term is a nonzero constant times \(H_\ell(n)^2\), modulo \(|n|^2\).

For a homogeneous component \(H_j\), its contribution to \(g_n(s)\) is \(D H_j(e(s))[n]\), polynomial of degree \(j-1\) in \(e(s)\) and one in \(n\). Consider the bilinear correlation \((2\pi)^{-1}\int g_n(s)g_n(s+t)\,ds\) and then apply the finite Fourier filter in (3). The correlation of components \(j,j'\) has a polynomial representative in \(n\) of degree at most \(j+j'\): the pair \((e(s),e(s+t))\), with \(s\) uniform, is a correlated circular sample in the plane \(n^\perp\). Its joint moments of degree \(j+j'-2\) are given by Gaussian Wick moments divided by the corresponding moment of the Gaussian radial variable in dimension two. The two marginal covariance matrices are \(I-nn^{\mathsf T}\); the cross matrix is \(\cos t(I-nn^{\mathsf T})\) plus or minus \(\sin t[n]_\times\), where \([n]_\times v=n\times v\). Each pairing thus costs degree at most two, and there are the two explicit factors of \(n\) from the directional derivatives. At highest degree \(2\ell\) only \(j=j'=\ell\) and the degree-two terms of every pairing contribute. Every such term is a scalar times \(nn^{\mathsf T}\), so all the slots of each homogeneous factor are evaluated on \(n\). Hence the highest term is a scalar multiple of \(H_\ell(n)^2\). The scalar is universal for that degree.

To check that it is nonzero, extend this quadratic expression complex bilinearly (in (3) use \(g_{n,k}g_{n,-k}\)). Test \(H_\ell(x)=(a\cdot x)^\ell\) for a nonzero complex vector with \(a\cdot a=0\). Write \(a\cdot e(s)=A e^{is}+B e^{-is}\). Then \(4AB=-(a\cdot n)^2\) for unit \(n\), and
\[
 g_{n,k}g_{n,-k}
 =\ell^2(a\cdot n)^2(AB)^{\ell-1}
   \binom{\ell-1}{(\ell-1+k)/2}^{\!2}.
\]
For every occurring nonzero even \(k\), this is a positive constant times \((a\cdot n)^{2\ell}\), since \(\ell-1\) is even; and \(k=2\) occurs. All filter weights in (3) are positive. Thus the top scalar modulo \(|n|^2\) is strictly positive, because \((a\cdot n)^{2\ell}\) is not divisible by the irreducible quadratic \(|n|^2\), even over \(\mathbb C\).

For a nonzero homogeneous harmonic \(H_\ell\), its square likewise is not divisible by \(|n|^2\): the quadratic is prime and a harmonic has no such factor (Fischer decomposition, or successively apply the Laplacian to \(|n|^2 P\)). A polynomial that restricts to a constant on the sphere has top homogeneous term divisible by \(|n|^2\), by division by \(n_1^2+n_2^2+n_3^2-1\). It follows that \(\mathcal Q_f\) is **not constant**.

## 3. Concluding the two local statements

Suppose \(f_i\ne0\), \(f_i\to0\) in \(C^5\), and all corresponding intrinsic geodesics are closed. For each \(i\) apply (3) for all \(n\), divide differences by \(\|f_i\|_{C^5}^2\), and use uniformity of the error. Any \(C^5\) limit of the normalized supports has constant \(\mathcal Q_f\) (the bounded Fourier multiplier in (3) makes this continuous already in \(C^1\)). In any fixed finite-dimensional bandwidth a subsequence converges to a norm-one spherical polynomial with no degree-one term. Section 2 is a contradiction. The same argument when a normalized first nonzero perturbation is a polynomial proves the deformation assertion without a bandwidth condition on the remainders. This leaves unrestricted high-bandwidth deformations and the global Armstrong question open.
