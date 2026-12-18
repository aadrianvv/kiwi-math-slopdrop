# Sharp fourth polar pairing moments in the plane

Let \(K=-K\) be a planar convex body with interior, and \(K^\circ=\{y:x\cdot y\le1\ \forall x\in K\}\). Then
\[
 \boxed{\displaystyle\int_K\int_{K^\circ}(x\cdot y)^4\,dy\,dx\le\frac{\pi^2}{24}},
\]
with equality exactly for centered ellipses. More generally, if \(\varphi:\mathbb R^2\to\mathbb R\cup\{+\infty\}\) is even, proper, lower semicontinuous and convex, and both \(e^{-\varphi}\) and \(e^{-\varphi^*}\) have positive finite integrals, then
\[
 \boxed{\displaystyle
 \int_{\mathbb R^2}\int_{\mathbb R^2}(x\cdot y)^4 e^{-\varphi(x)-\varphi^*(y)}\,dy\,dx
 \le 96\pi^2},
\]
with equality exactly for \(\varphi(x)=\frac12 x^T A x+c\), \(A\) positive definite.

**Original problem and prior.** [2010 AIM Mahler/duality Problem 17, p. 3](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=3) attributes to Paouris the extension of Kuperberg's second pairing-moment questions to arbitrary powers. The result here is the planar \(p=4\) case of the *unnormalized integral*, and its even functional version; it does not assert an inequality for the normalized probability moment. [Klartag 2018, Proposition 1.5](https://arxiv.org/abs/1710.08084) refutes the general normalized second-moment conjecture in high dimension. [Faifman, Theorems D–E and §8](https://arxiv.org/pdf/2012.12159#page=4) proves higher-moment inequalities under unconditionality and asks for removal of that restriction; the proof here places no coordinate-reflection assumption on the body or function. The sharp unnormalized \(p=2\) inequality in all dimensions is the distinct [2026 Böröczky–Patsalos–Saroglou theorem](https://arxiv.org/html/2602.20325v3). Our planar directional reduction adapts its weighted orthant equipartition method; the separate quartic leverage bound is what enables the fourth pairing moment. The [recent 3D small-polytope Funk comparison](https://aixiv.online/abs/2612.03117) is about a normalized *second*-moment lower bound and small-radius consequences, not the present coefficient. Targeted searches did not locate the unrestricted symmetric planar \(p=4\) result.

## 1. A planar directional product bound

Write \(F=e^{-\varphi}\), \(G=e^{-\varphi^*}\), and
\[
 M_F(u)=\int |u\cdot x|^4 F(x)\,dx,\qquad
 M_G(v)=\int |v\cdot y|^4 G(y)\,dy .
\]
They have all positive moments finite: for an integrable even log-concave function of positive mass the convex logarithmic potential is finite and bounded on a small ball, each strictly higher finite sublevel is bounded (an unbounded convex set containing a ball has infinite volume), and on rays past one such ball convexity gives a linear lower bound for the potential. In particular both functions are positive on a neighborhood of zero. Fenchel duality gives \(F(x)G(y)\le e^{-x\cdot y}\). Put
\[
    m=\int_{\mathbb R^2}x_1^4 e^{-|x|^2/2}\,dx=6\pi.
\]

Fix a unit \(u\). There exists \(v'\) with \(u\cdot v'=1\) such that the lines \(u^\perp,\mathbb R v'\) split \(|u\cdot x|^4 F(x)\,dx\) into four equal sectors: its upper half mass is half the total by evenness; choose a ray that halves it by continuity in angle, and then use the negative ray below. The determinant-one shear \(T\) fixing \(u^\perp\) and taking \(v'\) to \(u\) preserves \(u\cdot x\). Set \(\widetilde F(x)=F(T^{-1}x)\), \(\widetilde G(y)=G(T^t y)\). Their product still obeys the Fenchel bound. The direction-\(u\) fourth moment of \(\widetilde F\) is \(M_F(u)\), equipartitioned among the orthogonal quadrants, and that of \(\widetilde G\) is \(M_G(v')\).

In each quadrant apply the same coordinate reflections to both measures to reduce it to the positive orthant with \(u\) the first coordinate direction (using the absolute fourth weight). For logarithmic coordinates \(x_i=e^{s_i}\), define \(f(s)=e^{5s_1+s_2}\widetilde F(e^{s_1},e^{s_2})\) on that reflected quadrant, and \(g\) likewise with \(\widetilde G\). The function
\[
 h(s)=\exp(5s_1+s_2-\tfrac12(e^{2s_1}+e^{2s_2}))
\]
satisfies \(h((s+t)/2)\ge\sqrt{f(s)g(t)}\) because \(x\cdot y=\sum_i e^{s_i+t_i}\). Prékopa–Leindler bounds the product of the fourth moments on the quadrant by \((m/4)^2\). Since the \(\widetilde F\) moment on each quadrant is \(M_F(u)/4\), sum over them to obtain \(M_F(u)M_G(v')\le m^2\). By homogeneity, for all \(y\),
\[
  M_F(y)\le m^2 \sup_{v\ne0}\frac{|v\cdot y|^4}{M_G(v)} .
\tag{1}
\]
Indeed for \(y\ne0\), first apply the previous bound to \(u=y/|y|\), and use the selected \(v'\) in the supremum. No isotropy of the fourth moment tensor was assumed.

## 2. A sharp quartic leverage bound in the plane

For a finite positive measure \(\mu\) in the plane with finite fourth moment and not supported on any line through zero, write
\[
 L_4(\mu)=\int \sup_{v\ne0}\frac{|v\cdot y|^4}{\int |v\cdot z|^4\,d\mu(z)}\,d\mu(y).
\]
This is invariant under invertible linear pushforward. We show \(L_4(\mu)\le 8/3\).

Put \(\mu\) in fourth-order Lewis position by minimizing \(\int |Ay|^4\,d\mu(y)\) over determinant-one \(A\). Polar decomposition reduces to positive definite \(A\), and bounded objective forces bounded maximal eigenvalue because \(\min_{|v|=1}\int |v\cdot y|^4\,d\mu(y)>0\). Determinant one then bounds the minimum eigenvalue away from zero, giving a minimizer. Varying it by left multiplication with \(\exp(tH)\), \(H\) symmetric trace zero, shows that \(\int |y|^2 yy^T\,d\mu(y)\) is scalar in the new coordinates. Let \(\tau\) be the probability measure of the angle \(\psi\) obtained by normalizing \(|y|^4d\mu(y)\). Then \(\mathbb E_\tau e^{2i\psi}=0\). Rotate coordinates so \(A_4:=\mathbb E_\tau e^{4i\psi}\in[0,1]\) is real. For a unit vector with angle \(\theta\) the fourth moment denominator, divided by \(\int |z|^4\,d\mu(z)\), is
\[
 \mathbb E_\tau\cos^4(\theta-\psi)=\frac{3+A_4\cos4\theta}{8}.
\tag{2}
\]

The key elementary comparison, valid for all \(\psi,\theta\) and \(0\le A_4\le1\), is
\[
 9\cos^4(\theta-\psi)
       \le (3+A_4^2-A_4\cos4\psi)(3+A_4\cos4\theta).
\tag{3}
\]
To prove it set \(a=A_4\), \(X=\cos4\psi,Y=\cos4\theta\), \(b=|\sin(2(\theta-\psi))|\), \(v=|\sin(2(\theta+\psi))|\). Then \(|Y-X|=2bv\), \(3-XY=2+b^2+v^2\), and \(1-\cos^4(\theta-\psi)\ge b^2/2\). The right minus left side in (3) is
\[
 9(1-\cos^4(\theta-\psi))+3a(Y-X)+a^2(3-XY)+a^3Y .
\]
It is at least \((9/2)b^2-6abv+a^2(1+v^2)+a^2(1-a)\), since \(Y\ge-1\) and we drop \(a^2 b^2\). This is \((9/2)(b-2av/3)^2+a^2(1-v^2)+a^2(1-a)\ge0\). In particular (3) is uniformly strict if \(0<a<1\).

Use (2)–(3) inside the supremum defining \(L_4(\mu)\), then integrate over \(\tau\). The result is at most
\[
 \frac89\,\mathbb E_\tau[3+A_4^2-A_4\cos4\psi]=\frac83 .
\tag{4}
\]
Whenever \(\mu\) has a positive density on a neighborhood of zero, \(A_4<1\). Thus equality in (4) for those measures requires \(A_4=0\), in which case the fourth moment denominator is rotationally invariant. (For \(A_4=0\), equality does hold in (4) by choosing \(\theta=\psi\) in the supremum.)

## 3. Sharpness and equality

Integrate (1) against \(d\mu(y)=G(y)\,dy\), and apply (4). This gives the sharp upper bound \((6\pi)^2(8/3)=96\pi^2\). The even quadratic Gaussian pair attains it, either by integrating directly or using equality in (1) and (4). Adding a constant to \(\varphi\) or applying an arbitrary invertible linear transform does not change the pairing integral (the dual transform has reciprocal determinant).

Conversely, if equality holds, apply the above determinant-one Lewis transform to \(G\) and its inverse transpose to \(F\), preserving Fenchel duality. By (4), the transformed \(M_G(v)\) is proportional to \(|v|^4\). Equality of the integral of (1) forces its pointwise equality for every direction: the nonnegative difference is continuous and homogeneous, and \(G\) is positive on a ball. The optimal \(v\) in (1) is then parallel to \(y\). For any unit \(u\), the selected \(v'\) with \(u\cdot v'=1\) in Section 1 must be \(u\), because \(M_F(u)M_G(u)=m^2\), while \(M_F(u)M_G(v')\le m^2\) and \(M_G(v')\ge M_G(u)\) with equality only when \(v'=u\). Thus the shear is the identity and equality holds in all four quadrant Prékopa–Leindler inequalities.

The positive-orthant log-coordinate reference \(h\) above is log-concave and positive everywhere. The equality case of [Prékopa–Leindler in the form used by Böröczky–Patsalos–Saroglou, Theorem 2.1](https://arxiv.org/html/2602.20325v3#S2) makes the \(f,g\) on each quadrant translates of \(h\) with reciprocal prefactors. In original coordinates \(F\) in each open quadrant equals a positive constant times a diagonal Gaussian a.e. in the same orthogonal basis. It follows that \(\varphi\) has full effective domain: its convex domain has closure the entire plane, hence interior the entire plane. It is therefore continuous, and the four Gaussian constants coincide by approaching zero; the two shape coefficients coincide across any shared axis by comparing the values along that axis. The four quadrant formulas are a single centered Gaussian. Undoing the affine normalization gives the stated equality class.

Finally take \(\varphi(x)=\|x\|_K^2/2\), whose conjugate is \(\|y\|_{K^\circ}^2/2\). For a nonnegative homogeneous quartic \(P(x)\), radial integration with respect to dilates of \(K\) gives
\[
 \int_{\mathbb R^2}P(x)e^{-\|x\|_K^2/2}\,dx
 = 6\left(\int_0^\infty r^5 e^{-r^2/2}\,dr\right)\int_K P(x)\,dx
 =48\int_K P(x)\,dx .
\]
Applying this in both variables yields the claimed convex-body inequality \(96\pi^2/48^2=\pi^2/24\) and the ellipse equality case.