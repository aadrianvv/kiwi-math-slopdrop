# Maximal section volumes and unsigned offsets do not determine a convex body

**Research draft, 19 December 2026.** [Ryabogin–Yaskin–Zvavitch, §4, Question 4 (2012 preprint; published 2013)](https://www.math.kent.edu/~ryabogin/RYZ.pdf#page=7) ask if the maximal hyperplane-section volume in every direction, together with the distance of each maximizing plane from the origin, determines a convex body. The answer is negative even up to arbitrary Euclidean congruence, in every dimension \(d\ge 3\). A single pair of data can have continuum many smooth positively curved bodies. The underlying result is a local prescription theorem for **both** the maximum volume and the signed offset among bodies of revolution.

The starting point is [Nazarov–Ryabogin–Zvavitch, JAMS 27 (2014), §§2–4 and Appendix](https://arxiv.org/abs/1201.0393), which prescribes a constant maximum and constructs a suitable nonzero slope perturbation, using Volterra equations and, in odd dimensions, an additional Borsuk–Ulam argument. We credit that construction. The new pole calculation below shows that the obstruction for the angular continuation automatically vanishes for every input considered here. This lets one prescribe independent signs and a nonconstant maximum profile. The even-dimensional negative already follows from the companion [Mathematika 59 (2013), §4](https://arxiv.org/pdf/1112.3976#page=6): their small-slope stationary integrals agree for the same intercept (Proposition 4, or simply the same endpoints and the integral of the line in \(d=4\)); at large slopes the maximizing sections are reflected (Proposition 3). The main new counterexample scope includes \(d=3\) and all odd dimensions, with arbitrarily large fibers and the prescription theorem in all dimensions. The result does not concern uniqueness from general signed data.

## 1. Prescription theorem

Fix \(d\ge3\), an axis \(e\), and let \(m_*=\operatorname{vol}_{d-1}(B^{d-1})\). There are \(\delta>0\), an integer \(k\) and \(\varepsilon>0\) such that the following holds. Let \(M\in C^\infty(S^{d-1})\) be even and invariant under rotations fixing \(e\). Let \(h\) be smooth with support in the open interval \((1-2\delta,1-\delta)\). If
\[
             \|M-m_*\|_{C^k(S^{d-1})}+\|h\|_{C^k}<\varepsilon,
\]
there is a \(C^\infty_+\) convex body of revolution \(K\) about \(\mathbb R e\), containing the origin, with maximal section function \(M\) and signed offsets as follows. In coordinates \(e=e_1\) and for \(s\ge0\), the maximizing plane with unit normal \(v_s=(-s,1,0,\ldots,0)/\sqrt{1+s^2}\) is
\[
                    x_2=sx_1+h(s).
\]
Its signed distance is \(h(s)/\sqrt{1+s^2}\). Rotate these planes around \(e\) and orient them oppositely to cover all normals, taking the limiting plane \(x_1=0\) at the axis. The result is local in high norms; it does not assert existence for large data. For small inputs the construction is close to the sphere in \(C^2\).

Let \(\mathcal R f(v)=\int_{u\perp v}f(u)\,d\sigma_{d-2}(u)\), with unnormalized surface measure. The even Funk transform is invertible on smooth even functions: its degree-\(2l\) multiplier is
\[
  |S^{d-2}|\,(-1)^l (1/2)_l/((d-1)/2)_l .
\]
Thus the inverse loses only finitely many derivatives in any prescribed \(C^r\) estimate (use Sobolev estimates and embedding). First take as symmetric seed \(K_0\) the radial profile
\[
                     \rho_0=((d-1)\mathcal R^{-1}M)^{1/(d-1)} .
\]
It is smooth and zonal, close to \(1\) in \(C^r\) for any specified finite \(r\) when the input is sufficiently small in a suitable norm, and positively curved. Its sections through \(0\) have volume \(M\) by polar integration. Their maximality follows from symmetry and Brunn's concavity theorem. We now deform the seed to realize \(h\), without changing \(M\).

## 2. A belt with the prescribed shifted sections

Write a meridian body as \(\{(x,y): |y|\le f(x)\}\), \(x=x_1\), \(y\in\mathbb R^{d-1}\), and put \(p=(d-2)/2>0\), \(L(s,x)=s x+h(s)\). If \(x_-(s)<0<x_+(s)\) are the intersections with the negative and positive profiles, respectively, the volume cut by \(x_2=L(s,x)\) is
\[
 \operatorname{vol}_{d-2}(B^{d-2})\sqrt{1+s^2}
       \int_{x_-(s)}^{x_+(s)}(f(x)^2-L(s,x)^2)^p\,dx.
\]
At a transverse slice its derivative in the intercept is the same prefactor times \(-2p\int (f^2-L^2)^{p-1}L\,dx\). The derivative is valid also at \(p=1/2\): the integrand vanishes at the moving endpoints, whose first derivative kernel has an integrable power \(p-1>-1\). These are the two slice equations used in NRZ §2. We need the first integral to equal \(I_{\mathrm{tar}}(s)=M(v_s)/(\operatorname{vol}_{d-2}(B^{d-2})\sqrt{1+s^2})\) and the second to be zero.

For every \(s\ge1\) keep the seed. Let \(b=x_{0,+}(1)=-x_{0,-}(1)\) be its positive endpoint at slope 1, close to \(1/\sqrt2\); keep \(f=f_0\) on \([-b,b]\). On \(a<s<1\), \(a=1-3\delta\), solve for endpoints \(x_\pm(s)\) close to the seed curves; impose \(x_\pm(1)=\pm b\), and define \(f(x_\pm(\sigma))=|L(\sigma,x_\pm(\sigma))|\). The seed endpoints have \(x_{0,-}'>0\), \(x_{0,+}'<0\), uniformly away from zero on this short interval. Write \(w_-=x_-'\), \(w_+=-x_+'\), preserving positivity in a \(C^1\)-small solution. Set
\[
  Q(s,\sigma,x)=\frac{L(\sigma,x)^2-L(s,x)^2}{\sigma-s}
\]
with its smooth diagonal value. This is uniformly positive for \(a\le s,\sigma\le1\) and \(x\) in fixed narrow neighborhoods of the two seed endpoints: both \(L(\tau,x)\) and its \(\tau\)-derivative are close to positive multiples of \(x\) in sign. Changing variables \(x=x_\pm(\sigma)\), the two belt contributions outside the fixed core become
\[
 \int_s^1(\sigma-s)^{\gamma_i-1}\!
    \sum_{\pm} A_i(s,\sigma,x_\pm(\sigma))w_\pm(\sigma)\,d\sigma,\qquad
 \begin{cases}
 \gamma_1=p+1,\quad A_1=Q^p,\\
 \gamma_2=p,\quad A_2=Q^{p-1}L(s,x).
 \end{cases}                                                     \tag{1}
\]
The right sides after subtracting the core contributions are the corresponding **seed** belt integrals plus smooth perturbations supported where \(h\ne0\). Indeed, when \(h=0\) the core contributions coincide with the seed core. On the support of \(h\), the core squared argument is strictly positive uniformly for small \(h\), because \(s\le1-\delta\); hence these differences are smooth with derivative bounds in finite norms of \(h\). This subtraction avoids differentiated singular core integrals at \(s=1\).

Here are details of the Volterra inversion for either parity. For \(\gamma>0\), apply the right fractional derivative \(D^\gamma=(-\partial_s)^l I^{l-\gamma}\), \(l=\lceil\gamma\rceil\), \(I^\eta F(s)=\Gamma(\eta)^{-1}\int_s^1(\sigma-s)^{\eta-1}F(\sigma)\,d\sigma\), \(I^0=\mathrm{Id}\). If \(\gamma\) is nonintegral, Fubini puts the resulting integral before differentiation in the form \(\int_s^1(\sigma-s)^{l-1}\widehat A(s,\sigma,x)w(\sigma)\,d\sigma\); the smooth coefficient is the beta average of \(A(s+u(\sigma-s),\sigma,x)\) against \(u^{l-\gamma-1}(1-u)^{\gamma-1}/\Gamma(l-\gamma)\). Its diagonal is \(\Gamma(\gamma)A(s,s,x)/\Gamma(l)\); for integer \(\gamma=l\) simply use \(\widehat A=A\). The \(l\) derivatives give the diagonal terms \(\Gamma(\gamma) A(s,s,x(s))w(s)\) plus a smooth Volterra integral, with no derivative of \(w\) in the integral. The seed expressions under \(D^\gamma\) are smooth by the same calculation, and the smooth core differences are supported away from \(1\).

The two rows of the diagonal \(2\times2\) matrix have signs \((+,+)\) and \((-,+)\), with columns ordered \((-,+)\), so it is invertible uniformly near the seed. Incorporate the identities \(x_-(s)=-b-\int_s^1 w_-(\sigma)d\sigma\), \(x_+(s)=b+\int_s^1 w_+(\sigma)d\sigma\). Inverting the displayed diagonal matrix gives a fixed-point system in the four functions \((x_-,x_+,w_-,w_+)\). More formally, invert the smooth pointwise map \((x,w)\mapsto(x,\mathscr A(s,x)w)\) at each \(s\), with \(\mathscr A\) the diagonal-term matrix just obtained. The arguments of this inverse are prescribed forcings plus the four Volterra integrals, whose sup-norm Lipschitz bound is \(C(1-a)\) on a fixed neighborhood of the seed. First choose \(\delta\) so small that this is a contraction after the inverse, and then choose the input norm so that the closed ball about the seed is mapped into itself. The determinant and inverse bounds can be chosen uniformly around the unit-sphere seed and at \(s=1\) before choosing the length. The resulting solution is smooth: differentiate the integral equation with respect to the lower variable, with the boundary term involving the previous regularity of \(Z(s)=(x,w)(s)\); induct on derivative order. The same equations give closeness in each fixed finite derivative order for sufficiently close inputs in finite norms. Since \(h=0\) on \([1-\delta,1]\), restriction and the same contraction show exact agreement with the seed there.

The fractional differentiation did not introduce spurious solutions. Any residual vanishes near \(1\) (by this agreement) and has \(D^\gamma=0\). Then \(I^{l-\gamma}\) of the residual is a polynomial of degree \(<l\) vanishing near \(1\), and hence zero. Injectivity of \(I^\eta\) for \(\eta>0\) follows by integrating to integer order and differentiating, using the beta semigroup identity. Thus both original slice equations hold. We have constructed a smooth meridian on the interval \([x_-(a),x_+(a)]\), near the seed there, with the prescribed sections for \(s\ge a\). It defines a smooth radial belt \(|u\cdot e|\le b_0=(1+a^2)^{-1/2}\): the radial direction coordinate \(x/\sqrt{x^2+f(x)^2}\) is strictly increasing by closeness to the seed, and at \(s=a\) the two endpoint directions have latitude exactly \(\pm b_0\) because \(h=0\). This belt suffices to compute central section data in the caps of normals \(s>a\).

## 3. Complete the poles without any jet cancellation

For a smooth radial profile \(\rho\), write \(A_K(v)\) for its central section volume and \(D_K(v)=\left.\partial_t\right|_{t=0}\operatorname{vol}_{d-1}((K-te)\cap v^\perp)\). Thus \(D_K(v)\) is the central-section derivative with respect to axial translation, and for \(v\cdot e\ne0\) it vanishes precisely when the derivative with respect to the normal height is zero. On the already built caps \(s>a\), compute the central \(A_K,D_K\) from the belt, and extend these data to smooth even zonal functions \(\varphi,\psi\) on the normal sphere by putting \(\varphi=M,\psi=0\) on the remaining normals. This patches on an open overlap \(a<s<1-2\delta\), since the given maximizing plane there is central. In particular \(\psi=0\) on the equator \(v\cdot e=0\). These functions are smooth and close to the seed data \(M,0\) in any specified finite norms for close smooth input (central section integrals in the caps can be computed using the transverse intersections with the smooth belt, or the radial formulas below). Normals near the axis already use the unchanged seed.

Put \(\Phi=2(d-1)\mathcal R^{-1}\varphi\), \(\Psi=2\mathcal R^{-1}\psi\). Regard them as functions of the polar angle \(\alpha\in[0,\pi/2]\) of a point \(u\) with \(u\cdot e=\cos\alpha\). For the two radial functions \(R(\alpha),r(\alpha)\) at positive and negative latitude, the desired even radial formulas are
\[
 \begin{split}
 R^{d-1}+r^{d-1}&=\Phi(\alpha),\\
 R^{d-3}(R\sin\alpha)'-r^{d-3}(r\sin\alpha)'&=-\Psi(\alpha).
 \end{split}                                                     \tag{2}
\]
The first follows from \(A_K=\mathcal R(\rho^{d-1})/(d-1)\). For the second, the radial derivative of \(K-te\) is \(-\nu(u)\cdot e/(\nu(u)\cdot u)\), where \(\nu\) is the boundary normal. On the positive latitude meridian this is \(-(R\sin\alpha)'/R\); on the negative one it is \((r\sin\alpha)'/r\). Differentiating polar integration gives \(D_K=\mathcal R(\rho^{d-2}\partial_t\rho_{K-te})\); this yields the second equation with the stated normalization.

These equations already hold on the radial belt for its local \(R,r\). To see the localization of the inverse, for an even zonal \(g\) use the latitude \(z=u\cdot e\) on a central sphere \(u\perp v\) and \(b'=\sqrt{1-(v\cdot e)^2}\). Its Funk value is a nonzero constant times
\[
  (b')^{-(d-3)}\int_0^{b'} g(z)\big((b')^2-z^2\big)^{(d-4)/2}dz .
\]
In this formula \(g(z)\) denotes the zonal value at latitude \(z\). After squaring the two variables this is a left Abel integral of order \(p\) of \(g(\sqrt w)/\sqrt w\). Its values at \(0<b'<b_0\) determine \(g\) on \((0,b_0)\), by the same semigroup and differentiation just used on the right. Consequently the global inverse applied to the patched \(\varphi,\psi\) agrees on the belt with the even parts of the known local profiles, as asserted in (2).

Multiply the second equation of (2) by \((d-2)\sin^{d-3}\alpha\) and integrate from the equatorial boundary, where \(R=r\). This gives
\[
 R^{d-2}-r^{d-2}=\frac{\Theta(\alpha)}{\sin^{d-2}\alpha},
 \qquad
 \Theta(\alpha)=(d-2)\int_\alpha^{\pi/2}\Psi(\beta)\sin^{d-3}\beta\,d\beta. \tag{3}
\]
The key is that **\(\Theta(0)=0\) automatically**, not a restriction on \(h\). Take a normal \(v\perp e\). On its equator the axes within \(v^\perp\) include \(e\), so direct spherical coordinates give
\[
 0=2\psi(v)=\mathcal R\Psi(v)
   =2|S^{d-3}|\int_0^{\pi/2}\Psi(\beta)\sin^{d-3}\beta\,d\beta .
\]
With this cancellation (3) becomes, near \(0\),
\[
 -(d-2)\left(\frac{\alpha}{\sin\alpha}\right)^{d-2}
       \int_0^1\Psi(\alpha t)t^{d-3}
                    \left(\frac{\sin(\alpha t)}{\alpha t}\right)^{d-3}\,dt .
                                                                    \tag{4}
\]
It is a smooth even function of the signed angle, because smooth zonal \(\Psi\) extends evenly across the pole. It is uniformly small in \(C^2\), and similarly in any fixed finite order, for small inputs. This calculation replaces the higher jet conditions in [NRZ §4, equations (35)–(36)](https://www.math.kent.edu/~ryabogin/NRZKlee5.pdf#page=21).

The map \((R,r)\mapsto (R^{d-1}+r^{d-1}, R^{d-2}-r^{d-2})\) is smoothly invertible near \((1,1)\). Solve for \(R,r\) using \(\Phi\) and (3) with the smooth value (4) at zero. On the overlap they coincide with the known meridian since it satisfies (2)–(3) and is in the same local inverse chart. At the two poles they are smooth even functions of polar angle, which is exactly smooth rotational extension in a local tangent chart. Thus the resulting full radial function is smooth and \(C^2\)-close to the unit sphere; in the spherical Hessian bound the apparently singular polar term \(R'\cot\alpha\) or \(r'\cot\alpha\) is bounded by the \(C^2\) norm using the zero derivative at the pole. The radial hypersurface consequently gives a strictly convex body of positive curvature. Near the equator there is no gluing issue because that entire belt was already constructed.

For the normals \(s<a\) we get central volume \(M\) and vanishing height derivative, using (2) and the prescribed extension, or evenness in the transverse coordinate for \(s=0\). For \(s\ge a\) the original two endpoints and the entire slice between them are unchanged: in the completed strictly concave meridian \(f\), \(f-|L|\) is strictly concave, is positive inside those endpoints, and cannot have any new positive interval outside. The two original integral equations therefore still hold. Axial sections use the seed at the equatorial waist. Brunn concavity makes each stationary section a global maximum; the maximum is unique because between two different heights the Minkowski combination of their compact sections lies in the interior of a strictly convex body, giving strict increase over the Brunn–Minkowski lower bound. This proves the theorem.

## 4. A continuum of congruence classes at identical unsigned data

Take \(M\equiv m_*\). Choose nonzero smooth functions \(h_i\) with pairwise disjoint compact supports in the slope interval. Make their amplitudes so small that every signed sum \(h_\epsilon=\sum_{i\ge1}\epsilon_i h_i\), \(\epsilon_i\in\{1,-1\}\), is smooth and inside the theorem's ball. For example, take all the supports inside a fixed compact subinterval and bound \(\|h_i\|_{C^{k+i}}\) by \(\varepsilon 2^{-i-2}\). These profiles have identical pointwise absolute values; the bodies have the same maximum volume and the same unsigned distance in every orientation. They are not balls, as a translated ball has a linear signed offset and these offsets are nonzero but vanish on an open set.

A nonball smooth body of revolution in \(d\ge3\) has at most one unoriented rotation axis after centering at its centroid. Indeed, if the support were zonal about two nonparallel axes, its spherical gradient would be parallel to both projected axis vectors at each direction outside their span; these vectors are independent there. The gradient would vanish on a dense set, giving a ball. Any isometry between the constructed bodies hence preserves \(\mathbb R e\) as a line, acting on its direction by \(\pm1\), with a translation along that line. In terms of their signed offsets it can therefore only multiply the zonal profile by an overall sign and add a linear axial term. This latter term is zero because all profiles vanish on open ranges of normals with \(u\cdot e\ne0\). Distinct sign sequences with first sign fixed cannot differ by an overall sign, so their bodies are pairwise noncongruent. This gives continuum many bodies for one pair of data and answers Question 4.
