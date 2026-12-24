# Smooth rigidity behind the equichordal tangent-section counterexamples

**Theorem.** Let \(d\ge3\), and let \(L\subset\operatorname{int}K\) be convex bodies with \(C^4\) boundaries of strictly positive principal curvatures. Suppose the contact \(x\) on each supporting hyperplane of \(L\) is equichordal for its section of \(K\), and write \(c(x)\) for its chord length. Then either the two bodies are concentric balls, or both are bodies of revolution about the **same axis**. In the nonball case the distance along a tangent unit vector \(u\) from \(x\) to \(\partial K\) is
\[
        r(x,u)=\frac{c(x)}2\left(1+\tfrac12\langle\nabla c(x),u\rangle\right).
        \tag{1}
\]
The inner meridian and \(c\) obey exactly the ODE of the companion counterexample, after choice of the axial orientation and origin. This is a necessary smooth normal form; we do not claim that every unrestricted positive choice of its ODE parameters produces a convex outer envelope.

This concerns [Aguilar–Arteaga, Ayala–Figueroa, Jerónimo–Castro and Morales–Amaya, Conjecture 2](https://arxiv.org/pdf/2308.02956v2#page=3), separately refuted by the [companion's analytic examples](./aguilar-ayala-jeronimo-morales-tangent-equichordal-sections-not-spheres.md). In contrast with the [constant-across-tangencies theorem of Jerónimo–Castro et al.](https://arxiv.org/pdf/2108.12753#page=17), the common length \(c(x)\) within the tangent section is allowed to vary. Here the exact radial form is forced by continuation of an angular identity at simple complex poles, even though no spatial analyticity is assumed.

## 1. The endpoint compatibility equation

Let \(M=\partial L\), let \(S=D n\) be its positive shape operator with outward unit normal \(n\), and use the induced metric and covariant derivative. All tangent derivatives of the endpoint function \(r(x,u)>0\) used below exist: the boundary intersection \(y=x+r u\) is transverse, as the outward normal of \(K\) at \(y\) has strictly positive dot product with \(u\) since \(x\in\operatorname{int}K\). The implicit function theorem gives \(r,c\) of class \(C^3\) in the applicable local variables. Put \(p=\nabla c\) and
\[
 w(x,u)=\log\frac{r(x,u)}{c(x)-r(x,u)}.
\]
It is odd in \(u\), since \(r(x,u)+r(x,-u)=c(x)\).

Fix orthogonal tangent unit vectors \(u,v\) and let \(u\) rotate toward \(v\) in their two-plane, with derivative denoted by \(\partial_\phi\). Put \(\kappa=\langle Su,v\rangle/\langle Su,u\rangle\) and \(V=v-\kappa u\), so \(\langle SV,u\rangle=0\). For the fixed endpoint \(y=x+r u\), the points near \(x\) where \(y\) stays in the tangent hyperplane are the level set \(\langle y-x,n(x)\rangle=0\). Its derivative at \(x\) is \(r\langle Su,\cdot\rangle\ne0\); any \(V\) in its kernel is the velocity of a curve in that level set. Along it, the ray direction to the fixed \(y\) has covariant velocity \(-v/r\) and the radial derivative is \(-\langle V,u\rangle=\kappa\). Write \(D_V\) for the base derivative holding \(u\) covariantly parallel. Thus
\[
 D_V r-r_\phi/r=\kappa .
\]
For the opposite fixed endpoint, use the same \(V\). Its covariant angular velocity is \(-v/(c-r)\); the angular derivative of its radial function along \(v\) is \(r_\phi\), by antipodal sum. Hence \(D_V(c-r)-r_\phi/(c-r)=-\kappa\). Adding gives \(w_\phi=dc(V)\). In the first equation substitute \(r=c e^w/(1+e^w)\), to obtain the exact two identities
\[
       w_\phi=\langle p,V\rangle,\qquad
       c D_V w=2\kappa+(\kappa-w_\phi)e^w+(\kappa+w_\phi)e^{-w}.
       \tag{2}
\]

## 2. Angular poles force the limaçon

At a fixed \(x\), restrict to any tangent two-plane on which the compression of \(S\) has unequal eigenvalues \(a>b>0\). In its orthonormal eigenframe write \(u=(\cos\phi,\sin\phi)\), \(v=(-\sin\phi,\cos\phi)\), and let \(p_1,p_2\) be the components of \(p\) there. With \(D=a\cos^2\phi+b\sin^2\phi\), (2) gives
\[
       \kappa=D'/2D,\qquad
       w_\phi=\frac{-p_1 b\sin\phi+p_2 a\cos\phi}{D}.
       \tag{3}
\]
The odd primitive is
\[
 w=p_1 b\int_0^{\cos\phi}\frac{dz}{b+(a-b)z^2}
       +p_2 a\int_0^{\sin\phi}\frac{dz}{a-(a-b)z^2}.
       \tag{4}
\]
Indeed the derivatives agree, and the difference of two odd primitives on the real circle must vanish. This supplies complex continuation locally along any path avoiding the zeros of \(D\).

We detail the moving-pole issue for the **base derivative** in (2). Extend the fixed two-plane by the first two vectors of a locally orthonormal tangent frame with vanishing covariant derivatives at \(x\). The compressed shape operator has smooth simple eigenvalues and smooth local eigenframe in this family. Its rotation within the chosen plane contributes only angle-shift multiples of \(w_\phi\) when taking a base derivative at \(x\); keeping the original planar coordinates fixed there is precisely covariant parallel differentiation. Each simple complex zero \(\phi_0(x')\) of \(D\) continues smoothly for nearby base points \(x'\), with residue \(\lambda(x')\) for \(w_\phi\). On a fixed small complex disk about \(\phi_0(x)\), subtract \(\lambda(x')/(\phi-\phi_0(x'))\) from (3); the remainder is holomorphic on the disk and differentiable in \(x'\). Integrate from a fixed point in the disk, fixing its constant by an initial path from the real circle avoiding the nearby poles. Thus in a chosen branch
\[
             w=\lambda(x')\log(\phi-\phi_0(x'))+h(x',\phi)
\]
with \(h\) holomorphic in \(\phi\) on the disk and differentiable in \(x'\). Differentiating at \(x\) produces only a logarithm and a meromorphic term of pole order at most one (including the angle-shift term). Multiplication by the meromorphic components of \(V=v-\kappa u\), each of pole order at most one, shows that \(cD_V w\) has the form \(A(z)+B(z)\log z\) for \(z=\phi-\phi_0(x)\), with \(A\) meromorphic of pole order at most two and \(B\) of pole order at most one. All assertions concern continuation in angle, not analyticity of the bodies in space.

In (2) the right-hand side is \(2\kappa+F_-(z)z^\lambda+F_+(z)z^{-\lambda}\), where \(F_\mp=(\kappa\mp w_\phi)e^{\pm h}\). Each of these has at most a simple pole, and its residue is nonzero unless \(1/2\mp\lambda=0\), since the residue of \(\kappa=D'/2D\) is \(1/2\). The real identity extends along the same paths by the holomorphic identity theorem. Let \(T\) denote monodromy about \(z=0\) and \(\eta=e^{2\pi i\lambda}\). Applying \((T-1)^2\) kills the left side as well as \(2\kappa\), giving
\[
      (\eta-1)^2 F_- z^\lambda+(\eta^{-1}-1)^2 F_+ z^{-\lambda}=0.
\]
If \(\eta\ne\pm1\), this equation and its continuation by one loop force both terms to vanish identically, impossible because \(\kappa\) has a pole. If \(\eta=-1\), \(\lambda\) is a real half-integer. For \(\lambda>0\) the \(F_+z^{-\lambda}\) term has leading exponent \(-1-\lambda\) with nonzero coefficient; the other starts no earlier than \(-1+\lambda\). If \(\lambda<0\), exchange the roles. Cancellation is again impossible. Consequently \(\lambda\) is an integer. When \(|\lambda|\ge2\) the corresponding dominant term has pole order \(1+|\lambda|>2\), incompatible with the left side. Thus \(\lambda\in\{-1,0,1\}\).

At the pole \(\cos\phi=i\sqrt{b/(a-b)}\), \(\sin\phi=\sqrt{a/(a-b)}\), the residue of (3) is
\[
     -\frac{i p_1\sqrt b}{2\sqrt{a-b}}
           -\frac{p_2\sqrt a}{2\sqrt{a-b}} .
\]
Therefore every anisotropic compressed two-plane obeys \(p_1=0\) and \(p_2=0\) or \(|p_2|=2\sqrt{1-b/a}\). This conclusion applies in particular to two-planes spanned by principal vectors.

At any nonumbilic point with \(p\ne0\), pair each strictly larger principal direction with one of least curvature to see that \(p\) lies in the least-curvature eigenspace. Pair \(p/|p|\) with each larger direction; the same magnitude \(|p|=2\sqrt{1-b/a}\) forces all larger curvatures to be equal. The least eigenspace must be one-dimensional: otherwise a line therein would give a projection of \(p\) strictly between \(0\) and that allowed magnitude, when paired with any larger direction. It follows that
\[
             S=a(I-p\otimes p/4).                 \tag{5}
\]
At a nonumbilic point with \(p=0\), the spectral gap is bounded away from zero nearby. The just-derived magnitude relation would keep nonzero gradients nearby bounded away from zero. By continuity \(p=0\) in a neighborhood. Then \(w=0\) by the first of (2) and oddness, and the second gives \(\kappa=0\) for all pairs, a contradiction. At an umbilic point in the closure of the nonumbilic locus, (5) gives \(p=0\) by continuity. In an open umbilic region the first equation in (2) gives \(w=\langle p,u\rangle\) on every unit tangent sphere. There \(V=v,\kappa=0\), and the second equation gives
\[
       c\nabla^2 c(v,u)=-2\langle p,v\rangle\sinh(\langle p,u\rangle).
\]
Exchange \(u,v\); Hessian symmetry and strict increase of \(\sinh z/z\) in \(|z|>0\) preclude a nonzero \(p\), by choosing two nonzero unequal absolute projections. Thus \(p=0\) at every umbilic, and (5) holds globally with positive \(a\).

For (5), the first equation of (2) now reads \(w_\phi=\langle p,v\rangle/[1-\langle p,u\rangle^2/4]\) on every great circle of the tangent sphere. Its odd primitive is \(2\operatorname{artanh}(\langle p,u\rangle/2)\). The resulting \(r\) is (1), including at \(p=0\). The fixed-endpoint differentiation can now be performed for any \(V\) with \(\langle SV,u\rangle=0\): the exact computation of the companion's endpoint derivative gives \((I+c\nabla^2c/4+p\otimes p/2)(V,u)=0\). As this holds for every \(u,V\), the two symmetric forms are proportional (apply \(S^{-1}\) and use that every vector is an eigenvector). In particular
\[
            I+\frac c4\nabla^2c+\frac12p\otimes p=\mu S .
            \tag{6}
\]

## 3. Global axis and meridian

On a connected component of \(\{g=|p|>0\}\) put \(e_s=p/g\) and \(E=e_s^\perp\) in the tangent space. The mixed and rotational components of (6) give \(V(g)=0,\ \nabla_{e_s}e_s=0,\ \nabla_V e_s=kV\) for \(V\in E\), with one scalar \(k\). Write \(b=a(1-g^2/4)\). The meridian component of (6), compared with a rotational one, gives
\[
             g_s=(1-g^2/4)gk-3g^2/c .
             \tag{7}
\]
Subscript \(s\) denotes \(e_s\)-derivative. Codazzi applied to \(e_s,V\) gives \(V(b)=0,\ a_s=(b-a)k\), hence \(V(a)=0\). Also \([V,e_s]\) lies in \(E\), so \(V(g_s)=0\) and (7) gives \(V(k)=0\). The sectional curvature of \(\operatorname{span}(e_s,V)\) for unit \(V\in E\) is both \(ab\) by the Gauss equation and \(-k_s-k^2\) by \(\nabla_Ve_s=kV,\ \nabla_{e_s}e_s=0\).

Set \(q=k e_s+a n,\ \sigma=(a^2+k^2)^{1/2}\), and define an ambient direction and a center
\[
       \ell=(a e_s-k n)/\sigma,\qquad B=x-q/\sigma^2.
\]
For \(V\in E\), \(D_Ve_s=kV,\ D_V n=aV\), so \(D_V\ell=D_V B=0\). Along \(e_s\), \(D_s e_s=-b n,\ D_s n=b e_s\), and the equations for \(a_s,k_s\) give \(D_s q=-kq,\ \sigma_s=-k\sigma,\ D_s\ell=0,\ D_s B=(a/\sigma)\ell\). Thus \(\ell\) is constant and all the centers \(B\) lie on a fixed line \(\mathcal A\) on this component. The perpendicular distance to \(\mathcal A\) is \(R=1/\sigma\). Since \(R_s=kR\), (7) and Codazzi imply that
\[
        \frac{g c^3}{aR}=\beta>0
\]
is constant, along \(e_s\) and along \(E\). As \(a\) has a positive uniform lower bound on the compact positively curved hypersurface, approaching any boundary point of this regular component, where \(g\to0\), forces \(R\to0\). Hence its boundary in \(M\) lies on \(\mathcal A\). Strict convexity gives at most two intersections with that line, and \(M\setminus\mathcal A\) is connected as \(M\) is homeomorphic to \(S^{d-1}\), \(d-1\ge2\). The component is nonempty, open and closed relative to \(M\setminus\mathcal A\), and so equals it. Its \(E\) directions are exactly the tangents of the rotation-orbit spheres around \(\mathcal A\), as both are orthogonal to the span of \(q,\ell\). Infinitesimal rotations are thus tangent to all of \(M\) (including axes by continuity), making \(M\) and \(c\) rotation invariant globally. The line intersects the interior: the midpoint of two distinct opposite points of a nonpolar rotation orbit lies on the line and in the interior by strict convexity. There are exactly two poles.

In the resulting meridian use the tangent angle \(\theta\) oriented in the direction of increasing \(c\). Then \(aR=\sin\theta\), \(R_s=\cos\theta,\ Z_s=\sin\theta\), and \(\theta_s=b=a(1-g^2/4)\). The conserved relation is \(g c^3=\beta\sin\theta\). With \(U=R/\sin\theta\) this gives precisely the three equations
\[
 \Delta=1-\frac{\beta^2\sin^2\theta}{4c^6},\qquad
 c'=\frac{\beta U\sin\theta}{c^3\Delta},\qquad
 U'/U=\frac{\beta^2\sin\theta\cos\theta}{4c^6\Delta},\qquad
 Z'=\frac{U\sin\theta}{\Delta}
\]
of the counterexample, with finite positive polar \(U(0)=1/a(0)\). Here primes denote \(\theta\)-derivatives. Finally every \(y\in\partial K\) lies in some supporting plane to \(L\): \(h_L(n)-y\cdot n\) has both signs on the sphere by separation and using the opposite direction. At its zero \(y\) is exactly one of the endpoints from \(x\) prescribed by (1). Thus all of \(\partial K\) is the envelope of these rotationally invariant data and has the same axis.

If there is no regular component, \(p=0\) everywhere, so \(c\) is constant and \(S=aI\). Codazzi gives constant \(a\) in dimension at least two on the boundary, and \(n-a x\) is constant. Thus \(L\) is a ball; (1) and the same endpoint covering give a concentric sphere for \(\partial K\).
