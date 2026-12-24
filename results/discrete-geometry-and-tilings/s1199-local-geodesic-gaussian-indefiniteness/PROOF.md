# The geodesic Gaussian is indefinite on every open patch of a nonflat locally symmetric space

Research draft. The new scope considered here is **every open patch**. The entire-profile mechanism itself is due to [Qianghao Wu, aiXiv:2612.02324, §3](https://aixiv.online/pdf/2612.02324), and the all-scale global hyperbolic-plane theorem is due to [Z. He, Zenodo, 3 December 2026](https://doi.org/10.5281/zenodo.24802470), as documented by Wu in §4. The explicit local complex singularities below strengthen the scope, not the priority of either global result.

**Theorem.** Let \(M\) be a connected locally symmetric Riemannian manifold without boundary. If \(M\) is not flat, then for every \(\lambda>0\) and every nonempty open \(U\subset M\), the function \(K(p,q)=e^{-\lambda d_M(p,q)^2}\) is not positive definite on \(U\) (with the ambient distance restricted to \(U\)). If \(M\) is flat, every point has small enough open neighborhoods on which it is positive definite for every \(\lambda>0\). 

The local conclusion is stronger than a global negative result. In particular, arbitrarily small balls in \(\mathbb H^2\) and in \(\mathbb S^2\) have indefinite finite Gram matrices at every prescribed \(\lambda>0\).

## 1. One exact geodesic segment forces an entire cross profile

Let \(K(x,y)=e^{-\lambda d(x,y)^2}\) be positive definite on a metric set containing a distance-preserving segment \(\gamma:I\to X\), an open interval of real parameters, and a point \(q\). Positivity gives vectors \(\phi(p)\) in a real Hilbert space with \(\langle\phi(p),\phi(p')\rangle=K(p,p')\): take the linear span of the formal symbols \(\phi(p)\), quotient by the null space of their Gram form, and complete.

For real \(s\in I\), the real \(\ell^2\) vector
\[
 v(s)=e^{-\lambda s^2}\left(\frac{(\sqrt{2\lambda}\,s)^m}{\sqrt{m!}}\right)_{m\ge0}
\]
has \(\langle v(s),v(t)\rangle=e^{-\lambda(s-t)^2}\). Hence \(v(s)\mapsto\phi(\gamma(s))\) extends to an isometry between the two closed real linear spans. The real linear functional on the first span induced by pairing the image with \(\phi(q)\) is bounded. Extend it to all of \(\ell^2(\mathbb R)\) by orthogonal projection; let \(b=(b_m)_{m\ge0}\in\ell^2(\mathbb R)\) be its representing vector. Thus for \(s\in I\),
\[
 e^{-\lambda d(\gamma(s),q)^2}
 =e^{-\lambda s^2}\sum_{m\ge0} b_m
            \frac{(\sqrt{2\lambda}\,s)^m}{\sqrt{m!}}.
\]
The series, with \(s\) replaced by \(z\in\mathbb C\), converges uniformly on each compact disk by Cauchy–Schwarz and \(\sum_{m\ge0}(2\lambda |z|^2)^m/m!=e^{2\lambda |z|^2}\). It therefore defines an **entire function** \(E_q(z)\) agreeing with the cross profile on \(I\). In this calculation the coefficients are fixed and there is no complex conjugation of \(z\).

## 2. Constant-curvature two-dimensional patches violate the entire-profile condition

First scale curvature to \(-1\) or \(+1\); this just rescales \(\lambda\). In either model choose a point of the patch, a unit geodesic \(\gamma\) through it with \(\gamma(0)\) that point, and a short perpendicular segment from \(\gamma(0)\) to \(q\ne\gamma(0)\) in the patch. The parameter interval \(I\) about zero and perpendicular length \(r>0\) can be as small as desired. On that interval \(\gamma\) is distance-preserving, and the right-triangle laws give, respectively,
\[
 \cosh d(\gamma(s),q) = (\cosh r)\cosh s,\qquad
 \cos d(\gamma(s),q) = (\cos r)\cos s.
\]

Use \(\Omega=\mathbb C\setminus(-\infty,-1]\) and the holomorphic function \(a(z)=(\operatorname{arcosh}z)^2\) on \(\Omega\). The usual branch on \(\mathbb C\setminus(-\infty,1]\) has opposite boundary values \(\pm i\arccos x\) on \(-1<x<1\), so their squares join holomorphically by the local Morera theorem; at 1 the local inverse of the entire power series \(\cosh\sqrt u=1+u/2+\cdots\) gives the extension. Thus \(a(x)=-(\arccos x)^2\) on \((-1,1)\) and
\[
 a'(x)=\frac{2\arccos x}{\sqrt{1-x^2}}
    \sim\frac{\sqrt{2}\pi}{\sqrt{1+x}}\quad(x\downarrow-1).
\]
Both \(g_-(z)=e^{-\lambda a(z)}\) and \(g_+(z)=e^{+\lambda a(z)}\) have finite nonzero limits at \(-1\) on the right, whereas the absolute values of their derivatives diverge there like positive constants times \((1+x)^{-1/2}\).

In the hyperbolic case let \(A=\cosh r>1\). The entire function forced by §1 would agree on \(I\) with \(g_-(A\cosh z)\). Continue the identity in the component of \(\{z:A\cosh z\in\Omega\}\) containing \(I\); this component contains the entire path \(z=i\theta\) for \(0\le\theta<\theta_*=\arccos(-1/A)\), since \(A\cos\theta>-1\). Along the path,
\[
 \frac{d}{d\theta}g_-(A\cos\theta)
      =-A\sin\theta\,g_-'(A\cos\theta).
\]
Its absolute value tends to infinity as \(\theta\uparrow\theta_*\), since \(\theta_*\in(\pi/2,\pi)\). This contradicts the boundedness of \(iE'_q(i\theta)\) near the finite endpoint.

In the spherical case let \(A=\cos r\in(0,1)\). The forced entire function agrees on \(I\) with \(g_+(A\cos z)\). The component of \(\{z:A\cos z\in\Omega\}\) containing \(I\) contains the real segment from \(0\) to \(\pi\), since \(A\cos z\in[-A,A]\) there. It also contains \(z=\pi+i\theta\) for \(0\le\theta<\theta_*=\operatorname{arcosh}(1/A)\), where \(A\cos z=-A\cosh\theta>-1\). The continued profile has derivative \(-A\sinh\theta\,g_+'(-A\cosh\theta)\) along this path, whose absolute value diverges as \(\theta\uparrow\theta_*>0\). Again an entire function cannot have this behavior. Only the original short segment and nearby \(q\) were used as data in either proof; the rest of the path only continues a scalar formula.

## 3. Transfer to local symmetric and flat spaces

Use the standard Cartan/de Rham local structure: each point of a locally symmetric Riemannian manifold has a neighborhood locally isometric to a product of Euclidean, simply connected irreducible compact-type and simply connected irreducible noncompact-type symmetric factors. See, for example, Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chs. IV–V; the local extension theorem is also [Ballmann, Appendix B, Theorem B.5](https://people.maths.ox.ac.uk/~joyce/Nairobi2019/BallmannKahlerManifolds.pdf#page=144). The curvature tensor is parallel, so on a connected nonflat space at least one factor is curved at each point. Every noncompact-type factor contains a totally geodesic hyperbolic plane up to a scale, by [Da Costa–Mostajeran–Ortega–Said, Lemma 6.5](https://arxiv.org/pdf/2310.19270#page=11). Every simply connected irreducible compact-type factor contains a totally geodesic round sphere of dimension at least two, by [Helgason, Theorem 1.1(ii)](https://www.heldermann-verlag.de/jlt/jlt17/helgala2e.pdf#page=2), and hence a great two-sphere. By homogeneity we can center such a plane or sphere at the chosen point of the model. Its slice in the product is totally geodesic.

Use a sufficiently small ball in that surface inside the given ambient open set. Its short minimizing intrinsic segments are also ambient minimizing: such a segment is an ambient geodesic contained in a sufficiently small strongly convex ambient neighborhood, and that ambient minimizing geodesic is unique there. One may first shrink to a smaller ambient normal convex ball and then choose the surface patch small enough that its intrinsic segments remain there. The local isometry and restriction therefore preserve all distances used by the two-dimensional argument; there is no need to assert that a full sphere is an isometric subspace for ambient distances. This proves the nonflat conclusion including locally symmetric quotients. In the flat case a small strongly convex normal neighborhood is isometric for its ambient distances to a Euclidean ball. The usual Euclidean Gaussian is positive definite (for example, expand \(e^{2\lambda\langle x,y\rangle}\) into Gram kernels of tensor powers and multiply by the positive diagonal factors \(e^{-\lambda\|x\|^2}\)).

## Priority and scope

Wu's entire continuation of exact Gaussian feature profiles along geodesics is the input in §1. The extension here is the explicit finite complex singularity of a short transverse cross profile, which rules out positivity on any open patch of a curved constant-curvature surface, and hence on curved locally symmetric spaces via §3. He already proves global nonpositivity on the hyperbolic plane; Wu and earlier work give global obstructions for closed and nonsimply-connected complete manifolds. Neither global conclusion is a new claim of this note. This is not a claim that every sampled Gram matrix in a curved patch is indefinite, or a claim about a general curved manifold without a suitable totally geodesic surface.
