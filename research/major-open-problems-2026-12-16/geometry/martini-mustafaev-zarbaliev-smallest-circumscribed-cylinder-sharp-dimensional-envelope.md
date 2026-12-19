# Sharp dimensional envelope for the smallest circumscribed cylinder

For an origin-symmetric convex body \(K\subset\mathbf R^n\), let
\[
 {\cal C}(K)=\min_{u\in S^{n-1}}\frac{2\rho_K(u)\,b_K(u)}{V_n(K)},\qquad
 \Lambda_n=\sup_K {\cal C}(K),
\]
where \(\rho_K\) is its radial function and \(b_K(u)=V_{n-1}(K|u^\perp)\) is its brightness. This is the volume ratio of its smallest circumscribed cylinder: the direction-\(u\) cylinder made of all lines parallel to \(u\) hitting \(K\), capped at opposite support planes through \(\pm\rho_K(u)u\), has constant fiber length \(2\rho_K(u)\). The ratio is affine invariant.

**Theorem.** For every \(n\ge2\), \(\Lambda_n<\sqrt n\). In dimensions \(n=4^r\) there is an origin-symmetric polytope with exact value
\[
 {\cal C}(K)=\sqrt n-\frac{\sqrt n-1}{n/2+1}.
\tag{1}
\]
In particular,
\[
                     \limsup_{n\to\infty}\Lambda_n/\sqrt n=1 .
\]
This differs strictly from the ellipsoid coefficient \(\sqrt{2/\pi}\). We do not assert the limit in all dimensions or any exact global extremizer.

**Scope and priority.** The [introduction of Martini–Mustafaev–Zarbaliev, *Aequationes Mathematicae* 99 (2025)](https://link.springer.com/article/10.1007/s00010-024-01109-6) explicitly asks for this maximum over centered convex bodies. Their credit to Petty concerns the opposite extremization (the minimum over bodies of the **largest** cylinder). The present proof uses existing real unbiased orthonormal bases solely as a geometric input; it makes no claim to a new basis construction. Targeted searches did not locate the dimensional envelope above.

## 1. Cone covariance gives the universal upper bound

Write \(g=\|\cdot\|_K=h_{K^\circ}\), and let \(X\) be the random vector \(\nabla g\) evaluated on a radial boundary point distributed according to cone measure. Equivalently, take the gradient at a uniformly distributed point of \(K\): the gradient is constant on almost every ray. The gradient takes values in \(K^\circ\). Cauchy's projection formula gives, for any nonzero \(u\),
\[
 \frac{2\rho_K(u)b_K(u)}{V_n(K)}
      = \frac{n\,\mathbb E|\langle X,u\rangle|}{h_{K^\circ}(u)}             \tag{2}
\]
using one-homogeneous extensions for numerator brightness and denominator gauge. In fact at almost every radial boundary point \(x\), \(\nabla g(x)=\nu(x)/(x\cdot\nu(x))\), while cone measure is \((x\cdot\nu(x))\,dS(x)/(nV_n(K))\).

The matrix \(\Sigma=\mathbb E XX^{\mathsf T}\) is positive definite. To see it, fix a unit \(u\) and a bound \(R\) on the radius of \(K^\circ\). For all directions \(w\) sufficiently near \(u\), a support maximizer of \(K^\circ\) in direction \(w\) has inner product with \(u\) at least \(h_{K^\circ}(u)-2R|u-w|>0\). Such directions have positive cone measure, since \(K\) contains a ball, and differentiability gives a support maximizer there almost everywhere. Under \(K\mapsto A K\) the gradient distribution becomes that of \(A^{-\mathsf T}X\), by the affine transformation of cone measure and the chain rule. Taking \(A=\Sigma^{1/2}\), we may assume \(\Sigma=I\).

Now let \(x_*\in K^\circ\) have maximal norm \(R_*\). Since \(\mathbb E|X|^2=n\), \(R_*\ge\sqrt n\). Set \(u_*=x_*/R_*\), so \(h_{K^\circ}(u_*)=R_*\). By Cauchy–Schwarz \(\mathbb E|\langle X,u_*\rangle|\le1\), and (2) gives \({\cal C}(K)\le n/R_*\le\sqrt n\). In fact the first inequality is strict: in a whole angular neighborhood of \(u_*\), the preceding support-maximizer estimate gives \(\langle X,u_*\rangle>1\) on a set of positive cone measure because \(R_*\ge\sqrt n>1\). Hence \(|\langle X,u_*\rangle|\) cannot be almost surely constant equal to one. The supremum over \(K\) is attained: put the bodies in symmetric John position \(\mathbb B\subset K\subset\sqrt n\,\mathbb B\); this class is compact and radial functions, brightness and volumes vary uniformly continuously under Hausdorff convergence there. Thus \(\Lambda_n<\sqrt n\).

## 2. A transitive union of unbiased bases attains the envelope to \(O(n^{-1/2})\)

Say that a collection of real orthonormal bases is mutually unbiased if every cross-basis inner product has magnitude \(1/\sqrt n\). In dimension \(n=4^r\) we use the established collection of \(L=n/2+1\) such bases constructed in [Gow, arXiv:1410.4059, §§4–5 and Corollary 2 with \(q=2\)](https://arxiv.org/pdf/1410.4059#page=13). We need that their **signed vectors** form one orthogonal orbit, not merely that the bases are permuted transitively. This follows directly from the cited construction: the bases are common one-dimensional eigenspaces of the indicated abelian subgroups of \(X(E_f)\); the commutators of \(E_f\) are central and act by scalars in that representation, so \(X(E_f)\) permutes each such basis's eigenlines. Its irreducibility forces the action on the eigenlines of one basis to be transitive, since the span of a proper orbit would be invariant. The group \(R(G)\) in the construction moves the bases transitively, and adjoining \(-I\) handles signs. This verifies the required orbit property from the established construction.

Take \(P\) to be the convex hull of all those signed vectors and set \(K=P^\circ\). Their uniform distribution is precisely the cone-gradient distribution in (2): a direction of differentiability exposes one of these vectors, and invariance under the transitive orthogonal action makes every such vector equally likely.

For a signed basis vector \(v\), put \(\operatorname{sgn}(0)=0\). Within its own basis the signed vector sum divided by \(n\) gives \(v/n\). In a different basis \(B\), its exact orthonormal expansion is
\(\sum_{w\in B}\langle v,w\rangle w=v\), with all \(|\langle v,w\rangle|=1/\sqrt n\). Thus the signed vector sum divided by \(n\) gives \(v/\sqrt n\). The choice of signs for the listed representatives of the bases is immaterial, since changing a vector's sign does not change \(\operatorname{sgn}(\langle v,w\rangle)w\). Averaging proves
\[
 \mathbb E[\operatorname{sgn}(\langle v,X\rangle)X]
          = \left(\frac1{Ln}+\frac{L-1}{L\sqrt n}\right)v .
\]
Consequently \(\mathbb E|\langle X,u\rangle|\ge
(1/(Ln)+(L-1)/(L\sqrt n))\langle v,u\rangle\) for every signed basis vector \(v\). Maximize the right side over \(v\) to obtain the same factor times \(h_P(u)\). Equality holds at any \(u=v\): \(h_P(v)=1\) and the absolute inner products have exactly the stated within-basis and cross-basis averages. In (2) the exact minimum is therefore
\[
 {\cal C}(K)=\frac{1+(L-1)\sqrt n}{L}
            =\sqrt n-\frac{\sqrt n-1}{n/2+1},
\]
as claimed. Together with §1 this proves the sharp asymptotic coefficient along the indicated dimensions and hence the global limsup.
