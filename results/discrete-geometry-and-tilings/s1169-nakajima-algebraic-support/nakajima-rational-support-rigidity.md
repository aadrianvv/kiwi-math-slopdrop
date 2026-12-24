# Nakajima rigidity for rational support functions

Independently checked research draft, 17 December 2026. **Scope:** a rational-function case of the higher-dimensional Nakajima problem, not the general smooth or analytic case. A separate relative statement handles arbitrary centrally symmetric polynomial gauges. The Euclidean theorem admits rational denominators of arbitrary degree and does not assume any symmetry of their polar divisors.

**Theorem A.** Let \(K\subset\mathbb R^n\) be a convex body, \(n\ge3\), with support function on \(S^{n-1}\) equal to the restriction of a rational function on
\[
  Q=\{z\in\mathbb C^n:z\cdot z=1\}
\]
that is regular in a neighborhood of the real sphere. For example, the support function may be a quotient of polynomials with denominator nowhere zero on the real sphere. If \(K\) has constant width and its orthogonal projections on all \(k\)-planes have the same \(k\)-volume for some \(2\le k\le n-1\), then \(K\) is a Euclidean ball up to translation.

**Theorem B.** Suppose \(K,K_0\subset\mathbb R^n\) have polynomial support functions on the unit sphere, \(n\ge3\), and \(K_0\) is centrally symmetric. If their width functions are proportional and their projection \(k\)-volumes are proportional for some \(2\le k\le n-1\), then they are homothetic.

Here polynomial or rational describes the support function on the sphere, not an algebraic parametrization of an arbitrary boundary. In particular Theorem A makes no assertion for general multivalued algebraic continuations of a support function.

## 1. Reduction to surface area on hyperplane projections

Write \(m=n-1\) and \(D_h=\nabla^2_S h+hI\), an endomorphism using the sphere metric. For a smooth support function the surface area measure density is \(\det D_h\). This formula remains valid without positive definiteness by adding \(\epsilon\) to \(h\), invoking the strictly positive smooth case and then continuity of area measure and of the density. Cauchy's projection formula gives \((n-1)\)-brightness as the cosine transform of surface area measure up to a fixed factor. This transform is injective on even measures: by Funk–Hecke, its even eigenvalues are nonzero. For example for even degree \(j\ge2\), the Rodrigues formula and integration by parts across zero for the kernel \(|t|\) give a nonzero multiple of the \((j-2)\)-nd derivative at 0 of \((1-t^2)^{j+(n-3)/2}\), which is nonzero; the degree-zero eigenvalue is plainly positive. This is the standard surface-area reduction used by Howard–Hug, cited below.

Translate the symmetric gauge to the origin and rescale to match widths. Then \(h=e+f\) for the support of \(K\), where \(e=h_{K_0}\) is even and \(f\) is odd. The reflected support is \(e-f\). Proportional hyperplane brightness is precisely
\[
 \frac{\det D_{e+f}+\det D_{e-f}}2=\beta\det D_e
 \tag{1}
\]
for a constant \(\beta>0\). In Theorem A rescale so \(e=1\). There, with \(\sigma_j\) denoting the elementary symmetric polynomial in eigenvalues,
\[
   \sum_{\substack{0\le j\le m\\ j\ {\rm even}}}\sigma_j(D_f)=\beta.
   \tag{2}
\]
Rational expressions and the sphere metric in (2) extend meromorphically to \(Q\), with the complex bilinear metric induced by \(z\cdot w=\sum_i z_iw_i\). This metric is nondegenerate on \(T_zQ=z^\perp\). The identity extends because the real sphere is Zariski dense in \(Q\), or by uniqueness from a totally real open analytic chart.

For lower projection orders \(k\), apply the hyperplane result inside each \((k+1)\)-plane to the two projected bodies. Restriction gives their support functions; in the rational case the restriction remains rational regular near its real sphere. To see the latter even without a single denominator initially, cover the real sphere by finitely many local rational representatives \(P_i/Q_i\), with some \(Q_i\ne0\) at each real point, and combine them as \((\sum_iP_i\overline{Q_i})/(\sum_iQ_i\overline{Q_i})\), where conjugation means coefficientwise. The common denominator is positive on the real sphere. The same width normalization holds in every subspace. If all these projected differences are translations, the degree-one homogeneous extension of \(f\) is linear on every \((k+1)\)-plane, and hence is additive on any pair of vectors by embedding them in one such plane. It is therefore globally linear. Thus it suffices to prove both claims when \(k=m\).

## 2. A nearest-point lemma on the complex quadric

Let \(D\subset Q\) be an irreducible algebraic divisor disjoint from the real sphere, and let \(W\subsetneq D\) be any proper algebraic closed subset containing the singular locus. There is a point \(u\in D\setminus W\) with nondegenerate tangent metric for which the second fundamental form \(\mathcal B\) of \(D\) in \(Q\), with respect to a complex bilinear unit normal, satisfies
\[
 \sigma_j(\mathcal B)\ne0 \quad (0\le j\le n-2).
 \tag{3}
\]

First, nearest points of \(D\) to a generic complex Euclidean center \(c\) avoid \(W\). Here and below nearestness uses the positive Hermitian Euclidean norm, not the bilinear metric. At a nearest point \(u\), the real scalar product with \(u-c\) vanishes on the complex contingent tangent cone to \(D\) at \(u\). This cone is a complex cone spanning a space of complex dimension at least \(n-2\). For clarity, in a holomorphic coordinate chart of the smooth \(Q\), the hypersurface \(D\) has a local equation whose first nonzero homogeneous part is \(P\), of some positive degree \(e\). Its contingent cone is the image of \(P^{-1}(0)\) under the chart's tangent map. To verify the direction from \(P(v)=0\), choose \(w\) with \(P(v+\zeta w)\) not identically zero, and apply Rouché near its root at 0 to the rescaled local equation \(\epsilon^{-e}F(\epsilon(v+\zeta w))\) for real \(\epsilon\downarrow0\). This gives rescaled points approaching \(v\). The opposite direction follows directly from the leading homogeneous term. Thus the cone is complex of dimension \(n-2\), and the vanishing real scalar product follows from first-order minimality for both signs of every cone direction. Over each \(u\in W\) the possible centers lie in a real affine annihilator of dimension at most \(2n-2(n-2)=4\). The incidence is semialgebraic, since the contingent cone can be defined by quantified real polynomial inequalities using limits of rescaled secants, and annihilation is another such condition. By the standard dimension bound from semialgebraic cell decomposition, all these centers form a set of real dimension at most \(2(n-3)+4=2n-2\). They cannot contain an open ball of centers. Choose \(c\) arbitrarily small outside this set, and take a nearest \(u\).

The chosen \(u\)'s stay in a fixed compact subset for sufficiently small \(c\), by comparison to any fixed point of \(D\). Also \(\inf_D\|u\|^2>1\): on \(Q\), writing \(u=x+i y\) with \(x,y\) real, one has \(x\cdot y=0\) and \(\|u\|^2=1+2|y|^2\), and a bounded sequence tending to norm 1 would limit to the real sphere in \(D\).

Set \(Z=\overline{u-c}\), \(\alpha=Z\cdot u\). First-order nearestness on the complex manifold \(D\setminus W\) gives \(T_uD=\{u,Z\}^{\perp}\), since \(Z\) is not proportional to \(u\) for small \(c\). Uniformly for the relevant compact family, the Gram matrix of \((u,Z)\) is a small perturbation of that of \((u,\bar u)\), whose determinant is \(1-\|u\|^4\), bounded strictly away from zero. Thus both this normal plane and its orthogonal complement are nondegenerate. In \(T_uQ\) choose a bilinear unit normal \(N\) proportional to \(Z-\alpha u\); its product \(\gamma=Z\cdot N\) is nonzero.

The tangent space \(\{u,Z\}^\perp\) has a bilinear-orthonormal frame uniformly close to a real Euclidean orthonormal frame when \(c\) is small. Indeed \(\{u,\bar u\}^\perp\) is the complexification of \(\operatorname{span}_{\mathbb R}\{x,y\}^\perp\). Apply the bilinear projection onto \(\{u,Z\}^\perp\) to a real orthonormal basis there. The projection is a small perturbation of the original one by the just-checked Gram inverse bound. The new frame's Gram matrix is close to \(I\); multiply by its inverse square root via the convergent binomial series to get the required orthonormal frame. For real coordinates \(w\) in this frame, in particular \(w\cdot w\ge0\) and \(\|w\|^2\le(1+o(1))w\cdot w\) uniformly as \(c\to0\). Meanwhile \(\Re\alpha\ge\|u\|^2-\|c\|\|u\|\) stays bounded strictly above 1.

Choose a holomorphic curve \(u(z)\) in \(D\) with \(u(0)=u\), \(u'(0)=w\). Twice differentiating the quadric condition gives \(u\cdot u''(0)=-w\cdot w\). Decompose \(u''(0)=-(w\cdot w)u+\mathcal B(w,w)N+\) a tangent vector. The quadratic term of \(\|u(z)-c\|^2-\|u-c\|^2\) is
\[
 \|w\|^2 |z|^2+
 \Re\!\left[z^2\big(-\alpha(w\cdot w)+\gamma\mathcal B(w,w)\big)\right].
\]
Minimality for all complex phases implies \(|-\alpha(w\cdot w)+\gamma\mathcal B(w,w)|\le\|w\|^2\). For real coordinate vectors in the frame it follows that the real part of the symmetric matrix \(\gamma\mathcal B\) is positive definite, uniformly for the chosen small \(c\). This real symmetric part is also its Hermitian part, so all eigenvalues of \(\gamma\mathcal B\) have positive real part. The polynomial \(\det(zI+\gamma\mathcal B)\) has all roots in the open left half-plane; each derivative does as well by Gauss–Lucas. None of its derivatives at zero vanish, proving (3).

## 3. Exclude every complex polar divisor in the Euclidean case

Suppose \(f\) in (2) had a polar divisor \(D\) of order \(\ell\ge1\). It is disjoint from the real sphere by the regularity hypothesis. Use §2, including in \(W\) any other poles, singularities and the subset where the generic leading polar coefficient is not nonzero. At the resulting smooth point \(u\), a local holomorphic equation \(t\) for \(D\) has \(f=t^{-\ell}q\) with \(q(u)\ne0\) and \(dt\ne0\). In the bilinear metric write \(\nabla t=\nu N\) at \(u\), with \(\nu\ne0\), where \(N\) is the unit normal from §2. Use a local bilinear-orthonormal frame with first vector proportional to \(\nabla t\), possible holomorphically since the gradient is nonisotropic near \(u\), and remaining vectors tangent to the level sets of \(t\).

The normal diagonal entry of \(D_f=\nabla^2 f+fI\) has leading order \(t^{-\ell-2}\) with coefficient \(\ell(\ell+1)q(u)\nu^2\). Mixed entries are \(O(t^{-\ell-1})\). The tangential block has leading order \(t^{-\ell-1}\) with coefficient \(\ell q(u)\nu\mathcal B\), because the tangential restriction of \(\nabla^2t\) equals \(-\nu\mathcal B\). These assertions follow from
\[
 \nabla^2(t^{-\ell}q)=\ell(\ell+1)qt^{-\ell-2}dt\otimes dt
 -\ell t^{-\ell-1}(q\nabla^2t+dt\otimes dq+dq\otimes dt)
 +t^{-\ell}\nabla^2q .
\]
The lower-order term \(fI\) does not affect them. Compute leading coefficients along a local holomorphic transverse curve through \(u\). For \(1\le j\le m\), the \(j\)-th elementary symmetric function is a sum of principal minors. Only terms using the normal diagonal have possible pole order \(j(\ell+1)+1\). Pure tangential minors and terms using off-diagonal entries instead have order at most \(j(\ell+1)\). The coefficient at maximal order is
\[
 \ell(\ell+1)q(u)\nu^2\,(\ell q(u)\nu)^{j-1}\sigma_{j-1}(\mathcal B),
\]
nonzero by (3). In (2) take \(j=2\lfloor m/2\rfloor\ge2\), the largest even \(j\). Its pole order strictly exceeds that of all the other terms, contradicting (2).

Hence \(f\) has no polar divisor. As \(Q\) is smooth and affine, it is normal; a rational function with no codimension-one pole on a normal affine variety is regular, so \(f\) is the restriction of a polynomial. The next section finishes Theorem A and proves the relative polynomial statement independently.

## 4. Polynomial rigidity in every relative dimension

Subtract a linear function from \(f\) (translate \(K\)); \(D_f\) is unchanged. Suppose \(f\ne0\) afterwards. Choose the unique finite spherical harmonic decompositions of \(e\) and \(f\). Let \(E\) be the highest harmonic homogeneous polynomial in \(e\), of even degree \(a\ge0\), and \(F\) that in \(f\), of odd degree \(b\ge3\). Both are nonzero and \(a\ne b\). Put \(A=(1-a)E\), \(B=(1-b)F\), which are nonzero.

For a polynomial \(h=\sum_\ell P_\ell|_S\) in its harmonic decomposition, \(D_h\) is the tangential compression of \(H_h+\tau_h I\), where \(H_h=\sum_\ell D^2P_\ell\) is the ambient Hessian and \(\tau_h=\sum_\ell(1-\ell)P_\ell\). This uses the spherical Hessian formula for a homogeneous polynomial. The determinant of the tangential compression at \(u\in S\) is \(u^{\mathsf T}\operatorname{adj}(\tau_h I+H_h)u\), by computing the cofactor in the normal direction. For \(h=e+vf\) with indeterminate \(v\), expand the adjugate:
\[
 u^{\mathsf T}\operatorname{adj}(\tau I+H)u
 =\tau^m+\tau^{m-1}u^{\mathsf T}((\operatorname{tr}H)I-H)u
   +\sum_{r=2}^{m} \tau^{m-r}u^{\mathsf T}N_r(H)u,
\]
where \(N_r\) is homogeneous of degree \(r\) in the entries of \(H\), and \(u\cdot u=1\) was used in the first term. This provides a polynomial representative on the sphere. The trace of \(H\) is zero, and \(-u^{\mathsf T}D^2P_\ell(u)u=\ell(1-\ell)P_\ell(u)\) by Euler's identity.

For the coefficient of \(v^j\) in this determinant, its top degree is at most \(D_j=(m-j)a+jb\). Each term with \(r\ge2\) has degree at most \(D_j-2r+2<D_j\), because each ambient Hessian reduces degree by two and the outer \(u\)'s cost only two. The homogeneous part of exact degree \(D_j\) from the first two terms is
\[
 \left(\binom m j
       +a\binom {m-1}j+b\binom{m-1}{j-1}\right)A^{m-j}B^j .
 \tag{4}
\]
Out-of-range binomial coefficients are zero. The scalar is positive; and the top spherical harmonic of the product is nonzero. Indeed by the Fischer decomposition a top harmonic can vanish only if the product is divisible by \(u\cdot u\). For \(n\ge3\) this quadratic is irreducible over \(\mathbb C\), and it divides neither nonzero homogeneous harmonic factor.

In (1) the odd \(j\)'s cancel; the coefficient of degree \(j=0\) in \(v\) has weight \(1-\beta\), and all even \(j\ge2\) have weight 1. At least one such \(j\ge2\) exists. Since \(a\ne b\), the \(D_j\) are distinct. Choose the nonzero-weight \(j\) of largest \(D_j\). Its spherical harmonic in degree \(D_j\) given by (4) is nonzero, while all lower-degree terms cannot cancel it. This contradicts (1). Thus \(f\) was linear, giving the desired translation after the width scaling. All lower projection orders follow from §1.

## Relation to prior work

* S. Nakajima (Matsumura) posed the classical problem in 1926 and treated a smooth, strictly curved case in dimension three. R. Howard, [Convex Bodies of Constant Width and Constant Brightness](https://arxiv.org/abs/math/0306437), proved the full three-dimensional Euclidean theorem. Nothing new about that full case is claimed here.
* R. Howard and D. Hug, [Nakajima's problem: convex bodies of constant width and constant brightness](https://arxiv.org/abs/math/0601499), Theorems 1.2–1.3, settle \(2\le k<(n+1)/2\) and \((n,k)=(5,3)\), including relative versions under their gauge curvature hypotheses; their original paper p. 2 explicitly states the open issue of \(k=n-1,\ n\ge4\), even smooth. [Their smooth proportional-projection treatment](https://people.math.sc.edu/howard/Reprints/width.pdf) gives other scope (including bodies of revolution). We use their standard projection/area-measure starting point, not their curvature classification.
* The new scoped assertion is for rational supports in the remaining Euclidean dimensions/orders, and polynomial gauges without a curvature assumption in the relative version, not all algebraic, real-analytic or smooth supports. Searches for rational or polynomial support, finite spherical harmonics, and higher-dimensional relative Nakajima rigidity did not locate this result. This is a priority screen, not proof of literature absence.
