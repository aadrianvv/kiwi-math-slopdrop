# Equal-volume ellipsoid counterexamples to Barker–Larman with a general inner body

17 December 2026. Self-contained proof candidate. The original unrestricted choice of the **prescribed inner convex body** is essential here: the planar disk/ellipse-inner question for general comparators is not answered.

## 1. Result

For a convex body C in the interior of a convex body K in R^n, write
$$
\mathcal{S}_{K,C}(u)=\operatorname{vol}_{n-1}\!\left(K\cap\{x:u\cdot x=h_C(u)\}\right),\qquad u\in S^{n-1}.
$$
Let \(A,B\) be distinct positive definite real symmetric \(n\times n\) matrices, \(n\ge2\), and let \(E_A=\{x:x^TA^{-1}x\le1\}\), similarly \(E_B\). Both outer ellipsoids have the same center, taken as 0. Put \(\alpha=1/(n-1)\) and
$$
m_\alpha(a,b)=
\begin{cases}
\dfrac{a^{-\alpha}-b^{-\alpha}}{a^{-\alpha-1}-b^{-\alpha-1}},&a\ne b,\\[3pt]
a/n,&a=b.
\end{cases}
$$
For \(u\) on the sphere, put \(a(u)=u^TAu,\ b(u)=u^TBu\), and
$$ h_{A,B}(u)=\sqrt{m_\alpha(a(u),b(u))}.$$

**Theorem.** There exists a convex body \(C\subset\operatorname{int}(E_A\cap E_B)\) with \(\mathcal S_{E_A,C}=\mathcal S_{E_B,C}\) if and only if \(\det A=\det B\) and \(h_{A,B}\) is a support function. In this case \(C\) is unique, is centered at the common center, and has \(h_C=h_{A,B}\). It cannot be an ellipsoid, even a translated one. The support-function requirement holds with strictly positive curvature whenever \(A,B\) are sufficiently close to the same positive definite matrix. Consequently, in **every dimension \(n\ge2\)** there are a centered ball and a distinct concentric ellipsoid of equal \(n\)-volume with the same section-volume data on every supporting hyperplane of a prescribed real-analytic, positively curved, centrally symmetric inner body. In fact, equality of the data for any common inner convex body forces **both equal outer volumes and equal outer centers**, without assuming either. Thus this classifies all outer ellipsoid pairs with the same data.

In the plane the condition is explicit: for distinct \(A,B\) with \(\det A=\det B\), let \(\lambda>1\) be the larger eigenvalue of \(A^{-1/2}BA^{-1/2}\). The common inner body exists exactly when \(\lambda\le3\); it is real analytic and positively curved for \(1<\lambda<3\). At the endpoint it is still a convex body, but the positive-radius condition vanishes at finitely many normals.

## 2. General dimension

For \(|t|<\sqrt a\), change variables \(x=A^{1/2}y\) in the Euclidean unit ball. The plane in \(y\)-space has unit normal \(v=A^{1/2}u/\sqrt a\) and offset \(t/\sqrt a\). The hyperplane Jacobian of \(A^{1/2}\) on \(v^\perp\) is \(\sqrt{\det A}|A^{-1/2}v|=\sqrt{\det A}/\sqrt a\): this is the cofactor formula for a hyperplane Jacobian. Hence
$$
V_A(u,t)=\kappa_{n-1}\sqrt{\det A}\,a^{-1/2}(1-t^2/a)^{(n-1)/2},                 \tag{1}
$$
where \(\kappa_{n-1}\) is the volume of the Euclidean unit ball in dimension \(n-1\).

Suppose first that such a common inner body \(C\) exists. The outer bodies cannot be strictly nested in the sense \(E_A\subsetneq E_B\) or conversely, even if some boundary points are shared. In fact choose \(x\in\operatorname{int}E_B\setminus E_A\). Strict separation from \(C\) gives a unit \(u\) with \(u\cdot x-h_C(u)>0\), whereas replacing \(u\) by \(-u\) gives a negative value since \(C\) has positive width. Connectedness of \(S^{n-1}\) gives a normal where this continuous difference is zero. The supporting plane at that normal contains \(x\), so a relative open neighborhood of \(x\) contributes positive \((n-1)\)-volume to \(E_B\) but not \(E_A\), contrary to equality. Thus \(a-b\) has both signs (support order characterizes containment). A direction where \(a=b\) then gives \(\det A=\det B\) by (1), since the section on a support plane of \(C\) has positive volume and \(|h_C(u)|<\sqrt a\), by strict containment.

With equal determinants, raising (1) to the power \(2/(n-1)\) cancels the common prefactor, so equality at \(t=h_C(u)\) is
$$
a^{-\alpha}(1-t^2/a)=b^{-\alpha}(1-t^2/b).
$$
If \(a\ne b\), this holds precisely when \(t^2=m_\alpha(a,b)\). A nonzero quadratic form cannot vanish on an open set of the sphere, so these directions are dense. To continue the ratio at \(a=b\), the fundamental theorem of calculus gives
$$
m_\alpha(a,b)=\frac{\alpha}{\alpha+1}
\frac{\int_0^1 (sa+(1-s)b)^{-\alpha-1}\,ds}
{\int_0^1 (sa+(1-s)b)^{-\alpha-2}\,ds}.                                   \tag{2}
$$
The integrands have locally convergent analytic power series, uniform in \(s\in[0,1]\) near any positive \(a,b\), and the denominator is positive. This proves the stated real-analytic extension and its diagonal value. Also \(0<m_\alpha(a,b)<\min\{a,b\}\): for \(a<b\), write the ratio as \(a(1-q^\alpha)/(1-q^{\alpha+1})<a\) with \(q=a/b<1\); use symmetry and the diagonal formula. Thus \(h_C^2=h_{A,B}^2>0\) everywhere. By continuity \(h_C\) has constant sign, and the positive width of \(C\) rules out \(h_C<0\) everywhere. This proves necessity, canonical uniqueness and centering, since \(h_{A,B}(-u)=h_{A,B}(u)\).

Conversely, if the determinants are equal and \(h_{A,B}\) is a support function, its positivity ensures that its body contains a positive-radius centered ball, and \(h_{A,B}<\min\{\sqrt a,\sqrt b\}\) gives strict interior containment: there is a uniform positive gap in both support inequalities, so one can add a sufficiently small ball to \(C\). Formula (1) now gives equality of the data, also at \(a=b\). This is exactly the datum on all supporting hyperplanes, not just a directional average.

For the open class where \(A,B\) are close to a common \(A_0>0\), formula (2) shows \(h_{A,B}\to h_{E_{A_0}}/\sqrt n\) in \(C^2(S^{n-1})\) (indeed in each fixed smooth norm). The latter function has strictly positive spherical support Hessian \(\nabla_S^2h+hI\), uniformly on the sphere, as the support of a nondegenerate ellipsoid; this follows also from strict Cauchy–Schwarz in the Hessian of \(\sqrt{x^TA_0x}\) away from the radial line. Therefore \(h_{A,B}\) has a positive definite support Hessian for sufficiently close matrices. For clarity, the Hessian of the degree-one homogeneous extension at a unit vector is zero in the radial direction and equals this matrix on the tangent space. Nonnegative support Hessian makes the homogeneous extension convex off the origin and, along lines through the origin, convex because it is even and positive. Such an extension is the support function of the intersection of its defining halfspaces (the gradient of a differentiable convex homogeneous function supplies each supporting point); it bounds a genuine body since \(h\) has positive minimum. If the support Hessian is positive definite, the inverse Gauss parametrization \(u\mapsto h(u)u+\nabla_Sh(u)\) is regular, with those eigenvalues as principal radii. Here it is analytic and gives an analytic body of positive principal curvatures. Taking \(A=I\) and \(B=\operatorname{diag}(e^\varepsilon,e^{-\varepsilon},1,\ldots,1)\) for small nonzero \(\varepsilon\) proves the counterexample. Both outer volumes are \(\kappa_n\sqrt{\det A}=\kappa_n\sqrt{\det B}\).

Finally suppose the canonical inner is an ellipsoid. Its center has already been forced to the common outer center, so \(c(u)=h_C(u)^2\) is a positive definite quadratic form; \(a-c\) and \(b-c\) are positive definite by strict containment. Squaring (1) and clearing powers gives the homogeneous polynomial identity
$$
\det A\,(a-c)^{n-1}b^n=\det B\,(b-c)^{n-1}a^n.
$$
A real positive definite quadratic in at least two variables is irreducible over the reals, since a factorization would have real homogeneous linear factors and thus a nonzero real zero. If \(a,b\) are not proportional, unique factorization forces \(a^n\mid(a-c)^{n-1}\), impossible by degree. If they are proportional, equal determinants force \(A=B\), contrary to distinctness. Thus the example cannot use an ellipse/ellipsoid as its inner body.

### The data themselves force equal volumes and centers

Let the outer pair be \(p+E_A,q+E_B\), initially with arbitrary determinants and centers. For a unit direction \(u\), set
$$
D_A=(\det A)^\alpha a^{-\alpha-1},\qquad D_B=(\det B)^\alpha b^{-\alpha-1},\qquad
Q_u(t)=D_A\bigl(a-(t-p\cdot u)^2\bigr)-D_B\bigl(b-(t-q\cdot u)^2\bigr).
$$
By (1) and the power \(2/(n-1)\), the two equalities of the data at the opposite supporting planes of \(C\) say that \(Q_u\) has the two distinct roots \(h_C(u)\) and \(-h_C(-u)\); they are distinct by positive width. There is at least one direction \(u\) with \(D_A=D_B\). In fact this is equivalent to \(a/b=(\det A/\det B)^{1/n}\), and the ratio on the right is the geometric mean of the eigenvalues of \(B^{-1/2}AB^{-1/2}\). It lies in their interval and is therefore attained by the generalized Rayleigh quotient \(a/b\). At such a direction \(Q_u\) has degree at most one. Hence it is identically zero, its linear coefficient gives \(p\cdot u=q\cdot u\), and its constant coefficient then gives \(a=b\). Since also \(D_A=D_B\), the determinants are equal.

Now for every direction with \(a=b\), \(D_A=D_B\) and the same reasoning gives \((p-q)\cdot u=0\). The set \(u^T(A-B)u=0\) spans \(\mathbb R^n\). When \(A=B\) this is immediate. Otherwise \(A-B\) is indefinite, since the eigenvalues of \(B^{-1/2}AB^{-1/2}\) would all lie weakly on the same side of 1, with at least one strictly there, if the difference were nonzero semidefinite, contradicting equal determinants. With a positive eigenvector \(v_+\) of eigenvalue \(\ell>0\) and a negative eigenvector \(v_-\) of eigenvalue \(-m<0\) in an orthonormal eigenbasis of \(A-B\), both \(v_+/\sqrt{\ell}\pm v_-/\sqrt m\) are null vectors. This gives all positive and negative eigendirections in the span, and the kernel itself consists of null vectors. Therefore \(p=q\). In particular the no-inner-ellipsoid conclusion of §2 applies to arbitrary outer ellipsoids: when the prescribed inner is an ellipsoid and both outer comparators are ellipsoids, the data determine their common body.

## 3. Exact planar threshold

Invertible affine maps preserve the comparison: preimages send supporting hyperplanes to supporting hyperplanes, and section volume on a given plane is multiplied by the same positive Jacobian for both bodies. Normalize \(A=I\); diagonalize the transformed \(B\) by a rotation/reflection. Equal determinants imply the diagonal entries are \(\lambda,\lambda^{-1}\). For \(u=(\cos\theta,\sin\theta)\), write
$$
b=\lambda\cos^2\theta+\lambda^{-1}\sin^2\theta,\quad
h=\sqrt{b/(1+b)},\quad S=\lambda+\lambda^{-1}.
$$
The \(\theta\)-derivatives satisfy \(b''=2(S-2b)\) and \((b')^2=4(Sb-b^2-1)\). The derivatives of \(h\) with respect to \(b\) satisfy
$$
h_b/h=\frac{1}{2b(1+b)},\qquad h_{bb}/h=-\frac{1+4b}{4b^2(1+b)^2}.
$$
Substitution yields
$$
\frac{h+h''}{h}=\frac{b^4+4b^3-3Sb^2+4b+1}{b^2(1+b)^2}.
$$
After dividing the numerator by \(b^2\), it equals \(y^2+4y-2-3S\), where \(y=b+b^{-1}\ge2\). The value \(b=1\) occurs because \(\lambda^{-1}<1<\lambda\). Thus the numerator is nonnegative in all directions exactly when \(10-3S\ge0\), or \(\lambda\le3\). Nonnegativity of \(h+h''\) is necessary for a smooth support function and is sufficient by the homogeneous extension argument in §2. Strictness is equivalent to \(\lambda<3\) in this class. For \(\lambda=3\), only the finitely many directions \(b=1\) have a zero radius. This completes the classification.

## 4. Source and scope

- [Barker–Larman, Discrete Mathematics 241 (2001), pp. 79–96, Conjecture 2 at p. 81](https://doi.org/10.1016/S0012-365X(01)00111-X): the publisher abstract poses this for a general prescribed inner convex body in \(\mathbb R^n\), from the \((n-1)\)-volumes on all supporting hyperplanes. [Makai–Martini, §1](https://real.mtak.hu/44176/1/1602.00959.pdf#page=1) restates that exact conjecture and distinguishes the unit-ball investigations in the original from the general posed question. [Hedgehog reconstruction of polygons, §1](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/hedgehog-reconstruction-of-polygons-noncentral-sections-and-slabs/93C726B7D2528F586260A36266EB814B) gives the precise \(n\ge2\) formulation and proves planar uniqueness when both outer bodies are polygons, building on [Xiong–Ma–Cheung](https://hub.hku.hk/handle/10722/156222). [Haddad–Jiménez–Villa, Question 3 (August 2026)](https://link.springer.com/article/10.1007/s12220-026-02570-2#Sec1) calls the general question open even in \(n=2\), before the November report below.
- [Makai–Martini, Theorem 1](https://real.mtak.hu/44176/1/1602.00959.pdf) is about sufficiently small smooth outer deformations of the **inner body** itself. In the present counterexamples the inner tends to \(E_{A_0}/\sqrt n\), not to \(E_{A_0}\), even though the two outer bodies approach each other. [Yaskin, Theorem 2.1](https://www.math.ualberta.ca/~vladyaskin/papers/non-central.pdf) treats the polytopal case for an inner sphere. [Yaskin–Yaskina, Thick sections of convex bodies](https://doi.org/10.1016/j.aam.2015.09.010) is cited for a three-dimensional equal-volume uniqueness theorem with an inner ball and ball comparison, a case not covered by our counterexamples.
- [S. Chen, Hexagon 2611.00442v1](https://hexagonmath.org/2611.00442v1) proposes a stronger inner-shape restriction in \(n=3\): the prescribed inner body is a sphere; the distinct outer ball and body have unequal volumes. Its introduction also cites separate higher-dimensional inner-sphere work. These already address nonuniqueness in their dimensions; the advance here is **planar arbitrary-inner nonuniqueness**, the equal-volume ellipsoidal construction in all dimensions, and the exact planar threshold. The planar prescribed disk/ellipse question for **general outer comparators** is unchanged.
- [Aguilar-Arteaga et al.](https://arxiv.org/abs/2308.02956) concerns equality of two distinct parallel *supporting chords of one outer body*, not data comparing two different outer bodies. [Ryabogin–Yaskin](https://arxiv.org/abs/1201.0544) studies other combinations of projection, central-section and symmetric-slab data. These do not supply this counterexample. A targeted search for the equal-length locus of two ellipses, equal-volume ellipsoidal Barker–Larman examples and general prescribed inner bodies did not locate the exact construction or threshold; priority is provisional, not a claim of exhaustive citation coverage.

**Prior-work limitation.** [Chen, Hexagon 2611.00442v1, Nov 15, 2026](https://hexagonmath.org/pdf/2611.00442v1#page=1) previously reported an inner-ball nonuniqueness result in three dimensions. We do not claim the first unrestricted disproof. The present package gives planar and all-dimensional equal-volume ellipsoid classification/counterexamples for general inner bodies, finite nested families, and the scoped parity and local-rigidity results. The cited earlier claim was checked for scope, not independently proved here.
