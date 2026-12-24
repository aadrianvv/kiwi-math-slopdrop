# Nakajima rigidity for rational spherical support functions

17 December 2026. A convex body in \(\mathbb R^n\), \(n\ge3\), of constant width and with a rational \(C^2\) support function on \(S^{n-1}\) is a ball if its hyperplane projections all have the same \(k\)-th intrinsic volume for any one \(2\le k\le n-1\). It is enough that the restriction of the support function agrees with a ratio of polynomial restrictions wherever its denominator on the real sphere is nonzero, and is \(C^2\) across any omitted points. The theorem includes arbitrary spherical polynomials, but also rational support functions with infinitely many spherical-harmonic coefficients. In particular it gives a complete affirmative answer within this class to the high-dimensional Nakajima problem (take \(k=n-1\)). Constant \(k\)-brightness implies the stated hypothesis but is not required. No unrestricted smooth or analytic claim is made.

## 1. Turn projection data into scalar even curvature

Put \(m=n-1\); write the support function as \(h=a+f\), where \(2a>0\) is the constant width and \(f\) is odd. Use \(A=\nabla^2_S f+fI\) on the \(m\)-dimensional tangent space. Its antipodal value is \(-A\) under the natural identification of the tangent hyperplanes. Let \(\sigma_j\) be the elementary symmetric polynomial of a matrix, with \(\sigma_0=1\).

For a unit vector \(v\), write \(H=v^\perp\). The Steiner polynomial of \(K|H+t B^m\), and Cauchy's projection formula for \(K+tB^n\), give the coefficient identity
\[
 \kappa_{m-k}\, V_k(K|H)
       =\frac12\int_{S^{n-1}}|\langle v,u\rangle|\,\sigma_k(aI+A(u))\,du .  \tag{1}
\]
Here \(V_k\) is intrinsic volume in the corresponding Euclidean ambient space, \(\kappa_s\) is the \(s\)-ball volume (\(\kappa_0=1\)), and \(du\) is spherical area. To check (1), the volume on the left before comparing coefficients is \(\sum_{k=0}^m\kappa_{m-k} V_k(K|H)t^{m-k}\); the Cauchy integrand is \(\det(aI+A+tI)=\sum_{k=0}^m\sigma_k(aI+A)t^{m-k}\). For \(t>0\) the support curvature matrix is strictly positive, so the standard area density applies even if \(K\) initially has degenerate radii. Equality for all \(t>0\) gives equality of coefficients. If all \(k\)-plane projection volumes are equal, Kubota in \(H\) shows constancy of \(V_k(K|H)\) as required.

The cosine transform is injective on even continuous functions (see [Howard, 2006, Proposition 4.3 proof](https://people.math.sc.edu/howard/Reprints/brightness.pdf#page=12), or apply \(\Delta_S+m\) to its absolute-linear kernel to obtain twice the Funk transform, whose even Gegenbauer eigenvalues do not vanish). Thus (1) says precisely that the following even function is constant:
\[
 E_k(A)=\tfrac12\big(\sigma_k(aI+A)+\sigma_k(aI-A)\big)
       =\sum_{\substack{0\le j\le k\\j\ {\rm even}}}
          \binom{m-j}{k-j}a^{k-j}\sigma_j(A).                     \tag{2}
\]

## 2. Rational representatives and a null ray at complex infinity

Suppose \(f\not\equiv0\). It can be represented by an odd polynomial numerator \(P\) and an even polynomial denominator \(D\). Starting with \(P_0/D_0\), use
\[
 P(x)=\tfrac12\big(P_0(x)D_0(-x)-P_0(-x)D_0(x)\big),\qquad
 D(x)=D_0(x)D_0(-x).
\]
By oddness the resulting ratio is \(f\) on the dense real open set where both denominators are nonzero. This suffices for every rational identity below. Neither representative vanishes identically on the sphere. Reduce both modulo \(x\cdot x-1\) by the homogeneous Fischer decomposition into harmonics and multiples of \(x\cdot x\), replacing the latter factor by one on the sphere and iterating. Parities are unchanged, and the top homogeneous polynomials \(P_p,D_d\) of the new representatives are nonzero harmonics. This uses the elementary direct sum \(\mathcal P_j=\mathcal H_j\oplus (x\cdot x)\mathcal P_{j-2}\): in the real Fischer inner product, multiplication by \(x\cdot x\) is adjoint to the Laplacian. The direct sum and nondivisibility of the top harmonics remain valid after complexification. In particular \(l=p-d\) is odd. Neither \(d\) here (degree of the denominator) nor \(p\) affects the sphere dimension \(m\).

Work on the complex affine quadric \(x\cdot x=1\), with the bilinear dot product. There is a nonzero null vector \(z_0\) with \(P_p(z_0)D_d(z_0)\ne0\). Indeed \(x\cdot x\) is irreducible over \(\mathbb C\) for \(n\ge3\) by rank (a product of two linear forms has rank at most two), so it does not divide that product. A polynomial vanishing on the full complex null cone is divisible by \(x\cdot x\); alternatively divide in \(x_n\) and test the two square roots for generic values of the other coordinates. Choose any null vector \(w\) with \(z_0\cdot w\ne0\), e.g. start with any vector \(b\) pairing nontrivially with \(z_0\) and subtract \((b\cdot b)/(2z_0\cdot b)\) times \(z_0\). Then
\[
 x(t)=t z_0+\frac{w}{2t(z_0\cdot w)},\qquad x(t)\cdot x(t)=1,\qquad
 z(t)=x(t)/t=z_0+O(t^{-2}).                                      \tag{3}
\]
For all large positive \(t\) the denominator at \(x(t)\) is nonzero.

Let \(R=P/D\) now in the ambient complex space, and \(r=P_p/D_d\), homogeneous of degree \(l\). On a fixed complex neighborhood of \(z_0\) where \(D_d\) is nonzero,
\[
 R(tz)=t^l\big(r(z)+O(t^{-2})\big).
\]
The same error order holds after up to two derivatives in \(z\), by differentiating the finite parity expansions of numerator and denominator, whose scaled denominator is bounded away from zero on a smaller fixed neighborhood. Powers of \(t\) for derivatives in \(x\) are smaller by one per derivative. In particular the ambient Hessian \(M=\nabla^2R\) is \(t^{l-2}(\nabla^2 r(z(t))+O(t^{-2}))\) at the points in (3). All curvature identities below are rational on \(x\cdot x=1\): the tangent projection there is \(I-xx^\mathsf T\). An identity true on the real sphere off the poles extends to the complex quadric after clearing denominators. Indeed a polynomial zero on the real sphere is divisible by \(x\cdot x-1\) by dividing in \(x_n\) and using both real square roots on \(\sum_{i<n}x_i^2<1\); zero on a dense real open set suffices by continuity. This in particular extends the constancy of (2).

## 3. The tangent curvature expansion at infinity

Write \(B\) for \(M\) compressed to \(x^\perp\) on the quadric, and \(G=x\cdot\nabla R-R\). The spherical Hessian formula gives \(A=B-GI\) on this tangent space. All coefficients can be evaluated without choosing a bounded tangent frame:
\[
 \det(I+sB)=x^\mathsf T\operatorname{adj}(I+sM)x .
\]
This is the cofactor in the normal direction of the unit vector \(x\), since the tangent bilinear form is nondegenerate and an orthonormal frame including \(x\) may be chosen over \(\mathbb C\). Therefore \(\sigma_j(B)=O(t^{j(l-2)+2})\) for \(j\ge1\), since the coefficient of \(s^j\) in the adjugate is homogeneous of degree \(j\) in \(M\) and the two outside vectors have size \(O(t)\). The first coefficient and the identity shift also have exact leading terms, using Euler's identity for \(r\):
\[
 G=t^l((l-1)r(z(t))+O(t^{-2})),\qquad
 \operatorname{tr}B=\operatorname{tr}M-x^\mathsf TMx
       =t^l(-l(l-1)r(z(t))+O(t^{-2})).                          \tag{4}
\]

If \(l\ge3\), put \(q=2\lfloor k/2\rfloor\ge2\). In the expansion
\[
 \sigma_q(A)=\sum_{j=0}^q\binom{m-j}{q-j}(-G)^{q-j}\sigma_j(B)
\]
every \(j\ge2\) has order at most \(t^{ql-2j+2}=O(t^{ql-2})\). The \(j=0,1\) terms instead give
\[
 \sigma_q(A)
 = t^{ql}(-(l-1)r(z(t)))^q
       \left(\binom{m}{q}+l\binom{m-1}{q-1}\right)
        +O(t^{ql-2}).                                           \tag{5}
\]
Its leading coefficient at \(z_0\) is nonzero. The earlier even terms in (2) grow strictly more slowly; the coefficient \(\binom{m-q}{k-q}a^{k-q}\) of \(\sigma_q(A)\) is positive. Hence (2) cannot be constant. In the polynomial case this is equivalently the highest harmonic at degree \(ql\): its multiple of \(P_p^q\) is nonzero modulo \(x\cdot x\).

If \(l\le-1\), the tangent estimates and (4) show that \(G\to0\) and every \(\sigma_j(B)\to0\) for \(j\ge1\), so all \(\sigma_j(A)\to0\) for \(j\ge1\). For the remaining odd degree \(l=1\), (4) gives \(G,\operatorname{tr}B=O(t^{-1})\), and the cofactor bound works for \(j\ge3\) with exponent \(2-j<0\). At \(j=2\), Euler differentiated gives \((\nabla^2r)z=0\) for homogeneous degree one. Thus \(Mx=O(t^{-2})\), while \(M=O(t^{-1})\) and \(x^\mathsf TMx=O(t^{-1})\). The explicit cofactor identity
\[
 \sigma_2(B)=\sigma_2(M)-(\operatorname{tr}M)x^\mathsf TMx+x^\mathsf TM^2x
\]
then gives \(O(t^{-2})\). So again every nonconstant symmetric polynomial of \(A\) under consideration tends to zero. The constant in (2) must therefore be exactly \(\binom{m}{k}a^k\), the value for the radius-\(a\) ball. This argument uses rationality; merely approximating \(f\) by polynomials does not preserve (2).

## 4. The ball-value case and exact prior

Equation (1) now gives \(V_k(K|H)=V_k(aB^m)\) for every hyperplane \(H\), and Kubota (first in \(H\), then in \(\mathbb R^n\), or averaging over a uniform flag) yields \(V_k(K)=V_k(aB^n)\). Constant width already gives \(V_1(K)=V_1(aB^n)\). For \(v_j=V(K[j],B^n[n-j])/(a^j\kappa_n)\), equality of the intrinsic volumes means \(v_1=v_k=1\) by Steiner's formula. Also \(v_0=1\) and the Alexandrov–Fenchel inequalities give \(v_j^2\ge v_{j-1}v_{j+1}\). Hence \(v_2\le1\) from \(j=1\) and \(v_2\ge1\) from log-concavity between \(1\) and \(k\) (directly if \(k=2\)). The explicit mixed-area formula is
\[
 V(K[2],B^n[n-2])
 =\frac{1}{nm}\int h\,(\Delta_S h+ m h)\,du
 =a^2\kappa_n+\frac{1}{nm}\int(m f^2-|\nabla_S f|^2)\,du.
\]
The first equality uses that the mixed curvature density of one \(K\) and \(m-1\) balls is \(\operatorname{tr}(\nabla_S^2 h+hI)/m\); this also follows by polarizing the determinant in §1. The second uses integration by parts, \(\int f=0\), and \(|S^{n-1}|=n\kappa_n\). The equality \(v_2=1\) forces equality in the spherical Poincaré inequality, so the mean-zero \(f\) is a spherical harmonic of degree one. Such a support perturbation is exactly translation. This includes \(f\equiv0\) separately.

**Prior and scope.** Nakajima's 1926 result was the smooth three-dimensional width-plus-brightness implication. [Howard, 2006](https://people.math.sc.edu/howard/Reprints/brightness.pdf) removes regularity in dimension three. [Howard–Hug, §1](https://ralph-howard.com/Papers/Reprints/nakajima.pdf#page=2) prove the general full \(k\)-brightness implication in the ranges \(2\le k<(n+1)/2\) and \(n=5,k=3\), and explicitly pose hyperplane brightness in dimensions \(n\ge4\), even with smoothness. Their [*Smooth convex bodies with proportional projection functions*, Corollary 1.3](https://people.math.sc.edu/howard/Reprints/width.pdf#page=2) already covers full \(k\)-brightness with \(2\le k\le n-2\) under \(C^2\) boundary regularity. Their Proposition 1.4 also settles the smooth hyperplane endpoint for bodies of revolution, without imposing rationality. Their p. 3 discusses errors/incompleteness in the earlier, broader Haab 1999 claims; those should not be cited as a resolution of the missing endpoint. The contribution here is the missing rational-support endpoint in all dimensions, and the weaker averaged \(k\)-brightness condition also for intermediate \(k\). Targeted searches for the polynomial or rational support case and endpoint did not locate an exact prior. No arbitrary \(C^2\) or analytic endpoint claim is made.
