# Euclidean balls uniquely maximize the spectral gap of uniform random-slice resampling

**Theorem.** Let \(K\subset\mathbb R^d\), \(d\ge2\), be any compact convex body with interior and uniform measure. Fix \(1\le q\le d-1\). Choose a Haar-uniform \(q\)-dimensional linear direction space \(U\), independently at each step, and resample uniformly from \(K\cap(x+U)\) at the current point \(x\). The spectral gap of this reversible Markov operator is at most \(q/d\), with equality if and only if \(K\) is a Euclidean ball. In particular the sharp maximum is \(1/d\) for ordinary hit-and-run, with its usual uniform line direction and then uniform chord-point convention.

This is a best-body, exact spectral extremal result, not a worst-body mixing or lower-bound claim. Historically the chord chain was introduced by [Boneh–Golan (1979) and Smith (1984), see explicit kernel and references in Kook–Vempala (2026), §1](https://arxiv.org/pdf/2608.16878#page=2); the substantial arbitrary-body lower bounds there are different. The proof below allows all convex bodies, without smoothness, symmetry, or affine normalization of their shapes. No algorithmic claim is made.

## 1. Operator and universal upper bound

Let \(\mu_K\) denote uniform measure and \(X\sim\mu_K\). For fixed \(U\) let \(P_U f=\mathbb E[f(X)\mid \pi_{U^\perp}X]\) as a function on \(K\). Orthogonal product Lebesgue measure and Fubini identify this conditional law with ordinary \(q\)-dimensional uniform measure on the slice, not a boundary-chord distribution. Hence \(P_U\) is an orthogonal projection in \(L^2(\mu_K)\); the actual transition operator is \(P=\int P_U\,dU\). It is self-adjoint and positive. Write
\[
  \lambda(K,q)=\inf_{f\in L^2,\ \operatorname{Var}_{\mu_K} f>0}
     \frac{\langle f,(I-P)f\rangle}{\operatorname{Var}_{\mu_K}f},
 \qquad
 \langle f,(I-P)f\rangle=\int\|f-P_U f\|_2^2\,dU.               \tag{1}
\]
Translate the centroid to zero and put \(M=\mathbb E|X|^2>0\). Sum the Dirichlet forms in (1) over an orthonormal basis of coordinate linear functions. Since the \(U^\perp\)-component is unchanged on each slice, conditional variance decomposition gives
\[
 \sum_{i=1}^d \langle X_i,(I-P)X_i\rangle
   = \frac qd M
         -\int\mathbb E\big|\mathbb E[\pi_U X\mid\pi_{U^\perp}X]\big|^2\,dU .
 \tag{2}
\]
Here \(\int\pi_U\,dU=(q/d) I\) by rotation invariance and trace. The sum of coordinate variances is \(M\), so (1)–(2) give the asserted upper bound.

If equality holds in the upper bound, the final integral in (2) is zero. In the chord case, for almost every direction the midpoint of almost every chord is therefore in the hyperplane through the centroid perpendicular to the chord. Fubini shows that reflection in that hyperplane preserves \(K\) up to measure zero, and this gives equality of the bodies: each is the closure of its interior, so any strict failure of containment would give an open interior difference of positive volume. Good directions are dense and reflection depends continuously on direction, so all these reflections preserve \(K\), which is a centered ball.

For any \(q\), a zero slice centroid likewise forces radiality, without asserting slice reflection symmetry pointwise. Set \(\varphi(\xi)=\mathbb E e^{i\langle \xi,X\rangle}\). For each \(U\) with the conditional mean zero in (2),
\[
                \pi_U\nabla\varphi(\xi)=0\qquad(\xi\in U^\perp).
\]
Indeed \(e^{i\langle\xi,X\rangle}\) is then measurable in the base variable of the slice. There is one full-Haar-measure set of such \(U\)'s, because the conditional-mean equality itself is independent of \(\xi\). It is dense; approximate any \(U\) by good \(U_j\) and replace \(\xi\in U^\perp\) by \(\pi_{U_j^\perp}\xi\). Continuity extends the displayed identity to every \(U,\xi\in U^\perp\). For \(\xi\ne0\) each vector in \(\xi^\perp\) lies in some \(q\)-space inside \(\xi^\perp\). Hence \(\nabla\varphi(\xi)\) has no spherical derivative, and \(\varphi\) is radial, since the spheres are connected for \(d\ge2\). Uniqueness of characteristic functions gives rotation invariance of \(\mu_K\), so its support \(K\) is a centered ball. This argument proves uniqueness for the declared Euclidean direction law; it is not an affine- or basis-resampling assertion.

## 2. Lower bound on the ball: angular and radial parts

By scaling use the unit ball. Rotational equivariance of \(P\) preserves the radial subspace of \(L^2\), and self-adjointness preserves its orthogonal complement. We bound the two subspaces separately.

For fixed \(U\) let \(Q_U\) average rotations and reflections **within** \(U\), fixing the \(U^\perp\)-component. It is the projection onto functions of \(\pi_{U^\perp}X\) and \(|\pi_U X|\). The range of \(P_U\) is contained in the range of \(Q_U\), whence \(\|f-P_U f\|_2^2\ge\|f-Q_U f\|_2^2\). The \(Q_U\)'s preserve the total radius. On each sphere their Haar average acts by a scalar on the degree-\(\ell\) spherical harmonics \(\mathcal H_\ell^d\), since it commutes with \(O(d)\) and is self-adjoint, and the degree space is irreducible. The scalar is the trace fraction
\[
 \eta_{\ell,q}
   =\frac{\dim(\mathcal H_\ell^d)^{O(q)}}{\dim\mathcal H_\ell^d}
   =\frac{\binom{\ell+d-q-1}{d-q-1}}
          {\binom{\ell+d-2}{d-2}+\binom{\ell+d-3}{d-2}}
       \quad(\ell\ge1).                                     \tag{3}
\]
In fact the invariant homogeneous polynomials are polynomials in \(|x_U|^2\) and the \(d-q\) other coordinates, so their dimension generating series is \((1-z^2)^{-1}(1-z)^{-(d-q)}\). The ordinary decomposition of homogeneous polynomials into harmonics and multiples of \(|x|^2\) removes the first factor, giving the numerator; the same decomposition for all polynomials gives the denominator. This also covers \(q=1\), where \(Q_U\) removes precisely the reflection-odd part in one chord direction. For \(\ell\ge1\) the ratio is nonincreasing: divide the numerator by the first denominator term, a product \(\prod_{j=d-q}^{d-2}j/(\ell+j)\) (empty if \(q=1\)), and multiply by \((\ell+d-2)/(2\ell+d-2)\). Both factors are nonincreasing, including \(d=2\). At \(\ell=1\) it is \((d-q)/d\). Thus (1) on the space with zero mean on almost every concentric sphere is at least \(q/d\) times squared norm.

For radial functions write \(T=|X|^2\), which has beta law \(\operatorname{Beta}(d/2,1)\). For fixed \(U\), the retained squared radius \(S=|\pi_{U^\perp}X|^2\) is \(TZ\) conditionally on \(T\), where \(Z\sim\operatorname{Beta}((d-q)/2,q/2)\) is independent. Uniform resampling in the \(q\)-ball slice makes the next squared radius
\[
              T'=TZ+(1-TZ)W,\qquad W\sim\operatorname{Beta}(q/2,1)
\]
with \(W\) independent of \(T,Z\). This law does not depend on the orientation of \(U\). Thus the radial transition preserves polynomials of degree at most \(j\), with leading coefficient on \(T^j\) equal to \(\mathbb E Z^j\mathbb E(1-W)^j\). Self-adjointness makes the one-dimensional orthogonal degree-\(j\) polynomial space an eigenspace with that eigenvalue, and polynomials are dense. For \(j\ge1\) the eigenvalues decrease; the largest one is \((d-q)/d\cdot 2/(q+2)\), strictly smaller than \((d-q)/d\). Therefore the radial gap is at least \(q/d\) as well. This proves the ball's lower bound, and therefore equality in (2). Equivalently a coordinate linear function on the ball is itself an eigenfunction of \(P\) at \((d-q)/d\), because the uniform ball slice is centered at its projected base point.
