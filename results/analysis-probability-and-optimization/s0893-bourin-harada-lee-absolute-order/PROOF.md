# A compression obstruction to Bourin–Harada–Lee's absolute-order conjecture

**Theorem.** There are positive trace-class \(A,B\) on a separable Hilbert space with \(\langle(B-A)x,x\rangle>0\) for every nonzero \(x\), and a strictly increasing \(C^\infty\) function \(h:\mathbb R\to\mathbb R\), such that
\[
 h(A)\not\preceq U h(B)U^*
 \qquad\text{for every unitary }U.
\]
Thus even non-strict domination fails. Adding a common scalar to \(A,B\) and translating \(h\) gives the same conclusion for \(A,B\) positive and bounded below by \(I\) (no longer trace class). The literal [Bourin–Harada–Lee Conjecture 2.11, printed p.30, online 2012/volume 2014](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/223D29F61734BD21EA58FE540B333224/S0008439500007438a.pdf/subadditivity-inequalities-for-compact-operators.pdf#page=6) asks for continuous strictly increasing \(h\) on the real line and arbitrary bounded Hermitian \(A,B\) with \(A\le_a B\), where \(A\le_a B\) has exactly the strict quadratic-form meaning above, not a uniform spectral gap. Their preceding positive observation is for compact \(Y\ge_a X\ge_a0\) and hence excludes a kernel in \(X\). The bounded-below translated counterexample addresses the conjecture without using a kernel of the actual input \(A\).

## 1. The input pair and the increasing function

On \(\ell^2(\mathbb N)\), let \(D e_n=d_n e_n\), \(d_n=2^{-n}\). Choose a unit vector \(\zeta\) with positive coordinates proportional to \(2^{-n}\), so \(D^{-1/2}\zeta\in\ell^2\). Put \(z=D^{1/2}\zeta\) and
\[
 A=D^{1/2}(I-P_\zeta)D^{1/2}=D-zz^* .
\]
Then \(0\preceq A\preceq D\), and \(\ker A\) is precisely the line spanned by \(D^{-1/2}\zeta\). Indeed, its quadratic form vanishes exactly when \(D^{1/2}x\) is in \(\mathbb C\zeta\), and \(D^{1/2}\) is injective.

The positive eigenvalues \(s_n\) of \(A\), in decreasing order, satisfy \(d_{n+1}<s_n<d_n\). On each such interval the rank-one eigenvalue equation is
\[
 \sum_j\frac{|z_j|^2}{d_j-t}=1 .
\]
The left side is continuous, strictly increasing there, and approaches \(-\infty\) and \(+\infty\) at its respective endpoints; the other terms are bounded near each nonzero endpoint. The eigenvector is proportional to \((D-tI)^{-1}z\), so each solution has multiplicity one. No \(d_j\) is an eigenvalue: the \(j\)-th eigenvector equation would first force \(z^*x=0\) and then \(x\) proportional to \(e_j\), which is impossible for a nonzero \(x\) since \(z_j\ne0\). There is no eigenvalue above \(d_1\) by \(A\preceq D\). This also verifies that the list is exhaustive for positive eigenvalues.

Choose \(0<\delta_n<d_n\) so small that \(t_n=d_n+\delta_n<s_{n-1}\) for \(n\ge2\), and set \(B=\operatorname{diag}(t_n)\). Then
\[
 0<t_{n+1}<s_n<t_n,\qquad
 B-A=\operatorname{diag}(\delta_n)+zz^*>_a0 .
\]
Fix a summable sequence \(0<\eta_n<1/4\), for instance \(\eta_n=2^{-n-3}\). Choose \(b_n>0\) with \(b_{n+1}\le b_n/4\) and prescribe
\[
 h(0)=0,\qquad h(t_n)=b_n,\qquad h(s_n)=(1-\eta_n)b_n .
\tag{1}
\]
The prescribed values are strictly ordered, and continuous increasing interpolation already suffices. For the smooth version, choose also
\[
 b_n\le 2^{-n}\min(1,s_n-t_{n+1},t_n-s_n)^n.
\]
On each of the intervals \([t_{n+1},s_n]\) and \([s_n,t_n]\), interpolate with a rescaled smooth increasing step with all derivatives flat at its endpoints (use the normalized integral of the usual positive bump on \((0,1)\)). For each fixed derivative order \(j\), the absolute derivative bounds in those intervals are at most \(C_j2^{-n}\) once \(n\ge j\). Thus the positive-side function extends smoothly and flatly at 0: for each \(j\), its derivatives extend continuously with limit zero, and the mean value theorem gives the derivative of the extended previous order at 0. For \(x<0\), use \(-e^{-1/x^2}\), and for \(x>t_1\), use \(b_1+e^{-1/(x-t_1)^2}\). These pieces preserve smoothness and strict increase.

## 2. A determinant ratio for losing one dimension

If \(T\) is positive, injective and trace class, \(x\) is a unit vector, and \(C=P_{x^\perp}T|_{x^\perp}\), then for every \(\lambda>0\),
\[
 \frac{\det(I+C/\lambda)}{\det(I+T/\lambda)}
 =\lambda\langle x,(T+\lambda I)^{-1}x\rangle
 \longrightarrow0\quad(\lambda\downarrow0).
\tag{2}
\]
Here the determinants are just convergent products over the positive eigenvalues. In finite dimension, the ratio of the two determinants is the \(x,x\) inverse entry of \(I+T/\lambda\), by the cofactor formula in an orthonormal basis starting with \(x\). For the limit in dimension, take finite compressions to the span of \(x\) and successive basis vectors of \(x^\perp\). These converge to \(T\) in norm, by compactness, as do the corresponding compressions of \(C\). Their ordered eigenvalues converge individually and are bounded above by those of \(T,C\) respectively, by min–max. Thus the series of logarithms converge by the trace-class bound \(\log(1+t/\lambda)\le t/\lambda\), and the inverses converge in norm for fixed \(\lambda\). This proves the identity. The spectral theorem and injectivity give the limit: \(\lambda/(t+\lambda)\to0\) at each positive spectral value, and the spectral measure of \(x\) has no atom at zero.

Now suppose \(h(A)\preceq T=Uh(B)U^*\). Both are positive trace class by (1), and \(T\) is injective. Take \(x\) to span \(\ker A=\ker h(A)\). The compression \(C\) dominates \(h(A)|_{x^\perp}\), so its eigenvalues \(c_n\) satisfy \(c_n\ge(1-\eta_n)b_n\) by min–max. As the eigenvalues of \(T\) are the \(b_n\), for every \(\lambda>0\),
\[
 \frac{\det(I+C/\lambda)}{\det(I+T/\lambda)}
 =\prod_n\frac{1+c_n/\lambda}{1+b_n/\lambda}
 \ge \prod_n(1-\eta_n)>0.
\]
This contradicts (2). The obstruction is precisely compression away from one zero mode after a scalar reparametrization that makes the two nonzero eigenvalue lists too close in multiplicative scale.

The argument does not address the separate Conjectures 2.10 or 3.3, which require respectively strict concave subadditivity or the special pair \(g(Z^*AZ),Z^*g(A)Z\). This also is not the finite concave subadditivity question already refuted by Zhang (2026). Targeted searches for Conjecture 2.11 by number/title and for strict spectral domination under scalar functional calculus located the primary paper, its adjacent finite/compact results, and no exact published counterexample; this is not a literature-completeness assertion.