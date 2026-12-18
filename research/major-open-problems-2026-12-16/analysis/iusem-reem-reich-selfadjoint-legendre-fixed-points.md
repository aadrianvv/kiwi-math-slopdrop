# Exact existence and uniqueness for all selfadjoint E in the Iusem–Reem–Reich equation

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

For the equation \(f(x)=\tau f^*(Ex+c)+\langle w,x\rangle+\beta\) of [Iusem–Reem–Reich, JCA 26 (2019)](https://journalofconvexanalysis.com/articles/jca26016/), the companion positive-definite paper answers their Remark 15.1 in the stated positive-definite case. Here the same linearization gives the full existence and uniqueness classification for every bounded invertible selfadjoint \(E\) on a nonzero real Hilbert space, of either or mixed sign. The original Proposition 11.2 gives special obstructions for \(E=-I\); Proposition 12.1 constructs quadratics under an extra affine compatibility condition; Remark 15.1 leaves wider non-positive-definite classification open. The exact mixed-sign threshold below allows many solutions outside that compatibility condition, including a boundary where no solution can be everywhere finite.

**Theorem.** For all \(c,w\in X,\beta\in\mathbb R\) and \(\tau>0\), a solution exists if and only if
\[
 \tau\ne1 \quad\text{or}\quad
 \langle E^{-1}(c-w),c-w\rangle\ge0.
 \tag{1}
\]
A nonempty solution set is a singleton precisely when \(E\) is positive definite, \(\tau=1\), and \(c=w\), and otherwise has at least continuum cardinality. Among the solvable cases, an everywhere finite solution exists, indeed a strongly convex \(C^{1,1}\) one, unless \(\tau=1,\ c\ne w\) and the form in (1) is zero. In that exceptional case the domain of every solution is contained in a proper affine hyperplane.

## 1. An exact linear equation in Moreau coordinates

Let \(q(z)=\|z\|^2/2\), \(M=|E|^{1/2}\), and \(S=\operatorname{sign}E\), so \(S=S^*=S^{-1}\) and \(E=MSM\). Write \(\widehat c=M^{-1}c,\ \widehat w=M^{-1}w\), \(a=\sqrt\tau,\ \mu=a^{-1}\), and \(F(z)=a^{-1}f(M^{-1}z)\). Then the equation is
\[
 F(z)=\mu^{-2}F^*(\mu S(z+h))+\langle k,z\rangle+\gamma,\quad
 h=S\widehat c,\quad k=\widehat w/a,\quad \gamma=\beta/a.
 \tag{2}
\]
Proper lsc convex functions \(F\) correspond bijectively to everywhere finite Fréchet \(C^{1,1}\) functions \(G=e_F-q/2\) with \(\operatorname{Lip}(\nabla G)\le1/2\), by the previous note's centered Moreau bijection, with inverse \(F=((q/2+G)^*-q)^*\). Every extended-valued solution of the given equation is automatically proper lsc convex, as in the authors' Lemma 5.1. In \(G\)-coordinates conjugation negates, orthogonal substitution commutes, and \(F(\mu z)/\mu^2\) sends \(G\) to \(G(\mu z)/\mu^2\).

More generally for \(R(z)=P(z+h)+\langle k,z\rangle+\gamma\), substituting \(u=z+h\) in the envelope and completing the square yields \(e_R(s)=e_P(s+h-k)+\langle k,s\rangle-q(k)+\gamma\). Thus the full normalized equation is exactly
\[
 G(s)+\mu^{-2}G\big(\mu S(s+h-k)\big)
    =\langle \ell,s\rangle+\nu,\qquad
 \ell=(h+k)/2,\quad \nu=q(h-k)/2-q(k)+\gamma.
 \tag{3}
\]
Reconstruction from every \(G\) obeying (3) and the gradient bound is by the displayed inverse and \(f(x)=aF(Mx)\).

## 2. Dilation and the sharp signed drift threshold

If \(\mu\ne1\), (3) has an affine solution: its linear coefficient \(p\) solves \((I+\mu^{-1}S)p=\ell\), an invertible equation, and its constant is determined since \(1+\mu^{-2}>0\). The affine similarity in (3) fixes \(s_*=(I-\mu S)^{-1}\mu S(h-k)\); centered at \(s_*\) it is \(\mu S\). Add any sufficiently small nonzero multiple of
\[
 \|s-s_*\|^2\cos\!\left(\frac{\pi\log\|s-s_*\|}{\log\mu}\right)
\]
extended by zero at the center. It is \(C^{1,1}\) with bounded radial and tangential Hessian coefficients as in the positive-definite note, and is negated after the similarity and the factor \(\mu^{-2}\) because \(S\) preserves the norm. This gives continuum many nonquadratic solutions in the strict gradient ball; the inverse \(F\) is then finite strongly convex and \(C^{1,1}\).

Now suppose \(\mu=1\) and split \(X=X_+\oplus X_-\) into the eigenspaces of \(S\). Put
\[
 v=\widehat c_+-\widehat w_+,\qquad e=(\widehat w_--\widehat c_-)/2.
\]
The affine similarity is \((x,y)\mapsto (x+v,-y+\widehat c_-+\widehat w_-)\). Shift the negative coordinate by \(s_{0,-}=(\widehat c_-+\widehat w_-)/2\), and subtract from \(G\) an affine function of the positive coordinate with linear coefficient \(\ell_+/2\). Its constant can be chosen to remove the residual constant, because the two copies contribute twice that constant. The exact residual condition with unchanged Lipschitz bound is
\[
 g(x,y)+g(x+v,-y)=\langle e,y\rangle. \tag{4}
\]
Apply it twice to get \(g(x+2v,y)-g(x,y)=-2\langle e,y\rangle\). Differentiation and the Lipschitz bound give \(2\|e\|\le\|v\|\). This is (1) at \(\tau=1\), since
\(\|v\|^2-4\|e\|^2=\langle E^{-1}(c-w),c-w\rangle\).
Conversely, when \(v=0\) the bound gives \(e=0\), and take \(g=0\). Otherwise set
\[
 g(x,y)=-\frac{\langle v,x\rangle\langle e,y\rangle}{\|v\|^2}.
 \tag{5}
\]
This satisfies (4) and has gradient Lipschitz constant \(\|e\|/\|v\|\le1/2\). Under strict inequality, or when \(v=e=0\), the construction has strict gradient bound, giving the claimed finite strongly convex solution.

If \(X_-\ne0\), add an arbitrary linear function of \(y\) to (5) or to \(g=0\); this has the required oddness in (4) and leaves the gradient Lipschitz constant unchanged. If \(X_-=0,v\ne0\), add sufficiently small multiples of \(\cos(\pi\langle v,x\rangle/\|v\|^2)\) to \(g=0\). If \(X_-=0,v=0\), (4) is \(2g=0\), giving the unique positive-definite case. Thus there is never a finite number of solutions larger than one for selfadjoint \(E\). In the strict gradient regimes, small cosines (if \(v\ne0\)) or bounded smooth functions odd in some negative eigendirection also give strongly convex nonquadratic solutions.

## 3. At a nonzero null drift all domains lie in hyperplanes

Suppose \(\|v\|=2\|e\|>0\) and write \(u=v/\|v\|\in X_+\), \(r=e/\|e\|\in X_-\). The difference identity in §2 gives \(\nabla g(z+2v)-\nabla g(z)=-2e\) on identifying the summands with \(X\). The endpoints saturate the \(1/2\)-Lipschitz bound. Equality in the triangle inequality along each segment, then iteration, yields
\(\nabla g(z+tu)=\nabla g(z)-(t/2)r\) for all \(t\in\mathbb R\). Integrating in the \(u\)-direction, \(g(z+u)-g(z)=\langle\nabla g(z),u\rangle\); taking gradients gives \(\nabla\langle\nabla g(z),u\rangle=-r/2\). Thus along each line in direction \(r\) the \(u\)-component of the gradient already changes by \(-t/2\), and the full Lipschitz bound forces \(\nabla g(z+tr)=\nabla g(z)-(t/2)u\).

It follows that on the plane with variables \(\xi=\langle u,z\rangle,\eta=\langle r,z\rangle\), \(g\) is \(-\xi\eta/2\) plus an affine function, with the residual depending only on the orthogonal complement. Reinstating the fixed translations and affine terms does not alter this quadratic form or the separation. Therefore \(J=q/2+G\) on that plane is \((\xi-\eta)^2/4\) up to affine terms. In the unit direction \(b_-=(u-r)/\sqrt2\), \(J\) separates as \(t^2/2+\alpha t\) plus a function independent of \(t\). Hence \(J^*-q\) separates as \(-\alpha t\) plus a function independent of \(t\). Its conjugate \(F\) is finite only when \(\langle F\text{'s argument},b_-\rangle=-\alpha\), by the unrestricted supremum in \(t\). Pulling back by \(M\) gives the hyperplane assertion. This also shows why the boundary construction is genuinely extended-valued, not just a failure of strong convexity.

The source's quadratic result with \(A=\sqrt\tau\,|E|\) and its given linear system is recovered when the residual affine forcing admits an affine \(G\); at \(\tau=1\) that requires \(e=0\). The criterion and the nonzero null boundary explicitly go beyond that result. No classification for arbitrary nonsymmetric operators is claimed in this note.