# Legendre fixed points for operators congruent to orthogonal ones

This extends the selfadjoint classification for [Iusem–Reem–Reich (2019), equation (1.1) and Remark 15.1](https://journalofconvexanalysis.com/articles/jca26016/) to a genuinely nonsymmetric finite-dimensional class. Among other consequences an irrational plane rotation gives a *unique* fixed point for \(\tau=1,c=w=0\), while the authors' quarter-turn example gives infinitely many; the exact distinction is parity in its compact rotation group.

Let \(E\) be a real invertible matrix whose cosquare \(C=E^{-T}E\) is diagonalizable over \(\mathbb C\) with spectrum on the unit circle. Equivalently \(E=T^*OT\) for a real invertible \(T\) and an orthogonal \(O\) (below). This includes every real invertible normal matrix. For the equation
\[
 f(z)=\tau f^*(Ez+c)+\langle w,z\rangle+\beta
\]
with \(\tau>0\), set \(\widehat c=T^{-*}c,\ \widehat w=T^{-*}w\), \(X_\pm=\ker(O\mp I)\) and
\[
 v=(\widehat c-\widehat w)_+,\qquad e=(\widehat w-\widehat c)_-/2
\]
using orthogonal projections. The classification is:

* For \(\tau\ne1\), continuum many solutions exist, including finite strongly convex nonquadratic \(C^{1,1}\) ones.
* For \(\tau=1\), a solution exists exactly when \(2\|e\|\le\|v\|\). On the nonzero boundary \(2\|e\|=\|v\|>0\), every solution has domain in a proper affine hyperplane. Otherwise, whenever a solution exists there is a finite strongly convex \(C^{1,1}\) one.
* For \(\tau=1\) and nonempty solution set, uniqueness holds exactly when \(v=0\) and \(O\in\overline{\{O^{2j}:j\in\mathbb Z\}}\). In all other solvable cases there are at least continuum many solutions.

## 1. Reduction of the operator and of the equation

If \(E=T^*OT\), then \(C=T^{-1}O^2T\). Conversely if \(C\) is semisimple with unit-modulus spectrum, its powers have compact closure in the real invertible group. Averaging the Euclidean inner product over this closure yields a positive definite form with square root \(M\) such that \(C'=MCM^{-1}\) is orthogonal. For \(E'=M^{-1}EM^{-1}\) its cosquare is \(C'\). The general identities \(C'^*E'C'=E'\) and \(E'=E'^*C'\) follow directly from \(C'=E'^{-*}E'\). Orthogonality gives \(E'C'=C'E'\), so \(E'\) commutes with \(E'^*=E'C'^{-1}\) and is normal. Its polar factor \(O\) commutes with its absolute value, hence \(E'=|E'|^{1/2}O|E'|^{1/2}\), giving the desired real \(T=|E'|^{1/2}M\). These are matrix congruence and polar-decomposition facts, not a novelty claim.

Put \(F(s)=f(T^{-1}s)/\sqrt\tau\), \(\mu=1/\sqrt\tau\), \(h=O^*\widehat c,\ k=\mu\widehat w,\ \gamma=\mu\beta\). The equation for \(F\) is \(F(s)=\mu^{-2}F^*(\mu O(s+h))+\langle k,s\rangle+\gamma\). Using the centered Moreau bijection \(\Gamma(F)=G=e_F-q/2\), \(q=\|\cdot\|^2/2\), and its shift/linear/scaling rules from the selfadjoint note, all solutions correspond exactly to \(\operatorname{Lip}(\nabla G)\le1/2\) and
\[
 G(s)+\mu^{-2}G\big(\mu O(s+h-k)\big)=\langle\ell,s\rangle+\nu,
 \qquad \ell=(h+k)/2,\quad \nu=q(h-k)/2-q(k)+\gamma. \tag{1}
\]
The inverse is \(F=((q/2+G)^*-q)^*\). If \(\mu\ne1\), the affine coefficients solve \((I+\mu^{-1}O^*)p=\ell\) and a constant equation with coefficient \(1+\mu^{-2}\), so there is a particular affine solution. The affine similarity has a fixed point, and centered there it is \(\mu O\). Add the radial log-periodic function of the selfadjoint note, with arbitrarily small amplitude, using that \(O\) preserves norms. This gives the asserted dilation case, valid also on a real Hilbert space whenever the orthogonal congruence is given.

## 2. Drift and all solution counts when \(\mu=1\)

Write \(b=O(h-k)=\widehat c-O\widehat w\) with \(b_+=v\). In finite dimension solve \((I-O)s_0=b-v\) on \(X_+^\perp\), so that translating by \(s_0\) replaces the similarity by \(A(s)=Os+v\). Likewise solve \((I+O^*)p=\ell-e\) on \(X_-^\perp\), and subtract the resulting affine function with its constant chosen to absorb the residual constant. This leaves exactly
\[
 g(s)+g(A s)=\langle e,s\rangle,\qquad
 \operatorname{Lip}(\nabla g)\le\tfrac12. \tag{2}
\]
Twice applying (2) gives \(g(O^2s+2v)-g(s)=-2\langle e,s\rangle\). Differentiating at zero and projecting onto \(X_-\) (where \(O^2=I\)) gives \(2\|e\|\le\|v\|\). If \(v=0\), then \(e=0\) and \(g=0\) works. If \(v\ne0\), the bilinear function
\(-\langle v,s\rangle\langle e,s\rangle/\|v\|^2\) solves (2) because \(O^*v=v\) and \(O^*e=-e\), with gradient Lipschitz constant \(\|e\|/\|v\|\). A strict bound \(<1/2\) gives a finite strongly convex \(C^{1,1}\) reconstructed solution. For \(v\ne0,e=0\), small multiples of \(\cos(\pi\langle v,s\rangle/\|v\|^2)\) give multiplicity; for \(e\ne0\), add any linear function on \(X_-\), without changing the Lipschitz constant.

When \(v=0\), (2) becomes \(g(s)=-g(Os)\). By continuity it is invariant under \(K_0=\overline{\langle O^2\rangle}\). If \(O\in K_0\), it vanishes, giving uniqueness. Otherwise \(K=\overline{\langle O\rangle}\) is the disjoint union \(K_0\cup O K_0\). There exists \(s\) with trivial stabilizer in \(K\): in the unitary diagonalization of the real orthogonal \(O\) after complexification choose a real \(s\) with nonzero projection onto every eigenspace, respecting conjugate pairs. Any element of \(K\) acts by a scalar on each such eigenspace, so one fixing \(s\) acts as the identity. Hence \(K_0s\) and \(OK_0s\) are disjoint compacts. Take a smooth compactly supported function equal to 1 on the first and 0 on the second, average over \(K_0\) to get \(\phi\), and set \(g_0(s)=\phi(s)-\phi(Os)\). It is not zero, is smooth with bounded Hessian, and is negated by \(O\) since \(O^2\in K_0\). Small multiples solve (2) and give continuum many solutions.

## 3. Nonzero boundary never has an everywhere finite solution

At \(2\|e\|=\|v\|>0\), the subspace \(X_+\oplus X_-\) is invariant under \(A\), and the restriction of \(g\) there obeys exactly the selfadjoint equality-case proof. In particular on the plane generated by \(u=v/\|v\|\), \(r=e/\|e\|\), it is \(-\langle u,s\rangle\langle r,s\rangle/2\) up to affine terms. After reinstating the fixed translation and affine function, \(J=q/2+G\) restricts on a translate of that plane to \((\langle u,s\rangle-\langle r,s\rangle)^2/4\) plus affine terms. Thus along a full line in direction \(z_-=(u-r)/\sqrt2\), \(q-J\) is affine.

The function \(q-J\) is convex because its gradient \(I-\nabla J\) is monotone by the \(1\)-Lipschitz bound on \(\nabla J\). A differentiable convex function affine on one full line in direction \(z_-\) has the same affine slope in that direction globally: apply the supporting-plane inequality at any point to both ends of the line and send the line parameter to \(\pm\infty\). Consequently \(J\) splits along \(z_-\) as a quadratic of second derivative 1 plus an independent term. Then \(J^*-q\) splits off an affine term in that direction and its conjugate is finite only on the corresponding affine hyperplane, as claimed.

The published Examples 13.1–13.2 and Proposition 12.1 are antecedents, not the classification above. Exact article/title, authors and congruence/orthogonal/normal versions were screened; no same-scope answer was located. This result does not cover cosquares with growing powers, for which the companion prescribed finite-cardinality theorem uses a different mechanism.