# All Legendre–Fenchel fixed points for positive definite E

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

Iusem–Reem–Reich, [Fixed points of Legendre-Fenchel type transforms](https://journalofconvexanalysis.com/articles/jca26016/), J. Convex Anal. 26 (2019), 275–298, [Remark 15.1](https://arxiv.org/pdf/1708.00464#page=21), ask whether their equation (1.1) has a unique solution whenever the invertible operator \(E\) is positive definite. They explicitly leave even \(f=\tau f^*\), \(0<\tau\ne1\), and \(f(x)=f^*(x+c)\), \(c\ne0\), undecided and suspect nonuniqueness. Here is an exact classification in their positive-definite setting, including all extended-valued solutions. Their §2 definition of positive definite explicitly includes selfadjointness; in conjunction with bounded invertibility this gives \(E\ge \alpha I\) for some \(\alpha>0\).

**Theorem.** Let \(X\ne\{0\}\) be a real Hilbert space, \(E\) bounded, selfadjoint, positive definite and boundedly invertible, \(\tau>0\), \(c,w\in X\) and \(\beta\in\mathbb R\). Then
\[
 f(x)=\tau f^*(Ex+c)+\langle w,x\rangle+\beta \quad(x\in X)
 \tag{1}
\]
has a unique solution if and only if \(\tau=1\) and \(c=w\). In every other case there are continuum many nonquadratic solutions, even among everywhere finite strongly convex \(C^{1,1}\) functions. In fact there is a bijection between all solutions and a concrete ball of differentiable functions satisfying just a linear antisymmetry under one affine similarity, given below.

## 1. Centered Moreau coordinates

Write \(q(x)=\|x\|^2/2\) and \(e_F=F\square q\) for the usual unit-parameter Moreau envelope of a proper norm-lower-semicontinuous convex \(F\). Define \(\Gamma(F)=e_F-q/2\). This is a bijection from such \(F\) onto the everywhere finite Fréchet differentiable functions \(G:X\to\mathbb R\) with \(\operatorname{Lip}(\nabla G)\le1/2\).

For the forward direction, the Moreau gradient formula gives \(\nabla G(s)=s/2-\operatorname{prox}_F(s)\). For \(P=\operatorname{prox}_F\), subgradient monotonicity applied to \(s-P(s)\in\partial F(P(s))\) gives \(\|P(s)-P(t)\|^2\le\langle P(s)-P(t),s-t\rangle\); completing the square yields the claimed Lipschitz bound. For the inverse, put \(J=q/2+G\). Its gradient is monotone and \(1\)-Lipschitz, hence \(J\) is convex and \(J(x+h)\le J(x)+\langle\nabla J(x),h\rangle+q(h)\). Optimizing this upper bound in \(h\) inside \(J^*(y)\) gives
\[
 J^*(y)-q(y)\ \ge\
 \langle x,y\rangle-J(x)+q(y-\nabla J(x))-q(y).
\]
The supremum on the right over \(x\) equals the left, since \(q(y-\nabla J(x))\ge0\). Each expression on the right is affine continuous in \(y\), and \(J^*\) is finite at \(\nabla J(x)\). Therefore \(H=J^*-q\) is proper lsc convex and \(F=H^*\) is well defined. The identity \((F\square q)^*=F^*+q\) follows directly by taking the supremum in the two separate variables in the infimal convolution. Since \(F\square q\) is finite continuous convex, it follows that \(F\square q=J\). This also gives uniqueness of the inverse.

Moreau's identity \(e_F+e_{F^*}=q\) says \(\Gamma(F^*)=-\Gamma(F)\). Indeed if \(x=P(s)\) and \(y=s-x\in\partial F(x)\), then \(y=\operatorname{prox}_{F^*}(s)\) and \(F(x)+F^*(y)=\langle x,y\rangle\), proving the identity. For \(d\in X\), \(\mu>0\), introduce
\[
 (T_dF)(z)=F(z+d)-\langle d,z\rangle-q(d),
 \qquad (D_\mu F)(z)=\mu^{-2}F(\mu z).
\]
A change of variables in the infimal convolution gives \(e_{T_dF}(s)=e_F(s+2d)-\langle d,s\rangle-2q(d)\) and \(e_{D_\mu F}(s)=\mu^{-2}e_F(\mu s)\). Thus the two induced operations in \(G\) coordinates are precisely
\[
 \Gamma(T_dF)(s)=G(s+2d),\qquad
 \Gamma(D_\mu F)(s)=\mu^{-2}G(\mu s).
 \tag{2}
\]
No differentiability of \(F\) or second-order differentiability of \(G\) is used in this bijection.

## 2. Normalize the parameters exactly

A solution of (1) is automatically proper lsc convex: if \(f\) ever takes \(-\infty\), then \(f^*\equiv+\infty\), contradicting (1); if \(f\equiv+\infty\), then \(f^*\equiv-\infty\), again impossible. The right side of (1) is lsc convex. These are also the observations of Iusem–Reem–Reich Lemma 5.1.

Let \(M=E^{1/2}\), \(\widehat c=M^{-1}c\), \(\widehat w=M^{-1}w\). Then \(\widehat f(z)=f(M^{-1}z)\) obeys (1) with \(E=I,c=\widehat c,w=\widehat w\), since \(\widehat f^*(u)=f^*(Mu)\). Set
\[
 a=\sqrt{\tau},\qquad \mu=a^{-1},\qquad
 d=\frac{\widehat c-\widehat w}{1+a},\qquad
 m=\widehat w+ad=\widehat c-d,\qquad
 b=\frac{\beta+a q(d)}{1+\tau}.
\]
Writing \(\widehat f(z)=aF(z)+\langle m,z\rangle+b\) yields
\(\widehat f^*(z+\widehat c)=aF^*(\mu(z+d))-b\). Substitution, division by \(a\), and \(\tau=\mu^{-2}\) reduce (1) exactly to
\[
 F=T_dD_\mu(F^*).
\]
Consequently the entire solution set is parameterized by
\[
 \boxed{\ \operatorname{Lip}(\nabla G)\le\tfrac12,\qquad
                 G(s)=-\mu^{-2}G\big(\mu(s+2d)\big)\quad(s\in X),\ }
 \tag{3}
\]
where \(G\) is finite Fréchet differentiable. Recovery is
\[
 J=q/2+G,\qquad F=(J^*-q)^*,\qquad
 f(x)=aF(Mx)+\langle m,Mx\rangle+b.
\]
This includes \(G=0\), which recovers the previously known quadratic solution.

## 3. Nonzero solutions of the antisymmetry

If \(\mu=1,d=0\), (3) forces \(G=0\), as in the authors' Proposition 9.1. Otherwise the following explicit functions give (3) for every sufficiently small real \(\epsilon\).

* **Nontrivial translation (\(\mu=1,d\ne0\)).** Take \(G(s)=\epsilon\cos(\pi\langle d,s\rangle/(2\|d\|^2))\). Translation by \(2d\) adds \(\pi\) to the argument, while the Hessian norm is at most \(|\epsilon|\pi^2/(4\|d\|^2)\).
* **Nontrivial dilation (\(\mu\ne1\)).** The affine similarity fixes \(s_*=2\mu d/(1-\mu)\). Put \(\omega=\pi/\log\mu\) and
  \[
   G(s_*+v)=\epsilon\|v\|^2\cos(\omega\log\|v\|)\quad(v\ne0),
   \qquad G(s_*)=0.
  \]
  On replacing \(v\) by \(\mu v\), the square factor is multiplied by \(\mu^2\) and the cosine changes sign. For \(\psi(r)=r^2\cos(\omega\log r)\), both \(\psi''(r)=(2-\omega^2)\cos(\omega\log r)-3\omega\sin(\omega\log r)\) and \(\psi'(r)/r=2\cos(\omega\log r)-\omega\sin(\omega\log r)\) are bounded. These are the radial and tangential Hessian coefficients off \(s_*\). The gradient tends to zero at \(s_*\), where the quadratic upper bound proves Fréchet differentiability with derivative zero. Integrating along a line segment (splitting the segment at \(s_*\) if necessary) gives the global Lipschitz bound, valid also in infinite dimension.

For all small nonzero \(\epsilon\), write \(\kappa=\operatorname{Lip}(\nabla G)<1/2\). Then \(J\) is \((1/2-\kappa)\)-strongly convex and \(1/2+\kappa\)-smooth. Standard Hilbert-space conjugate duality between smoothness and strong convexity shows \(J^*\) is \((1/2+\kappa)^{-1}\)-strongly convex and \((1/2-\kappa)^{-1}\)-smooth (and finite). Hence \(H=J^*-q\) and \(F=H^*\) are finite strongly convex and \(C^{1,1}\), and invertible linear change of variables and positive scaling preserve these properties. A finite convex quadratic has a quadratic Moreau envelope, by solving its strictly convex quadratic proximal minimization; neither displayed \(G\) is quadratic when \(\epsilon\ne0\). Distinct \(\epsilon\) give distinct solutions by the bijection.

This treats both of the exact open examples, and all parameters of the positive-definite regime at once. The centered coordinates are an application of the classical [Moreau envelope and decomposition](https://doi.org/10.24033/bsmf.1625); the known quadratic solution, the unique case \(\tau=1,c=w\), and smooth restricted uniqueness belong to Iusem–Reem–Reich (Propositions 8.1 and 9.1 and Theorem 3.1). The article's own squared identity in Lemma 5.2 is necessary but not sufficient to give these examples. [Alves–Svaiter on generalized conjugation fixed-point existence](https://arxiv.org/abs/0805.4601) does not classify this weighted affine equation. Targeted searches on the author names, article, Remark 15.1, translated and scaled conjugation and these Moreau coordinates, and direct Cinna/Kiwi code searches for Iusem, Legendre-Fenchel and arXiv:1708.00464, did not locate the classification or either nonquadratic family as a prior answer. No claim is made for an indefinite or nonsymmetric \(E\) here.