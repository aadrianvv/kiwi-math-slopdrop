# A smooth bounded multiplication potential destroys the harmonic oscillator Riesz basis

Let \(H_0=-d^2/dx^2+x^2\) on its self-adjoint domain in \(L^2(\mathbb R)\). There is a \(C^\infty\) bounded potential \(V:\mathbb R\to i\mathbb R\), odd and with \(\|V\|_\infty\le\pi/2\), such that \(H_0+V\) has infinitely many real simple eigenvalues whose rank-one spectral projections have unbounded norms. Consequently its eigenfunctions and associated functions cannot contain a Riesz basis. Only a basis of individual root vectors is excluded; a basis of grouped invariant subspaces is a different question. The numerical upper bound \(\pi/2\) on the potential is not claimed optimal.

This answers [Petr Siegl's 2015 AIM Problem 15.1, original sheet](https://nsa.fjfi.cvut.cz/problems/04_AIM_2015/2015-25/2015-25_AIM_Siegl.pdf#page=1), which asks this for arbitrary bounded **multiplication** potentials. [Adduci–Mityagin, arXiv:0912.2722](https://arxiv.org/pdf/0912.2722#page=20), Proposition 16 and the paragraph immediately after its proof, already obtain the analogous failure for a bounded nonmultiplication operator, explicitly noting the missing multiplication-potential case; their positive result for bounded potentials of norm below 1 is prior. Siegl's [research statement, p.11](https://aimath.org/~farmer/print/prob_list.pdf#page=11) likewise separates these two problems and lists the positive finite-\(p\) and grouped-subspace results. [Mityagin–Siegl, arXiv:2601.09800](https://arxiv.org/abs/2601.09800) proves projection growth for a distinct class of unbounded polynomial perturbations. The later [Mityagin–Siegl 2026 paper, §1 after (1.16)](https://link.springer.com/article/10.1007/s11005-026-02190-5) still records failure of the Riesz property for sufficiently large bounded oscillator multipliers as open. Targeted searches for the bounded-potential AIM problem, arbitrary \(L^\infty\) oscillator perturbations, and oscillatory/PT-symmetric multiplier counterexamples did not locate an exact antecedent.

## 1. Hermite bulk asymptotics in the indexing needed here

Write \(h_m\) for the real, normalized Hermite function with positive leading polynomial coefficient and \(H_0h_m=E_mh_m\), \(E_m=2m+1\). Set \(E=E_n\), \(y=\cos\theta\), and
\[
 \Phi_n(\theta)=E\int_{\cos\theta}^{1}(1-v^2)^{1/2}\,dv
       =\frac E2(\theta-\sin\theta\cos\theta).
\]
For each fixed \(j\in\mathbb Z\), uniformly on compact bulk intervals in \(0<\theta<\pi\),
\[
 h_{n+j}(\sqrt E\cos\theta)=
 \sqrt{\frac2\pi}\,E^{-1/4}(\sin\theta)^{-1/2}
 \bigl[\cos(\Phi_n(\theta)+j\theta-\pi/4)+o(1)\bigr].
 \tag{1}
\]
Here is a direct normalization and phase verification. Set \(G(y)=E^{1/4}h_{n+j}(\sqrt E y)\), \(k(y)=\sqrt{1+2j/E-y^2}\), \(s=\int_0^y k(v)\,dv\) and \(w(s)=k(y)^{1/2}G(y)\). The Hermite equation becomes \(w''+E^2w=Q(s)w\), where \(Q\) is bounded on every fixed compact bulk interval, uniformly for large \(n\) and a fixed finite list of \(j\). The sine-kernel variation formula and Gronwall give
\[
 w(s)=w(0)\cos(Es)+E^{-1}w'(0)\sin(Es)+O(E^{-1})
\]
uniformly on those intervals, provided the displayed initial data are bounded. For \(m=2k_0\), the Hermite value is
\(h_{2k_0}(0)=(-1)^{k_0}\pi^{-1/4}\sqrt{\binom{2k_0}{k_0}}/2^{k_0}\) and its derivative vanishes. For \(m=2k_0+1\) the value vanishes and \(h_m'(0)=\sqrt{2m}\,h_{m-1}(0)\). Stirling and \(k'(0)=0\) therefore give the leading term \(\sqrt{2/\pi}\cos((n+j)\pi/2-Es)\) for \(w(s)\). Finally
\[
 Es=E\int_0^y\sqrt{1-v^2}\,dv+j\arcsin y+O(E^{-1}),
\]
and \(E\int_0^1\sqrt{1-v^2}\,dv=E\pi/4\), proving (1). The Volterra formula also applies for negative \(s\) by reversing integration limits.

From (1), \(|h_{n+j}(x)|^2dx\) in \(\theta\) converges on fixed bulk intervals to \(d\theta/\pi\), since the doubled phase has derivative \(2E\sin^2\theta\). Because the functions are normalized, the total mass outside any specified finite union of bulk intervals has the complementary limiting mass. This justifies discarding their turning-point, central, and exterior tails without a uniform turning-point formula.

## 2. A bounded carrier that produces a single reflection of mode indices

On \(\ell^2(\mathbb Z)\), write \(De_j=2j e_j\), and let \(Re_j=e_{1-j}\). Fix \(0<c<1\), and a finite list of offsets \(|j|,|k|\le J\). We show how to approximate the matrix \(icR\) in this moving Hermite corner by prescribing a potential on just one spatial annulus. The approximation is uniform over all completions outside this annulus whose norms stay at most \(\pi/2\).

Choose a real even trigonometric polynomial \(g\) of period \(2\pi\), with \(g(u+\pi)=-g(u)\), \(|g|\le1\), and first Fourier coefficient \(\gamma=(2\pi)^{-1}\int_0^{2\pi}g(u)\cos u\,du\ge 2c/\pi\). Such \(g\) exists as a sufficiently high Fejér mean of \(\operatorname{sgn}(\cos u)\), whose first coefficient is \(2/\pi\); positivity of the Fejér kernel preserves the bound and the symmetries. Put \(b=c/\gamma\le\pi/2\).

For small \(\varepsilon>0\), choose an even smooth cutoff \(\chi(y)\in[0,1]\), supported on \(\varepsilon<|y|<1-\varepsilon\) and equal to 1 on \(2\varepsilon\le|y|\le1-2\varepsilon\). On the prescribed annulus use
\[
 V_n(\sqrt E\cos\theta)=ib\,\chi(\cos\theta)\,g(\Psi_n(\theta)),\qquad
 \Psi_n(\theta)=2\Phi_n(\theta)+\theta-\pi/2,
 \tag{2}
\]
and let this individual summand be zero outside. It is smooth and bounded by \(\pi/2\). Since \(\Psi_n(\pi-\theta)=E\pi-\Psi_n(\theta)\), \(E=2n+1\) is odd, and \(g\) is even and half-period-odd, this summand is purely imaginary and odd as a function of \(x\).

Using (1) and \(dx=-\sqrt E\sin\theta\,d\theta\), on the bulk the Hermite product in the increasing \(\theta\) integral is
\[
 \frac1\pi\bigl\{\cos((j-k)\theta)+
        \cos(\Psi_n(\theta)+(j+k-1)\theta)\bigr\}\,d\theta+o(1)d\theta .
\]
In (2), \(g\) has zero constant coefficient. In its product with the first cosine all terms are oscillatory. In its product with the second, just the first Fourier harmonic of \(g\) has a nonoscillatory term; its value is \(\gamma\cos((j+k-1)\theta)\). Every other integral tends to zero by integration by parts on the cutoff support, since \(\Phi_n'=E\sin^2\theta\) and the remaining phases and amplitudes have bounded derivatives for fixed list and cutoff. Consequently the annular contribution tends to
\[
 \frac{ic}{\pi}\int_0^\pi\chi(\cos\theta)\cos((j+k-1)\theta)\,d\theta ,
\]
which differs from \(ic\,\mathbf1_{\{j+k=1\}}\) by \(O(\sqrt{\varepsilon})\). Indeed the omitted angular measure is \(O(\sqrt\varepsilon)\), and the full cosine integral for a nonzero integer frequency is zero. By the mass conclusion of §1 and Cauchy–Schwarz, assigning **any** bounded potential of norm at most \(\pi/2\) outside the prescribed annulus changes these finite matrix entries by at most \(O(\sqrt\varepsilon)+o(1)\); the support of the change is contained in the complement of the subannulus where \(\chi=1\). Thus to reach any given finite corner accuracy, first take \(\varepsilon\) small and then \(n\) large. Old or future annuli do not affect this accuracy.

## 3. From the finite corner to the two large simple spectral projections

The pair \(j=0,1\) for \(D+icR\) has matrix
\[
 \begin{pmatrix}0&ic\\ic&2\end{pmatrix},\qquad
 \lambda_\pm(c)=1\pm\sqrt{1-c^2}.
\]
Each of its two rank-one projections has norm at least \(c/(2\sqrt{1-c^2})\), as seen from the off-diagonal entry of \((D+icR-\lambda_\mp I)/(\lambda_\pm-\lambda_\mp)\) on this pair. The remaining pairs \((j,1-j)\) for \(j\le-1\) have eigenvalues \(1\pm\sqrt{(2j-1)^2-c^2}\), outside \(|z-1|\le2\). This description gives the spectrum in a neighborhood of the two displayed simple eigenvalues: the block inverses for \(|j|\to\infty\) are uniformly \(O(1/|j|)\) on a compact \(z\) set.

For clarity, approximating a sufficiently large finite corner really does control the individual spectral projections. Reindex the Hermite basis of \(H_0+V-E_n\) by \(j=m-n\), hence \(j\ge-n\). Extend its bounded perturbation by zero on the omitted \(j<-n\) coordinates of \(\ell^2(\mathbb Z)\), obtaining \(D+\widetilde V_n\); its remaining summand is the diagonal \(2j\) for \(j<-n\). Write \(R_0=(D-6i)^{-1}\). For any admissible bounded perturbation \(\widetilde V_n\), both resolvent factorizations at \(6i\) have inverse factors bounded uniformly, because \(\|\widetilde V_n\|\le\pi/2\) and \(\|icR\|\le1\). In particular
\[
 (D+\widetilde V_n-6i)^{-1}-(D+icR-6i)^{-1}
  =(I+R_0\widetilde V_n)^{-1}
     R_0(icR-\widetilde V_n)R_0
   (I+icR R_0)^{-1}.
 \tag{3}
\]
The middle sandwich is as small as desired by choosing a large \(J\) and then accurately matching entries for \(|j|,|k|\le J\). Indeed if \(P_J\) is the corresponding coordinate projection, the two terms in this sandwich involving \(1-P_J\) have norm at most a constant times \(\|R_0(1-P_J)\|\to0\); the remaining finite matrix tends to zero in norm with the entry errors. This is quantitative for each fixed \(c\) and a prescribed accuracy. The resolvent identity
\[
 (L-z)^{-1}=(L-6i)^{-1}[I-(z-6i)(L-6i)^{-1}]^{-1}
\]
then transfers arbitrarily small norm errors to both fixed circles centered at \(\lambda_\pm(c)\) of radius \(\tfrac13\sqrt{1-c^2}\), uniformly around each circle. For sufficiently small error the inverse factors there stay invertible. Integrating around the circles gives Riesz projections arbitrarily close in norm to the two rank-one projections of \(D+icR\). Norm difference less than 1 implies equality of their ranks (restrict either projection to the range of the other). The omitted diagonal block is negative and has no eigenvalues in these circles.

## 4. A single smooth potential and the failure of Riesz basisness

Choose \(c_\ell\uparrow1\) with \(0<c_\ell<1\). At stage \(\ell\), first choose the finite index window and accuracy in §3 so that the two projections differ from the specified rank-one projections by less than \(1/2\) in norm. Then choose \(\varepsilon_\ell\) and \(n_\ell\) according to §2. Take \(n_\ell\) large enough that the support annulus of (2) is farther from zero than all earlier support annuli, and the new energy windows are disjoint from the earlier ones. Sum these annular functions to obtain \(V\). Their supports are disjoint and locally finite, so \(V\) is \(C^\infty\), purely imaginary, odd and bounded by \(\pi/2\). The matching at each stage was uniform over the bounded potential outside that annulus, hence remains true for the final \(V\).

The bounded perturbation has compact resolvent on the oscillator domain. Each stage produces two simple eigenvalues near \(E_{n_\ell}+\lambda_\pm(c_\ell)\) with projection norms at least \(c_\ell/(2\sqrt{1-c_\ell^2})-1/2\), tending to infinity. The anti-linear involution \(u(x)\mapsto\overline{u(-x)}\) commutes with the operator; each of these spectral disks is invariant under conjugation and has just one algebraically simple eigenvalue, so that eigenvalue is real. If individual root vectors contained a Riesz basis, the basis vectors belonging to each such one-dimensional eigenspace would give its rank-one spectral projection as a coordinate projection of that basis: the spectral projection annihilates all root vectors belonging to other eigenvalues, and completeness requires a vector in its own eigenspace. Coordinate projections of a Riesz basis have uniformly bounded norms. The displayed unbounded norms are the contradiction.