# Behrndt’s conjecture fails even with a decaying even potential and full half-line essential spectra

**Theorem.** For any strictly decreasing \(a_j>0\) with \(a_j\to0\) there is a bounded real even continuous \(q\) on \(\mathbb R\), smooth on each half-line separately, with \(q(x)\to0\) at both ends, with the following properties. The definite operator \(T=-d^2/dx^2+q\) has \(\sigma_{\rm ess}(T)=[0,\infty)\) and has a discrete negative spectrum containing every \(-a_j\). The indefinite operator \(A=(\operatorname{sgn}x)T\) on \(H^2(\mathbb R)\) has **exactly real spectrum** \(\sigma(A)=\mathbb R\); it has real embedded eigenvalues at \(\pm a_j\). The Weyl singularities from the two half-lines cancel exactly in the nonreal matching denominator.

This disproves the [2006 conjecture printed by Behrndt in 2013, p. 300](https://www.numerik.math.tugraz.at/~behrndt/openproblem.pdf#page=2) with \(p=1,\ r(x)=\operatorname{sgn}x\), even in the decaying subclass. It also satisfies the stronger setting in [Behrndt–Schmitz–Teschl–Trunk (2024), Example 3.2 and Theorem 3.1(ii)](https://www.mat.univie.ac.at/~gerald/ftp/articles/PertIndSL.pdf#page=10): the two opposite-sign essential half-line spectra are \([0,\infty)\) and \((-\infty,0]\), meet at \(0\), and the two one-sided-resolvent alternatives of property (P) both fail. [Behrndt–Katatbeh–Trunk (2008), Theorem 2](https://www.applied.math.tugraz.at/~behrndt/BehrndtKatatbehTrunk08.pdf#page=3) describe real embedded eigenvalues approaching zero as an alternative to nonreal accumulation under their additional inverse-square tail hypothesis; we do not claim that additional pointwise hypothesis. [Karabash–Trunk (2009), §4](https://arxiv.org/pdf/0707.0865#page=11) use inverse Weyl design to produce actual nonreal accumulation, while [Karabash, §6](https://arxiv.org/pdf/0902.4900#page=31) discusses an example with wholly real indefinite spectrum and one negative definite eigenvalue. The single-step insertion below is classical double commutation [Gesztesy–Teschl (1996)](https://doi.org/10.1090/S0002-9939-96-03299-6); the point here is the decaying realization of infinitely many opposite equal-mass pairs, with exact cancellation. No claim is made for faster decay classes that rule out positive embedded atoms.

## 1. Single-pole insertion and its local estimates

Work on \([0,\infty)\) with a smooth bounded real potential \(Q\), Dirichlet boundary condition at 0, and Weyl slope \(m_Q(z)=u_z'(0)\) for the normalized \(L^2\) solution \(u_z(0)=1\) at \(z\notin\mathbb R\). For real \(E\), solve \(-\phi''+Q\phi=E\phi\), \(\phi(0)=0,\ \phi'(0)=1\), and set
\[
D=1+\gamma\int_0^x\phi^2,\quad h=D'/D,\quad Q_\gamma=Q-2h',
\quad\gamma>0.
\]
Whenever \(Q_\gamma\) is bounded,
\[
m_{Q_\gamma}(z)=m_Q(z)+\frac{\gamma}{E-z}. \tag{1}
\]
Indeed \(b=\gamma\phi/D\) satisfies \((-d^2/dx^2+Q_\gamma)b=Eb\), as follows from \(h'+h^2=D''/D\). Put \(W=\phi u_z'-\phi'u_z\), \(K=W/(E-z)\), so \(K'=\phi u_z\). Applying the new differential expression minus \(z\) to \(u_z-bK\) gives \(-2h'u_z-bW+2b'K'+bK''=(-2h'+2(b\phi)')u_z=0\). Its initial value and slope are \(1,m_Q(z)+\gamma/(E-z)\). It is \(L^2\): \(b\in L^2\) by integrating \(D'/D^2\), and with \(I(x)=\int_0^x\phi u_z\) one has \(K=I+W(0)/(E-z)\) and
\[
|u_z-bI|^2=|u_z|^2-\left(\frac{\gamma|I|^2}{D}\right)'.
\]
This proves (1), including for insertion into the positive continuum; no isolated-gap condition is needed for this identity.

We use the elementary endpoint estimate
\[
|\phi(x)|^2+L^2|\phi'(x)|^2\ \le\ \frac{C_B}{L}\int_{x-L}^x|\phi(t)|^2\,dt
\quad\text{if}\quad |Q-E|\le B/L^2\text{ on }[x-L,x]. \tag{2}
\]
Rescale to \([-1,0]\); if the estimate failed, take normalized endpoint data of squared norm one and solutions of \(f''=\xi f\), \(\|\xi\|_\infty\le B\), with \(L^2\) norms tending to zero. Gronwall bounds \(f,f'\) uniformly and the equation bounds \(f''\); a \(C^1\)-convergent subsequence would have zero limit and nonzero endpoint data, a contradiction. Since \(D\ge\gamma\int_{x-L}^x\phi^2\), this gives \(h\le C_B/L\) and
\[
|h'|=\left|\frac{2\gamma\phi\phi'}{D}-h^2\right|
\le (C_B+C_B^2)/L^2. \tag{3}
\]
These estimates do not require \(\phi\) to be free of zeros, and the constants are independent of \(\gamma\). On any fixed compact interval \(Q_\gamma-Q\to0\) with all derivatives as \(\gamma\downarrow0\).

## 2. A finite insertion preserves decay

Suppose \(Q(x)\to0\) and \(E\ne0\) is not already a Dirichlet eigenvalue. We show \(h'\to0\), so \(Q_\gamma\) is bounded and tends to zero.

For \(E<0\), the Dirichlet seed is not \(L^2\). On a tail, \(\phi''=(Q-E)\phi\) with \(Q-E\) strictly positive, so after at most one zero \(\phi\) has fixed sign. With positive sign its derivative increases and is eventually positive. Indeed if it stayed nonpositive, the function and derivative would tend to zero; then for a constant \(c>0\) with \(Q-E\ge c^2\), \((e^{-cx}(\phi'+c\phi))'\ge0\) would give \(\phi'+c\phi\le0\) and hence exponential decay, contradicting non-square-integrability. The Riccati equation \(r'=Q-E-r^2\) for \(r=\phi'/\phi>0\), with barriers at \(\sqrt{-E}\pm\epsilon\), therefore yields \(r\to\sqrt{-E}\). Now l’Hôpital gives \(h\to 2\sqrt{-E}\), and \(h'=2rh-h^2\to0\).

For \(E>0\), set \(L=E^{-1/2}\) and \(U(x)=\phi(x)^2+L^2\phi'(x)^2>0\). Then \(|(\log U)'|\le L|Q|\to0\). For any fixed integer \(N\ge1\) and sufficiently large \(x\), \(U(t)\ge U(x)/2\) throughout \([x-NL,x]\), and \(|Q-E|\le2/L^2\) there. Apply (2) to each of the \(N\) disjoint length-\(L\) blocks, observing at its right endpoint. This gives
\[
\int_0^x\phi^2\ge\frac{NL}{2C_2}U(x).
\]
Since \(N\) is arbitrary, \(U(x)/\int_0^x\phi^2\to0\). The formula for \(h'\), using \(2|\phi\phi'|\le U/L\), now gives \(h,h'\to0\) also in this case.

## 3. Matched pairs and the decaying limit

Start with \(Q_0=0\). At step \(j\) insert first \(-a_j\), then \(+a_j\), into the same Dirichlet spectral measure, with the *same* positive residue \(\gamma_j\). Both insertions are at energies not previously having atoms by (1) and the free Weyl formula. Each intermediate potential still tends to zero by §2. To control this decay jointly, put \(L_j=a_j^{-1/2}\) and choose \(R_j\ge j\) sufficiently far that \(|Q_{j-1}(x)|\le a_j\) on \([R_j,\infty)\). By (3) the first insertion has potential bounded by \(C a_j\) on \([R_j+L_j,\infty)\) for an absolute \(C\), independent of the residue. Use (3) again on this new tail for the positive insertion: the bound on \(|Q-a_j|\) there is \((C+1)a_j\), so after the second insertion the tail bound is \(C_* a_j\) on \([R_j+2L_j,\infty)\), with another absolute constant. Neither threshold depends on the common residue. On the fixed interval \([0,M_j]\), \(M_j=R_j+2L_j\), the two successive transformations converge in every fixed \(C^k\) norm to the starting potential as the common residue goes to zero; for the second seed this follows by continuous dependence of the initial-value equation on the first perturbed potential. Choose \(\gamma_j\le2^{-j}\) also so that
\[
\|Q_j-Q_{j-1}\|_{C^j[0,M_j]}\le2^{-j}.
\]
It follows from these prefix and tail bounds that all \(Q_j\) are uniformly bounded, and they converge in \(C^\infty\) on compact intervals to a real \(Q_\infty\). For \(j\ge J\), on \([M_J,\infty)\) their size is at most \(C_* a_J+\sum_{i>J}2^{-i}\): start with the stage \(J\) tail bound; each later stage either replaces the bound by at most \(C_*a_i\) (past its own cutoff) or increases it by at most \(2^{-i}\). Consequently \(Q_\infty(x)\to0\).

The Weyl formula also passes to the limit. The functions in (1) converge for each nonreal \(z\), because the residues are summable. The associated \(u_{j,z}\) converge locally by ODE dependence and satisfy \(\|u_{j,z}\|_2^2=\operatorname{Im}m_{Q_j}(z)/\operatorname{Im}z\) by Green's identity. Fatou and the limit-point property of the bounded limiting potential identify the \(L^2\) limit solution normalized at zero. Thus
\[
m(z)=-\sqrt{-z}
+\sum_{j\ge1}\gamma_j\left(\frac1{-a_j-z}+\frac1{a_j-z}\right). \tag{4}
\]
Each square root here and below is principal with positive real part for nonreal argument. Stieltjes inversion gives the Dirichlet half-line measure as the free absolutely continuous measure on \([0,\infty)\) plus atoms of mass \(\gamma_j\) at each \(\pm a_j\).

## 4. Cancellation and the actual spectra

Take \(q(x)=Q_\infty(|x|)\). It is even and bounded, so \(T,A\) have domain \(H^2(\mathbb R)\); relative compactness of the decaying multiplication by \(q\) with respect to the free resolvent gives \(\sigma_{\rm ess}(T)=[0,\infty)\). Its odd sector is the Dirichlet half-line realization, so its discrete negative spectrum contains all \(-a_j\) and accumulates to 0. Both definite Dirichlet halves have essential spectrum \([0,\infty)\) and have all these negative eigenvalues. Therefore \(\sigma_{\rm ess}(H_+)\cap\sigma_{\rm ess}(-H_-)=\{0\}\). The first alternative of (P) fails because \(-a_j\in\sigma(H_+)\) and \(a_j\in\sigma(-H_-)\); the opposite alternative fails because the ordinary essential half-lines fill its two one-sided intervals.

For nonreal \(z\), solve the inhomogeneous equation for \(A-z\) first with zero Dirichlet values on the halves. Then add a common multiple of the right \(u_z(x)\) and left \(u_{-z}(-x)\), which have the same normalized boundary value and whose derivative difference at zero is \(m(z)+m(-z)\). If that denominator is nonzero, the common multiple enforcing derivative matching is a bounded linear correction on \(L^2\): Dirichlet resolvents map to \(H^2\), so their derivative traces are bounded. The matching solution lies in global \(H^2\). By (4) the added series is odd, and
\[
m(z)+m(-z)=-\sqrt{-z}-\sqrt z\ne0\qquad (z\notin\mathbb R).
\]
Thus all nonreal \(z\) belong to the resolvent. Every real parameter belongs to the spectrum by the usual cutoff free plane waves moved to the positive tail for nonnegative energies and to the negative tail for nonpositive energies (where the sign reverses); the errors from the cutoffs and \(q\) tend to zero.

At each \(\lambda=\pm a_j\), the positive half-line has a Dirichlet \(L^2\) eigenfunction at \(\lambda\), and the definite reflected negative half-line has one at \(-\lambda\). Both vanish at zero and have nonzero derivative there, so they can be glued by matching derivatives to give a genuine \(H^2(\mathbb R)\) eigenfunction of \(A\). With derivative normalized to 1 after the reflection sign, their squared norms on the halves are both \(1/\gamma_j\) by the Dirichlet atom normalization; these are neutral embedded eigenvectors. The construction therefore never needs to hide negative definite eigenvalues by opening gaps in the essential spectrum.