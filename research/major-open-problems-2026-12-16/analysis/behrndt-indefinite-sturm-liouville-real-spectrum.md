# Behrndt’s indefinite Sturm–Liouville conjecture fails: infinitely many negative definite eigenvalues and wholly real indefinite spectrum

**Theorem.** There is an even, bounded, real continuous potential \(q\) on \(\mathbb R\), smooth on each closed half-line separately, such that \(T=-d^2/dx^2+q\) is bounded below, \(\inf\sigma_{\rm ess}(T)=0\), and \(\sigma(T)\cap(-\infty,0)\) consists of discrete eigenvalues accumulating to \(0\). Yet \(A=(\operatorname{sgn}x)T\), with \(\operatorname{dom}A=\operatorname{dom}T=H^2(\mathbb R)\), has \(\sigma(A)\subset\mathbb R\). For the definite Dirichlet half-line operators \(H_\pm\) of this \(q\), their essential spectra are non-isolated at \(0\), with
\[
\sigma_{\rm ess}(H_+)\cap\sigma_{\rm ess}(-H_-)=\{0\}.
\]
The shared endpoint fails both alternatives of property (P) in Behrndt–Schmitz–Teschl–Trunk’s Theorem 3.1(ii).

**Exact question and prior.** [Behrndt, IEOT 77 (2013), 299–301, printed p. 300](https://www.numerik.math.tugraz.at/~behrndt/openproblem.pdf#page=2) records the conjecture first posed in 2006: under (I) opposite eventual signs of the weight, and (II) lower semiboundedness and negative definite eigenvalues accumulating at zero, must the indefinite operator have nonreal eigenvalues accumulating to zero? [Behrndt–Schmitz–Teschl–Trunk, JDE 405 (2024), 151–178, Example 3.2](https://www.mat.univie.ac.at/~gerald/ftp/articles/PertIndSL.pdf#page=10) explicitly restates the question at a common boundary point not satisfying (P). Our example covers their bounded-\(q\) setting and genuinely meets the common-endpoint and non-(P) conditions. No assumption \(q(x)\to0\) at both ends is imposed in either stated problem; this example does not address the separate subclass with that assumption. [Karabash–Trunk (2009), Proposition 2.4 and §4](https://arxiv.org/pdf/0707.0865#page=11) use Weyl matching and inverse spectral design to obtain the opposite phenomenon (actual nonreal accumulation). [Behrndt–Katatbeh–Trunk (2009)](https://www.numerik.math.tugraz.at/~behrndt/BehrndtKatatbehTrunk09.pdf) give positive results for other potential classes. The finite insertion identity below is the classical Dirichlet double commutation, see [Gesztesy–Teschl (1996)](https://doi.org/10.1090/S0002-9939-96-03299-6); the countable, uniformly bounded construction with real-only matching is the new step. A targeted search for a prior counterexample in the common-endpoint setting did not locate one.

## 1. Inserting a sufficiently small Weyl pole while keeping uniform boundedness

Let \(Q\) be a smooth bounded real potential on \([0,\infty)\) tending to \(1\), and let \(m_Q(z)=u_z'(0)\) for the \(L^2\) solution with \(u_z(0)=1\), \(z\notin\mathbb R\). Suppose \(E\in(-1/4,1/4)\) is in the resolvent of its Dirichlet operator. Let \(\phi\) solve \(-\phi''+Q\phi=E\phi\), \(\phi(0)=0,\ \phi'(0)=1\). For \(\gamma>0\) define
\[
D(x)=1+\gamma\int_0^x\phi(t)^2\,dt,\quad h=D'/D,\quad Q_\gamma=Q-2h'.
\]
For \(x\) large, \(\phi''=(Q-E)\phi\) with \(Q-E\) positive, so there cannot be two zeros there: integrate against \(\phi\) between two putative zeros. Reverse its sign for this tail argument if necessary. Its derivative is then increasing, and must eventually be positive. Indeed if \(\phi>0\) stayed decreasing, both \(\phi\) and \(\phi'\) would tend to zero (otherwise convexity and \(Q-E\) bounded below by a positive constant give a contradiction). With \(Q-E\ge c^2>0\), \((e^{-cx}(\phi'+c\phi))'\ge0\), which would give \(\phi'+c\phi\le0\) and exponential decay. This would produce a Dirichlet eigenfunction at \(E\), contrary to the resolvent hypothesis. Thus on the tail \(r=\phi'/\phi>0\) satisfies \(r'=Q-E-r^2\), and tends to \(\kappa=\sqrt{1-E}\): for any small \(\epsilon>0\), outside \([\kappa-\epsilon,\kappa+\epsilon]\) its derivative eventually points toward that interval with a strictly positive margin, and these boundaries are inward pointing. In particular \(0<r\le2\) eventually. Since \(\phi\) grows exponentially there, l’Hôpital gives \(h\to 2\kappa\); \(h'=2rh-h^2\to0\). Hence \(Q_\gamma\to1\).

Choose \(R\) large enough that on \([R-1,\infty)\) one has \(0<r\le2\) and \(|Q|\le2\). For every \(\gamma>0\) and \(x\ge R\),
\[
0\le h(x)\le\frac{\phi(x)^2}{\int_{x-1}^x\phi(t)^2\,dt}
\le\frac{4}{1-e^{-4}}<5 .
\]
Thus \(|h'|\le4\cdot5+5^2=45\) there and \(|Q_\gamma|\le92\). This tail bound is independent of the preceding iterations. On any fixed compact interval \(Q_\gamma-Q\to0\) with all derivatives as \(\gamma\downarrow0\), directly from the formula with \(D\ge1\).

For clarity, the exact Weyl identity is
\[
m_{Q_\gamma}(z)=m_Q(z)+\frac{\gamma}{E-z}. \tag{1}
\]
Put \(a=\gamma\phi/D\), so \(a\phi=h\), and direct differentiation gives \((-d^2/dx^2+Q_\gamma)a=Ea\) (use \(h'+h^2=D''/D\)). For a solution \(u=u_z\) at \(z\notin\mathbb R\), let \(W=\phi u'-\phi'u\) and \(K=W/(E-z)\), so \(K'=\phi u\). Then \(\widetilde u=u-aK\) solves the new equation at \(z\): applying the new differential expression minus \(z\) gives
\[
-2h'u-aW+2a'K'+aK''=-2h'u+2(a\phi)'u=0.
\]
At zero, \(W(0)=-1,\ a(0)=0,\ a'(0)=\gamma\), so \(\widetilde u(0)=1\) and \(\widetilde u'(0)=m_Q(z)+\gamma/(E-z)\). It is \(L^2\): \(a\in L^2\) by integrating \(D'/D^2\), and \(\widetilde u\) differs from \(u-aI\), \(I(x)=\int_0^x\phi u\), by a scalar multiple of \(a\). The identity
\[
|u-aI|^2=|u|^2-\left(\frac{\gamma|I|^2}{D}\right)'
\]
and \(I(0)=0\) give the \(L^2\) estimate on the transformed solution, proving (1).

## 2. Countable bounded realization and the common essential endpoint

For \(n,k\ge1\), take
\[
a_n=4^{-n-2},\qquad b_n=2a_n,\qquad c_{n,k}=b_n+a_n4^{-k-1}.
\]
Let \((E_j)_{j\ge1}\) enumerate all negative \(-a_n\) and positive \(c_{n,k}\), each once. They lie in \((-1/4,1/4)\), their absolute values are all distinct, and the set of accumulation points is \(\{0\}\cup\{b_n:n\ge1\}\). Let \(S=\overline{\{\pm E_j:j\ge1\}}\), and \(r_j=\operatorname{dist}(E_j,S\setminus\{E_j\})/8>0\). The disks with centers \(\pm E_j\) and radii \(r_j\) have pairwise disjoint closures, lie in \(\{|z|<1/4\}\), and each closed disk contains exactly its center from \(S\).

Start at \(Q_0=1\). At step \(j\) insert \(E_j\) by §1, and choose its positive residue \(\gamma_j\) tiny enough to satisfy
\[
\gamma_j/r_j\le2^{-j-4},\qquad \|Q_j-Q_{j-1}\|_{C^j[0,R_j]}\le2^{-j},
\]
where \(R_j\ge j\) is chosen large enough for the tail estimate of §1 at step \(j\). Inductively the current Weyl function is \(-\sqrt{1-z}+\sum_{i<j}\gamma_i/(E_i-z)\), with the square root positive for real \(z<1\). By the scalar Weyl spectral representation for the regular Dirichlet endpoint, its spectrum has support \([1,\infty)\cup\{E_i:i<j\}\), so the new \(E_j\) is indeed a resolvent point. Every \(Q_j\) tends to \(1\) by §1; each step has \(\sup_{x\ge R_j}|Q_j(x)|\le92\), and on the remaining interval the previous sup norm increases by at most \(2^{-j}\). Thus \(\sup_j\|Q_j\|_\infty\le93\), and \(Q_j\to Q\) smoothly on compact intervals.

The Weyl formula passes to the limit without prescribing a boundary condition at infinity artificially. For any fixed nonreal \(z\), the displayed finite \(m_{Q_j}(z)\) converge. The corresponding normalized solutions \(u_{j,z}\) converge locally by ODE dependence on the potential and initial derivative, and
\[
\int_0^\infty|u_{j,z}|^2=\frac{\operatorname{Im}m_{Q_j}(z)}{\operatorname{Im}z}
\]
by Green's identity. Fatou gives square integrability of the limit; boundedness of \(Q\) implies the limit-point case, and the solution's initial value is \(1\). Hence
\[
m(z)=-\sqrt{1-z}+\sum_{j=1}^\infty\frac{\gamma_j}{E_j-z}. \tag{2}
\]
In particular the Weyl spectral measure is that of the constant potential 1 plus the indicated point masses (by Herglotz/Stieltjes inversion). The scalar measure gives the spectrum and eigenvalue support of the Dirichlet half-line operator. Its negative eigenvalues are exactly \(-a_n\), and its essential spectrum is
\[
G=[1,\infty)\cup\{0\}\cup\{b_n:n\ge1\}.
\]
Indeed all the specified atoms are isolated spectral points and simple, and the only low non-isolated points are their stated accumulation points.

Set \(q(x)=Q(|x|)\), and let \(H_\pm\) be its two definite Dirichlet half-line operators. Both are unitarily equivalent to the above realization. Thus \(\sigma_{\rm ess}(H_+)=G,\ \sigma_{\rm ess}(-H_-)=-G\), meeting at \(0\), a non-isolated point of each. In the 2024 criterion, the orienting of the two one-sided intervals with left in \(\rho(H_+)\) and right in \(\rho(-H_-)\) fails by the eigenvalues \(-a_n\) and \(a_n\). The opposite orienting fails by \(-b_n\) and \(b_n\), respectively. Therefore property (P) does not hold. Also \(T\) is bounded below because \(q\) is bounded. Its odd subspace is the Dirichlet half-line realization and its even subspace the Neumann one; these half-line realizations differ by a rank-one boundary resolvent term, hence have the same essential spectrum \(G\). Thus the negative spectrum of \(T\) is discrete, and includes the infinite sequence \(-a_n\) of its odd sector. This verifies (I) and (II) of Behrndt's 2013 problem, with \(p=1,\ r(x)=\operatorname{sgn}x\).

## 3. All nonreal parameters are regular for the indefinite operator

For \(z\notin\mathbb R\), an indefinite solution square-integrable on each half-line is a constant multiple of \(u_z(x)\) on the right and of \(u_{-z}(-x)\) on the left. Continuity of the value at zero sets the constants equal, and derivative continuity then requires \(m(z)+m(-z)=0\). In fact if \(F(z)=m(z)+m(-z)\ne0\), \(z\) belongs to the resolvent: solve the inhomogeneous equation first by the Dirichlet resolvents on the two halves, then add a single common multiple of the two normalized solutions to make the derivatives match. The multiple is the original derivative mismatch divided, up to sign, by \(F(z)\). This is a bounded correction on \(L^2\), since the definite Dirichlet resolvents map to \(H^2\) for bounded \(q\), giving bounded derivative trace at zero. The matched function is in \(H^2(\mathbb R)\), proving the claim about the full spectrum, not just point spectrum.

By (2) compare \(F(z)\) with
\[
F_0(z)=-\sqrt{1-z}-\sqrt{1+z}.
\]
For every nonreal \(z\) each square root has positive real part, and one has real part at least \(1\) because one of \(1\pm z\) has real part at least \(1\). Thus \(|F_0(z)|\ge1\). Outside the open disks of centers \(\pm E_j\) and radii \(r_j\), the combined atomic contribution has absolute value at most \(2\sum_j\gamma_j/r_j\le1/8\). The estimates also hold on the real intersection of any disk boundary, by continuation in that gap. So \(F\) has no nonreal zero outside these disks.

Inside each disk, \(F\) is meromorphic with exactly one pole, at its own real center \(p\); the pole is simple with nonzero residue because there is no reflected collision. All other terms are analytic there, with normally convergent sum by positive distance to their supports. On the boundary of the disk, \((z-p)F(z)\) differs from \((z-p)F_0(z)\) by at most \(r_j/8\), whereas the latter has absolute value at least \(r_j\). By Rouché there is exactly one zero counted with multiplicity inside. It is not \(p\), because the product is nonzero at the pole. It is real by conjugation symmetry of the disk and of \(F\). This eliminates all nonreal zeros and proves \(\sigma(A)\subset\mathbb R\).