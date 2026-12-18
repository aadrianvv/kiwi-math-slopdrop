# Sharp local integrability from \(p\)-ellipticity, and the exact sector obstruction

December 18, 2026. [Maz’ya 2018, Problem 25](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=16) asked whether the De Giorgi–Nash phenomenon survives for complex coefficients in dimensions three and four. The basic negative answer is **prior**, by [Frehse 2008](https://doi.org/10.1007/s00526-007-0131-8); compare his [Oberwolfach report, p. 2060](https://publications.mfo.de/bitstream/handle/mfo/3021/OWR_2007_35.pdf?isAllowed=y&sequence=1#page=26), and [Hofmann–Mayboroda–McIntosh 2011, §2.2 and (9.8)](https://smf.emath.fr/system/files/2017-08/ens_ann-sc_44_723-800.pdf). The quantitative question here is the full sharpness of the local higher-integrability range with a prescribed \(p\)-ellipticity parameter, or equivalently the sharp numerical-sector threshold in the complex-symmetric class. The upper-integrability implications are classical [Cialdea–Maz’ya dissipativity](https://arxiv.org/pdf/math/0412225), [Dindoš–Pipher, Theorem 1.1](https://arxiv.org/pdf/1612.01568#page=3), and [Carbonaro–Dragičević, Proposition 5.18](https://arxiv.org/pdf/1611.00653#page=31); the new point is the matching explicit obstruction throughout the range. Dindoš–Pipher following Theorem 1.1 cite the sharpness at the ordinary ellipticity baseline, not at prescribed \(p>2\). Targeted checks of these sources and for the angular cross construction found no matching quantitative example.

Let \(n\ge3\), \(d=n-2\), and let \(Lu=-\operatorname{div}(A\nabla u)\) on a domain, with bounded measurable complex coefficients satisfying the usual strictly positive uniform ellipticity on complex vectors. All solutions below are local weak \(W^{1,2}\) solutions. Set \(s_n=n/(n-2)\).

**1. Prescribed strict \(p\)-ellipticity.** For each fixed \(2<p<\infty\), under \(\Delta_p(A)>0\) every solution is locally in \(L^{s_n p}\). For every \(q>s_n p\) there is already a complex-symmetric coefficient field, smooth away from the origin, with \(\Delta_p(A)>0\) and a finite-energy solution not in \(L^q\) near the origin. Thus the exact largest exponent guaranteed over this whole class is \(s_n p\). The particular operator can admit a larger exponent; the example is permitted to depend on \(q\).

**2. Sector alone in the symmetric class.** Assume \(A^T=A\) and that for complex \(\xi\) its numerical range obeys \(|\operatorname{Im}\langle A\xi,\xi\rangle|\le \tan\theta\,\operatorname{Re}\langle A\xi,\xi\rangle\) for a fixed \(0<\theta<\pi/2\). The sharp supremum of universally guaranteed local integrability exponents is
\[
 Q(n,\theta)=\frac n{n-2}\csc^2(\theta/2).
\]
Every \(q<Q\) is guaranteed; every \(q>Q\) fails in the explicit class above, even with the sector inequality strictly inside the specified angle. No assertion at \(q=Q\) for the closed-sector assumption is made. In particular arbitrarily narrow sectors do not give the boundedness conclusion of De Giorgi–Nash. The ellipticity ratios in the examples may grow; there is no contradiction with perturbation results at fixed ellipticity constants.

**3. Without transpose symmetry.** Even sector angle zero, i.e. a uniformly positive Hermitian coefficient field, yields no universal improvement over the ordinary Sobolev exponent \(2s_n\). For every \(q>2s_n\) the same construction with a skew imaginary cross term gives a Hermitian counterexample.

## 1. The positive bound and the exact angle parameter

Use \(\Delta_p\) in the standard sense, defined by strict uniform positivity of \(\operatorname{Re}\langle A\xi,\xi+(1-2/p)\bar\xi\rangle\) for complex unit \(\xi\). If \(\Delta_p(A)>0\), it remains positive at some \(p'>p\), by the boundedness of \(A\) and norm continuity of the real-linear test. Dindoš–Pipher Theorem 1.1 with no drift yields local \(L^{s_n p}\) (strictly inside their allowed upper endpoint). This proves the positive assertion of part 1 for arbitrary complex coefficients.

For \(A=B+iC\) complex symmetric, with \(B,C\) real symmetric, the sector condition says \(\|B^{-1/2}CB^{-1/2}\|\le\delta:=\tan\theta\). The strict algebraic condition at exponent \(p\ge2\) is \(\delta(p-2)<2\sqrt{p-1}\) (sufficient using the given sector bound, exact when the bound is the actual essential supremum). Its limiting value is \(p_\theta=2/(1-\cos\theta)=\csc^2(\theta/2)\). For a short direct proof of the positive implication, write \(\nabla u=e^{i\phi}(X+iY)\) where \(\phi=\arg u\), \(X=\nabla|u|\), and \(Y\) is real. In the weak equation test with \(\chi^2 u w_M\), where \(\chi\) is a smooth compactly supported cutoff and \(w_M=\min(|u|,M)^{p-2}\). This is a legitimate compactly supported \(W^{1,2}\) test for fixed \(M\). Where \(|u|>0\), the main quadratic expression divided by \(w_M\) is
\[
 t\,X^TBX+Y^TBY-(t-1)\,X^TCY,
 \qquad t=p-1\ \text{below the cutoff},\quad t=1\ \text{above it}.
\]
At the cutoff value the same bound follows from the almost everywhere Sobolev chain rule; on the zero set the gradient can be assigned zero. Since \(\delta(t-1)<2\sqrt t\) uniformly over \(1\le t\le p-1\), the expression controls \(X^TBX+Y^TBY\). Absorbing the cutoff cross term gives
\[
 \int \chi^2 w_M|\nabla u|^2\le C\int w_M|u|^2|\nabla\chi|^2.
\]
Apply Sobolev to \(\chi|u|w_M^{1/2}\); its radial derivative factor is bounded by \((p/2)w_M^{1/2}\). If \(u\) is locally \(L^p\), send \(M\to\infty\) by monotone convergence and get local \(L^{s_n p}\) on smaller balls. From \(p=2\) finitely many steps on nested balls, selecting the last \(p<p_\theta\), give all \(q<s_n p_\theta\). The same quadratic expression, after rescaling \(X\) and \(Y\), is exactly strict \(p\)-ellipticity in the symmetric case.

## 2. One explicit homogeneous family

Write \(e=x/|x|\), \(r=|x|\), and let \(J(x_1,x_2,\ldots)=(-x_2,x_1,0,\ldots)\) be a single real planar rotation generator. On the sphere \(V(e)=Je\) is a divergence-free tangent field with \(|V|\le1\). For integer \(m\ge1\) define \(Y(e)=(e_1+i e_2)^m\). It is a spherical harmonic with eigenvalue \(\lambda_m=m(m+d)\), and \(V\cdot\nabla_S Y=i mY\). Consider, with \(a>0,c\in\mathbb R\) and \(\epsilon\in\{1,-1\}\),
\[
 \begin{split}
 B &= e\otimes e+a(I-e\otimes e),\\
 A_\epsilon &= B+ic(e\otimes V+\epsilon V\otimes e),\\
 u(x)&=r^{-\eta}Y(e), \qquad 0<\eta<d/2.
 \end{split}\tag{1}
\]
Define the coefficient at the origin arbitrarily, e.g. \(I\). If \(\epsilon=1\), \(A_\epsilon\) is complex symmetric, \(\operatorname{Re}\langle A_\epsilon\xi,\xi\rangle=\langle B\xi,\xi\rangle\), and its sector tangent is at most \(|c|/\sqrt a\): the operator norm of the normalized symmetric cross term is \(|c||V|/\sqrt a\). If \(\epsilon=-1\), the matrix is Hermitian; the same normalized calculation for the skew cross term shows it is uniformly positive as long as \(|c|/\sqrt a<1\). Both remain bounded.

For an arbitrary radial factor \(f(r)\), the radial flux of \(fY\) in (1) is \((f'-cm f/r)Y\); the tangent flux is \(a f\nabla_S Y/r+i c\epsilon f' VY\). Taking divergence, using \(\operatorname{div}_S V=0\), shows
\[
 \operatorname{div}(A_\epsilon\nabla(r^\gamma Y))
 =r^{\gamma-2}Y\,[\gamma(\gamma+d)-cm((1+\epsilon)\gamma+d)-a\lambda_m].
\]
Choose
\[
 a=\frac{\eta(d-\eta)}{\lambda_m},\qquad
 c=-\frac{2\eta(d-\eta)}{m[d-(1+\epsilon)\eta]}.
 \tag{2}
\]
Then \(\gamma=-\eta\) annihilates the bracket, and
\[
 \frac{|c|}{\sqrt{a}}=
 \frac{2\sqrt{\eta(d-\eta)}}{d-(1+\epsilon)\eta}
       \sqrt{1+\frac{d}{m}}.\tag{3}
\]
The solution has \(|\nabla u|\le C_m r^{-\eta-1}\) and is \(W^{1,2}\) near zero since \(2\eta<d\). Integration by parts outside a ball of radius \(\varepsilon\) gives no source at the origin: the boundary term against a bounded smooth test is \(O(\varepsilon^{d-\eta})\to0\). Thus the solution is truly weak across the pole. Since \(|Y|\) is positive on some open angular patch, \(u\notin L^q\) near the origin when \(\eta q\ge n\).

For \(\epsilon=1\), the first factor on the right in (3) is strictly increasing in \(0<\eta<d/2\). It equals \(\tan\theta\) at \(\eta=d/p_\theta\), since \(2\sqrt{\eta(d-\eta)}/(d-2\eta)=2\sqrt{p_\theta-1}/(p_\theta-2)\). Given \(q>s_n p_\theta\), select \(n/q<\eta<d/p_\theta\), then take \(m\) large enough that (3) is strictly below \(\tan\theta\). This gives part 2 and, by choosing \(p_\theta=p\) and using strictness, part 1. For \(\epsilon=-1\), the first factor is strictly less than one for each \(\eta<d/2\). Given \(q>2s_n\), select \(n/q<\eta<d/2\) and again take large \(m\), making (3) strictly below one. This proves part 3. The coefficients are explicitly smooth on the punctured space; none of the bad behavior comes from a boundary condition or a nonzero source.

In contrast to the old diagonal radial ansatz, it is the radial–tangential rotation cross term that supplies the negative homogeneity here. The high angular harmonics make \(\lambda_m/m^2\to1\), which is what matches the algebraic \(p\)-ellipticity angle rather than merely producing a single bad phase.