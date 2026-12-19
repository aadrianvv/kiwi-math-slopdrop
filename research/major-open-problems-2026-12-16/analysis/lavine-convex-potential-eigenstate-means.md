# Lavine’s convex-potential eigenstate means: eventual decrease and a sharp regularity boundary

For the Dirichlet operator \(H_V=-d^2/dx^2+V\) on \((0,1)\), let \(u_n\) be a real \(L^2\)-normalized eigenfunction of the \(n\)-th eigenvalue in increasing order and set \(m_n(V)=\int_0^1 V u_n^2\,dx\). In [Oberwolfach Report 06/2009, §10(2), pp. 423–424](https://publications.mfo.de/bitstream/handle/mfo/3107/OWR_2009_06.pdf#page=70), Richard Lavine asks whether these means are increasing for convex \(V\) on a bounded convex domain with Dirichlet boundary conditions, explicitly including one dimension. No upper bound, scale or endpoint condition on the potential is imposed. The answer is **no**, even for symmetric strictly convex nonnegative quadratics. In fact:
 
1. For \(V=s(x-\tfrac12)^2\), \(m_n(V)\) is strictly eventually increasing for \(0<s\le180\) and strictly eventually decreasing for \(s>180\).
2. For all real \(V\in W^{3,1}(0,1)\), the eventual sign, when nonzero, of \(m_{n+1}-m_n\) is the sign of
\[
V'(1)-V'(0)-2\left(\int_0^1 V^2-\left(\int_0^1 V\right)^2\right).
\]
3. For each \(0<\alpha<1\), there is a symmetric, nonnegative, strictly convex \(C^{2,\alpha}\) potential (of arbitrarily small \(C^{2,\alpha}\) norm) for which \(m_n(V)\) has infinitely many strict increases and decreases, even though the displayed expression is positive.

The result concerns high modes, not a purported reversal of Lavine’s separate first-two-states suggestion in his [1994 fundamental-gap paper](https://doi.org/10.2307/2160281). Nothing about the noncritical sign test asserts a universal sign when the displayed expression vanishes. The critical quadratic is treated separately.

**Prior scope.** High-frequency Dirichlet expansions are classical: [Vinokurov–Sadovnichii (2000)](https://www.mathnet.ru/eng/im295) give all-order expansions for eigenvalues and normalized eigenfunctions for summable potentials, [Coşkun (2006), Theorem 2](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-36/issue-3/Asymptotic-Approximations-of-Eigenvalues-and-Eigenfunctions-for-Regular-Sturm-Liouville-Problems/10.1216/rmjm/1181069433.pdf#page=5) gives a Fourier-coefficient form, and [Habermann (2025), Proposition 2.2](https://link.springer.com/article/10.1007/s00365-025-09711-w#Sec3) records uniform normalized free-mode approximations. The latter already gives the basic squared-mode shape \(u_n^2=1-\cos(2\pi nx)+O(n^{-1})\), insufficient by itself for the signs here. The claim is the application and the adjacent-sign/regularity conclusions, not priority for the asymptotic machinery. A targeted search for the specific 2009 monotonicity question and its combination with Sturm–Liouville perturbation asymptotics yielded no matching answer.

## 1. Uniform complex perturbation and a Fourier-sensitive mean formula

Write \(\kappa=\pi n\); an overbar means integration on \((0,1)\), and let \(C_n(q)=\int_0^1 q(x)\cos(2\kappa x)\,dx\). Suppose \(V\) is Lipschitz and \(V'\) is of bounded variation. For complex \(|z|\le R\) with \(R>2\), put \(q=zV\). On a fixed circle of radius \(B>R\|V\|_\infty\) around \(\kappa^2\) and for \(n\) large, the product of \(\|q\|_\infty\) and the free resolvent norm is strictly below 1. The Riesz projection stays rank one, as seen along \(u\mapsto uq\) from \(u=0\) to \(1\), and gives a single simple holomorphic \(\lambda_n(z)\) within the circle. For real \(z\), the min–max bound \(|\lambda_n(z)-\kappa^2|\le\|q\|_\infty\) identifies it with the \(n\)-th eigenvalue. The square root \(k=\sqrt{\lambda_n(z)}\) taken near \(\kappa\) is holomorphic, and \(k-\kappa=O(\kappa^{-1})\), uniformly on the complex disk. All subsequent \(O\)-bounds in this section are uniform on that disk. 

Use the branch \(p=(k^2-q)^{1/2}\) near \(k\). The modified Prüfer parametrization \(y=r\sin\theta,\ y'/p=r\cos\theta\), initialized at \(\theta(0)=0,\ r(0)=1\), satisfies
\[
\theta'=p+\frac{p'}{2p}\sin(2\theta),\qquad \frac{r'}r=-\frac{p'}p\cos^2\theta.
\]
Indeed substituting these equations differentiates the defining relations and gives \(y''=-p^2y\); they are well-defined over the complex numbers, with locally absolutely continuous solutions. On the bootstrap interval \(|\theta-kx|\le1\), the imaginary part of \(kx\) stays bounded, and \(p-k=O(k^{-1}),\ p'/p=O(k^{-2})\) imply \(\theta-kx=O(k^{-1})\). Thus the interval extends to 1. Since \(r\) is a nonzero exponential and this solution has \(y'(0)=p(0)\ne0\), the Dirichlet condition gives \(\sin\theta(1)=0\), hence \(\theta(1)=\kappa\).

Write \(Q(x)=\int_0^xq\). Uniformly in \(x\), the oscillatory integrals \(\int_0^x q'(u)\sin(2ku)\,du\) are \(O(k^{-1})\), by Stieltjes integration by parts and the bounded imaginary part of \(k\). This estimate and the bootstrap improve the phase to
\[
\theta(x)=kx-\frac{Q(x)}{2k}+O(k^{-3}).
\]
Taylor expansion now gives
\[
\int q'\sin(2\theta)
=\int q'\sin(2kx)-k^{-1}\int q'Q\cos(2kx)+O(k^{-2})
=\int q'\sin(2\kappa x)+O(k^{-2}).
\]
For the last equality, \(q'Q\) and \(xq'\) are BV, so their cosine integrals are \(O(k^{-1})\), also for frequency \(\kappa\). The term \(2(k-\kappa)xq'\cos(2\kappa x)\) arising from replacing \(k\) by \(\kappa\) thus contributes only \(O(k^{-2})\). Exact integration by parts gives \(\int q'\sin(2\kappa x)=-2\kappa C_n(q)\) and \(C_n(q)=O(k^{-2})\). Using
\[
p=k-\frac{q}{2k}-\frac{q^2}{8k^3}+O(k^{-5}),\qquad p'/p=-q'/(2k^2)+O(k^{-4}),
\]
the endpoint angle yields
\[
\kappa=k-\frac{\bar q}{2k}-\frac{\overline{q^2}}{8k^3}+\frac{\kappa C_n(q)}{2k^2}+O(k^{-4}).
\]
In particular \(k-\kappa=\bar q/(2k)+O(k^{-3})\). Subtracting \((k-\kappa)^2\) from \(2k(k-\kappa)\) and using \(\kappa/k=1+O(k^{-2})\) gives
\[
\lambda_n(z)=\kappa^2+\bar q-C_n(q)+\frac{\overline{q^2}-\bar q^2}{4\kappa^2}+O(\kappa^{-3}). \tag{1}
\]
This is a holomorphic remainder with a uniform complex bound, since the four written terms are holomorphic functions of \(z\). Cauchy’s estimate differentiates the remainder at \(z=1\) at the same order. For real \(z\), Hellmann–Feynman identifies the derivative with the normalized expectation of \(V\). Consequently
\[
m_n(V)=\bar V-C_n(V)+\frac{\operatorname{Var}V}{2\kappa^2}+O(\kappa^{-3}),\qquad
\operatorname{Var}V=\overline{V^2}-\bar V^2. \tag{2}
\]

If \(V\in W^{3,1}\), the remainders in (1) and (2) improve to \(O(\kappa^{-4})\). Here are the needed gains. For \(F=q'Q\) or \(xq'\), two integrations by parts give \(\int F\cos(2kx)=O(k^{-2})\), since \(F''\in L^1\), \(\sin(2k)=O(k^{-1})\), and both first-derivative traces are bounded. The same applies with \(\kappa\). In the oscillatory-integral Taylor expansions retain the second-order sine terms \(-q'Q^2\sin(2kx)/(2k^2)\) and \(-2(k-\kappa)^2 x^2q'\sin(2\kappa x)\); their integrals are \(O(k^{-3})\) by BV. The uniform \(O(k^{-3})\) phase remainder itself costs only \(O(k^{-3})\) in the integral. Thus \(\int q'(\sin(2\theta)-\sin(2\kappa x))=O(k^{-3})\). Finally the next term of \(p'/p\), namely \(-q'q/(2k^4)\), contributes only \(O(k^{-5})\), by BV integration by parts and the bootstrap \(\theta-kx=O(k^{-1})\); the remaining terms cost \(O(k^{-6})\). Hence the angle formula has \(O(k^{-5})\) error and the asserted gains follow.

## 2. Adjacent signs and the regularity boundary

For \(V\in W^{3,1}\), two integrations by parts show
\[
C_n(V)=\frac{V'(1)-V'(0)-\int V''\cos(2\kappa x)}{4\kappa^2}.
\]
The remaining integral is \(o(\kappa^{-1})\), by integration by parts against \(\sin(2\kappa x)/(2\kappa)\) and the Riemann–Lebesgue lemma for \(V'''\). Therefore (2) has constant coefficient \((2\operatorname{Var}V-V'(1)+V'(0))/4\) at \(\kappa^{-2}\) and remainder \(o(\kappa^{-3})\). Subtracting adjacent indices establishes assertion 2. In particular for \(V=s(x-\tfrac12)^2\), the coefficient is \(s^2/360-s/2\), giving the two strict regimes away from \(180\). The example \(s=200\) disproves the literal question; all sufficiently high pairs violate it.

For the \(C^{2,\alpha}\) example, fix \(N_j=4^j\), choose \(d_0>0\) and sufficiently small \(\epsilon>0\), and prescribe
\[
V''(x)=d_0+\epsilon\sum_{j=1}^\infty N_j^{-\alpha}\cos(2\pi N_jx),\qquad V(\tfrac12)=V'(\tfrac12)=0 .
\]
This is strictly positive and symmetric. For arguments a distance \(h\) apart, the \(N_j\le1/h\) terms contribute \(O(h\sum N_j^{1-\alpha})=O(h^\alpha)\), and the rest \(O(\sum N_j^{-\alpha})=O(h^\alpha)\). Integration gives the required regularity, symmetry and positivity. Multiplying by any sufficiently small positive constant gives arbitrarily small norm and makes \(V'(1)-V'(0)>2\operatorname{Var}V\). Relabel the rescaled parameters. The twice-integrated coefficient identity also holds for \(C^2\) potentials. By exact cosine orthogonality the integral of \(V''\cos(2\kappa x)\) is \(\epsilon N_j^{-\alpha}/2\) for \(n=N_j\), and is zero for \(n=N_j\pm1\). In (2) this gives a positive spike \(\epsilon N_j^{-\alpha}/(8\pi^2N_j^2)\) at \(N_j\), dominating both the adjacent differences of the constant coefficient and the \(O(N_j^{-3})\) errors. Thus all sufficiently high \(N_j\) are strict local maxima in the sequence. In contrast \(C^{2,1}\subset W^{3,1}\), so the noncritical smooth sign rule holds at the Lipschitz endpoint.

## 3. Critical quadratic

For completeness the sign at \(s=180\) requires a genuinely smaller remainder than in §1. Let \(q=zU\), \(U=(x-\tfrac12)^2\), with \(z\) in a fixed complex disk of radius greater than \(181\); use the same eigenvalue branch. For \(\omega_\pm=\pm 2ik\), form
\[
S_\pm=\frac{\omega_\pm}{2}+\sum_{j=1}^6 s_j\,\omega_\pm^{-j},\quad
s_1=q,\qquad
s_{j+1}=-s_j'-\sum_{\substack{a+b=j\\a,b\ge1}}s_as_b .
\]
The exponential \(Y_\pm=\exp(\int_0^xS_\pm)\) and its inverse are uniformly bounded. Recursion gives \(Y_\pm''+(k^2-q)Y_\pm=O(k^{-6})\). The exact solutions with the same initial value and slope differ from these approximate solutions by \(O(k^{-7})\) uniformly: the difference satisfies the free zero-data Volterra equation with forcing \(q\) times the difference plus the residual and with kernel \(\sin(k(x-t))/k=O(k^{-1})\). The difference of the two exact solutions is a nonzero solution vanishing at 0 (their initial slopes differ by \(2ik+O(k^{-1})\)); thus it vanishes at 1 for the chosen \(k\). The ratio \(Y_+(1)/Y_-(1)\) is \(1+O(k^{-7})\). Its exponential argument \(\int(S_+-S_-)\) is \(2i\kappa+O(k^{-1})\); taking its logarithm on this branch gives \(2i\kappa+O(k^{-7})\).

Set \(I_j=\int_0^1 s_j\). As the even terms cancel, the resulting quantization and its inversion are
\[
\begin{aligned}
\kappa &= k-\frac{I_1}{2k}+\frac{I_3}{8k^3}-\frac{I_5}{32k^5}+O(k^{-7}),\\
\lambda_n(z)&=\kappa^2+I_1-\frac{I_1^2+I_3}{4\kappa^2}
+\frac{I_1^3/4+3I_1I_3/8+I_5/16}{\kappa^4}+O(\kappa^{-6}). \tag{3}
\end{aligned}
\]
For the inversion, inserting \(k=\kappa+a/\kappa+b/\kappa^3+c/\kappa^5\) gives \(a=I_1/2,\ b=-a^2-I_3/8,\ c=a(a^2-b)+3aI_3/8+I_5/32\). Squaring gives (3); the trial \(k\) differs from the exact \(k\) by \(O(\kappa^{-7})\), since the derivative of the finite quantization function is \(1+O(\kappa^{-2})\) uniformly in their common \(O(\kappa^{-1})\) neighborhood.

The recurrence gives \(s_3=q''-q^2\) and \(s_5=q''''-5(q')^2-6q q''+2q^3\). Direct integration for \(zU\) gives \(I_1=z/12,\ I_3=2z-z^2/80,\ I_5=-8z^2/3+z^3/224\). Again Cauchy’s estimate applies to the holomorphic remainder, now at \(z=s\) in an interior disk (enlarge the bounded disk for other \(s\) if needed), and the \(V=sU\) expectation is \(s\lambda_n'(s)\). Thus
\[
m_n(sU)=\frac{s}{12}+\frac{s^2/360-s/2}{\kappa^2}
+\frac{s^3/10080-5s^2/24}{\kappa^4}+O_s(\kappa^{-6}).
\]
At \(s=180\) the quadratic-order coefficient is zero and the fourth-order coefficient is \(-4s^2/21<0\). Its strictly positive adjacent difference is of order \(n^{-5}\), dominating the \(O(n^{-6})\) remainder and proving the remaining claim.