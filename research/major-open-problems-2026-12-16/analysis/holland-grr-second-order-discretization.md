# The sharp second-order discretization bias for the Holland/GRR extremum

Research manuscript, 18 December 2026. This is **not** a new proof claim for the existence or value of the Holland limit.

Write \(N=n+1\), and let \(M_n\) be the maximum squared \(L^2\)-norm (normalized circle measure) of a mean-one nonnegative trigonometric polynomial of degree at most \(n\). Let \(C=0.686981293\ldots\) be the classical Garsia–Rodemich–Rumsey (GRR) constant, in the normalization below. Then
\[
 M_{N-1}=NC+\frac{\beta}{N}+o(N^{-1}),\qquad
 \beta=\frac16\max_{f\in\mathcal M}
     \left\{\|(f*\widetilde f)'\|_{2,\mathbb R}^{\,2}
                   -C\|f'\|_{2,(-1/2,1/2)}^{\,2}\right\}>0.
\tag{1}
\]
Here \(\widetilde f(x)=f(-x)\), \(I=[-1/2,1/2]\), and \(\mathcal M\) is the set of nonnegative even decreasing (on the right half of \(I\)) \(L^2\)-unit functions supported on \(I\) attaining \(C=\|f*\widetilde f\|_2^2\). This set is nonempty compact in \(L^2\), and every member has a \(C^1\) representative on the closed interval from the interior. Equivalently the expression being maximized, including its factor \(1/6\), is
\[
                 -\frac C3\,f(1/2) f'(1/2^-).
\tag{2}
\]
No uniqueness assumption on the continuum maximizer or nondegeneracy assumption on an Euler–Lagrange Hessian is needed. A uniform nonasymptotic bound is \(NC\le M_{N-1}\le NC+3/(2N)\). The coefficient-square normalization in the literal [Hayman–Lingham Problem 4.26](https://arxiv.org/abs/1809.07200) is \(2M_n-1\), and so has the corresponding bias \(2\beta/N\) after subtracting \(2NC-1\).

**Prior.** [Garsia–Rodemich–Rumsey, *On some extremal positive definite functions* (1969)](https://doi.org/10.1512/iumj.1969.18.18060) and [Brown–Goldstein–McDonald, *A sequence of extremal problems for trigonometric polynomials* (1988)](https://doi.org/10.1016/0022-247X(88)90330-7) already identify the first-order limit. Brown et al. give \(NC\le M_{N-1}<NC+1\) in Theorem 2 and its corollary, and their Theorem 1 and Lemma 1 give a symmetric unimodal spectral factor and a decreasing autocorrelation. Their proof uses linear interpolation of the same autocorrelation samples, with a Riemann sum error estimate. We credit these inputs explicitly. The result here is the positive exact second-order asymptotic (1), not the old limit, not a new rearrangement theorem and not an exact formula for finite \(M_n\). Focused searches did not locate this bias expansion; that is not a priority certificate.

## 1. Discrete inputs and a sharp interpolation identity

Fejér–Riesz factorization gives
\[
 M_{N-1}=\max_{\sum_{j=0}^{N-1}|a_j|^2=1}\sum_{k\in\mathbb Z}|r_k(a)|^2,\qquad
 r_k(a)=\sum_{j\in\mathbb Z} a_{j+k}\overline a_j ,
\]
where \(a_j=0\) off \(\{0,\ldots,N-1\}\). By Brown et al. we may take an optimizing \(a\) real nonnegative and symmetric unimodal, so \(r_k\) is nonnegative, even and decreasing for \(k\ge0\). This \(a\) maximizes over the whole real unit sphere (not just the positive orthant). Its Euler equation is \(r*a=M_{N-1}a\) on the \(N\) sites, by differentiation of the quartic form. Since \(r_k\le r_0=1\) and \(\sum_j a_j\le\sqrt N\),
\[
 a_{\max}\le \sqrt N/M_{N-1}\le3/(2\sqrt N).
\tag{3}
\]
The last bound follows from the constant-vector trial, which gives \(M_{N-1}\ge(2N^2+1)/(3N)\).

Put \(f_N=\sqrt N\,a_j\) on the \(j\)-th cell of the equal \(N\)-partition of \(I\), and zero outside. Set \(\mathcal E(f)=\|f*\widetilde f\|_2^2\). More generally for any such step function \(g\) of norm one with coefficient vector \(a(g)\), its continuum autocorrelation linearly interpolates \(r_k(a(g))\) at \(k/N\). Squaring and integrating each interpolating segment gives the exact identity
\[
 \frac1N\sum_k r_k(a(g))^2
       =\mathcal E(g)+\frac{\|(g*\widetilde g)'\|_2^2}{6N^2}.
\tag{4}
\]
Indeed the trapezoid sum over all intervals exceeds the integral by \(\sum_k(r_{k+1}-r_k)^2/(6N)\), and the derivative squared integrates to \(N\sum_k(r_{k+1}-r_k)^2\).

For the maximizing \(f_N\), (3) and unimodality bound its extended total variation by \(3\). In discrete coordinates, \(\TV(a)=2a_{\max}\), so \(|r_{k+1}-r_k|\le2a_{\max}^2\le9/(2N)\), and monotonicity gives \(\sum_k|r_{k+1}-r_k|=2\). Thus the final term in (4) is at most \(3/(2N^2)\). This immediately gives the nonasymptotic upper bound once \(\sup \mathcal E=C\) is identified; the lower bound cited above is Brown et al.

## 2. Continuum maximizers and derivative compactness

For \(L^2\)-unit \(f\) supported on \(I\), its autocorrelation is a continuous positive definite function supported on \([-1,1]\), with \(r_f(0)=1\); hence \(\mathcal E(f)\le C\) by the GRR definition. Equality is attained for some even decreasing \(f\). To see this without a continuum spectral factorization theorem, take the maximizing step \(f_N\) above: it is uniformly bounded, monotonically decreasing on the right half, and even. Helly selection gives a subsequence converging in \(L^2\) by dominated convergence. Its limit has norm one, stays even decreasing, and attains \(C\) by (4), the derivative bound and the known limit \(M_{N-1}/N\to C\). Continuity of \(\mathcal E\) here follows from Young's inequality on the fixed support.

Replacing a real function by its absolute value only increases autocorrelation magnitude pointwise, so each \(f\in\mathcal M\) is also a global maximizer on the real \(L^2\)-unit sphere. Its Euler equation on \(I\) is
\[
 T f=C f,\qquad T h=(h*\widetilde h)*h.
\tag{5}
\]
Indeed the derivative of \(\mathcal E\) at \(h\) in direction \(v\) is \(4\langle T h,v\rangle\). As \(\|r_f\|_\infty\le1\) and \(\|f\|_1\le1\), (5) shows \(\|f\|_\infty\le C^{-1}\le3/2\). This bound and monotonicity give compactness of \(\mathcal M\) in \(L^2\) by the same subsequence argument, and variation at most \(3\) after extension by zero. In particular, writing \(Df\) for the distributional derivative of this extension, \(r_f'=Df*\widetilde f\) lies in \(L^2\); also \((Tf)'=r_f*Df\) is continuous, since \(r_f\) is uniformly continuous and \(Df\) a finite measure. Equation (5) gives the asserted \(C^1\) representative on the closed interval, with derivatives at the endpoints taken from within \(I\).

We will repeatedly use the following elementary stability of derivatives: if \(h_N\to f\) in \(L^2\), with support in \(I\) and uniformly bounded variation after extension by zero, then
\[
 r_{h_N}'\to r_f',\qquad (T h_N)'\to(T f)'\quad\hbox{in }L^2(\mathbb R).
\tag{6}
\]
For the first convergence, split \(Dh_N*\widetilde h_N-Df*\widetilde f\) by first subtracting \(Dh_N*\widetilde f\) and put the derivative in the remaining term on \(\widetilde f\). Both terms tend to zero by the measure form of Young's inequality. For the second, split \(r_{h_N}*Dh_N-r_f*Df\) in the same way, putting the derivative of the second term on \(r_f\), and use \(L^2\)-continuity of autocorrelations and \(L^1\)-convergence of the original functions. In particular the expression maximized in (1) is continuous on \(\mathcal M\), using (5) to identify \(f'\) with \((Tf)'/C\) on \(I\). Its maximum exists.

## 3. Two-sided sharp second order

Let \(P_N\) be the orthogonal projection onto functions constant on the equal cells of \(I\). For \(f\in\mathcal M\), let \(w_N=f-P_N f\). Then \(Nw_N\) is bounded and weakly converges to zero in \(L^2(I)\), since it is orthogonal to the step space and \(P_N\) converges strongly to the identity. The standard cell average estimate gives
\[
 N^2\|w_N\|_2^2\longrightarrow \frac1{12}\int_I |f'|^2.
\tag{7}
\]
For this \(C^1\) representative, Taylor expansion with uniform derivative error on each cell replaces it by its affine tangent at the cell midpoint, where the variance is exactly the cell-length cubed times \(|f'|^2/12\).

Here is the Taylor estimate needed for both comparisons. Whenever \(h_N\to f\) in \(L^2(I)\),
\[
 \mathcal E(h_N\pm w_N)
       =\mathcal E(h_N)\pm4\langle T h_N,w_N\rangle+o(N^{-2}).
\tag{8}
\]
Convolution with the fixed \(f\), from \(L^2(I)\) into \(L^2(I-I)\), is Hilbert–Schmidt (its kernel is a translate of \(f\)); hence \(\|f*\widetilde w_N\|_2=o(1/N)\) by weak convergence of \(Nw_N\). Young's inequality gives the same estimate with \(h_N\) replacing \(f\). The cross autocorrelation \(h_N*\widetilde w_N+w_N*\widetilde h_N\) therefore has \(L^2\)-norm \(o(1/N)\), and \(\|w_N*\widetilde w_N\|_2=O(N^{-2})\). The only remaining quadratic term paired with \(r_{h_N}\) is \(\langle r_{h_N},r_{w_N}\rangle=\|h_N*\widetilde w_N\|_2^2=o(N^{-2})\), by the Fourier identity or Fubini. This proves (8).

**Lower bound on the bias.** Fix \(f\in\mathcal M\). In (8) take \(h_N=f\) and the minus sign. Since \(\langle f,w_N\rangle=\|w_N\|_2^2\) and \(\|P_Nf\|_2^2=1-\|w_N\|_2^2\), the normalized step \(g_N=P_N f/\|P_N f\|_2\) satisfies
\[
 \mathcal E(g_N)=C-2C\|w_N\|_2^2+o(N^{-2}).
\tag{9}
\]
It converges to \(f\) in \(L^2\), with uniformly bounded variation (equal-cell averaging preserves even unimodality here). Applying (4), (6), (7) to this feasible discrete vector gives
\[
 \liminf_N N^2\big(M_{N-1}/N-C\big)
       \ge \big(\|r_f'\|_2^2-C\|f'\|_{2,I}^2\big)/6 .
\]

**Upper bound on the bias.** Take a subsequence attaining the limsup and then its further subsequence with the maximizing step factors \(f_N\to f\in\mathcal M\) in \(L^2\). Use the \(w_N\) from this limiting \(f\). It is orthogonal to \(f_N\), and by (6) and the cell Poincaré inequality,
\[
 \big\|(1-P_N)(T f_N-T f)\big\|_{2,I}
    \le O(N^{-1})\,\|(T f_N)'-(T f)'\|_{2,I}=o(1/N).
\]
Therefore \(\langle T f_N,w_N\rangle=C\|w_N\|_2^2+o(N^{-2})\). Apply (8) with the plus sign to \(f_N+w_N\) and normalize by its norm \(\sqrt{1+\|w_N\|_2^2}\). This is a feasible continuous competitor, so, using \(\mathcal E(f_N)\to C\),
\[
 C\ \ge\ \mathcal E\!\left(\frac{f_N+w_N}{\|f_N+w_N\|_2}\right)
       =\mathcal E(f_N)+2C\|w_N\|_2^2+o(N^{-2}).
\]
Now (4), (6) and (7) give the matching limsup bound by the displayed coefficient at this \(f\). Maximizing the lower over \(\mathcal M\) proves (1).

**Boundary formula and positivity.** Put \(b=f(1/2)=f(-1/2)\). The extended derivative is
\(Df=f'\mathbf1_I\,dx+b(\delta_{-1/2}-\delta_{1/2})\).
Since \(r_f'=Df*\widetilde f\) and \((Tf)'=r_f*Df\), Fubini gives
\[
 \|r_f'\|_2^2=\int (Tf)'\,d(Df)
     =C\|f'\|_{2,I}^2-2Cb\,f'(1/2^-).
\]
This gives (2). Also \(f\) is positive everywhere on \(I\): it is positive on some centered subinterval by nonnegative unimodality and its nonzero norm, and \(Tf=f*\widetilde f*f\) is then positive on the tripled open interval; iterate (5) and use continuity, including positivity at the two endpoints by the convolution formula. The even decreasing autocorrelation \(r_f\) is absolutely continuous and decreases from 1 to 0 on \([0,1]\); this monotonicity follows by layer-cake convolution of centered intervals. Hence
\[
 C f'(1/2^-)= (Tf)'(1/2)
          =\int_I r_f'(1/2-y) f(y)\,dy
          \le b\int_0^1 r_f'(s)\,ds=-b<0.
\]
Thus \(b>0\), \(f'(1/2^-)<0\), and the second-order constant is strictly positive. \(\square\)
