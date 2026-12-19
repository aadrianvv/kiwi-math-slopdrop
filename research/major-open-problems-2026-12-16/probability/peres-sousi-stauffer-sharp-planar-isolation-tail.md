# The exact planar Poisson Brownian isolation tail

Let a homogeneous Poisson cloud of fixed intensity \(\lambda>0\) in \(\mathbb R^2\) launch independent Brownian motions with generator \(\Delta/2\). Let \(A\) be a fixed nonempty bounded open set, of area \(v\), and \(T_A\) the first time no particle lies in \(A\). Then
\[
 \boxed{
 -\log P(T_A>t)\sim \frac{2\pi}{v}
        \frac{t\log\log t}{\log t}.}
 \tag{1}
\]
For \(A=B(0,a)\) the coefficient is \(2/a^2\). This is the planar companion of [the exact one-dimensional law](peres-sousi-stauffer-sharp-one-dimensional-isolation-tail.md). It refutes the detection-order prediction in dimension two in [Peres–Sousi–Stauffer, 2013, §5 p. 827, Eq. (5.2)](https://alea.impa.br/articles/v10/10-34.pdf#page=15); [their Theorem 1.1 and (1.2)](https://alea.impa.br/articles/v10/10-34.pdf#page=2) gave exponent bounds between orders \(t/\log t\) and \(t\). The planar enhancement is a stationary logarithmic-condenser tilt, not merely a different constant in the line argument. We also note at the end the elementary derivation of the original positive linear-rate clause in each transient dimension from the prior two-sided bounds and classical Poisson association. Nothing is claimed about moving targets or the separate percolation/nonpercolation question.

## 1. Conditional bridge upper bound

Fix \(h>0\) and \(m=\lfloor t/(2h)\rfloor\), reveal every particle's labelled skeleton at \(2hj\), \(0\le j\le m\), and define \(Y_j=(X(2hj)+X(2h(j+1)))/2\) for each mark. The intermediate positions at \((2j+1)h\) are independent given the skeleton, with means \(Y_j\) and covariance \((h/2)I_2\). Write \(p_h(y)=P(N(y,(h/2)I_2)\in A)\), \(w_h=-\log(1-p_h)\), \(b_h=\int w_h(y)\,dy\). The functions are bounded and integrable: \(p_h\) is continuous and tends to zero at infinity, its supremum is strictly less than 1, and \(\int p_h=v\). Moreover \(b_h\to v\) as \(h\to\infty\), because \(\sup p_h\le v/(\pi h)\).

Let \(U_j=\sum_i w_h(Y_j^{(i)})\) and \(U=\sum_{j<m}U_j\). As in the line proof, conditional all-midpoint occupancy has probability at most \(\exp[-m e^{-U/m}]\). For fixed \(0<\varepsilon<1\) this gives
\[
 P(T_A>t)\le\exp\{-m(\log t)^{-1+\varepsilon}\}
       +P(U\ge m(1-\varepsilon)\log\log t).
 \tag{2}
\]
For clarity, the Poisson exponential bound is as follows. Put \(g=e^{\alpha w_h}-1\), \(b_\alpha=\int g\sim\alpha b_h\) for \(\alpha\downarrow0\). By the marked exponential formula expand \(\log Ee^{\alpha U}=\lambda\int[E_x\prod_{j<m}(1+g(Y_j))-1]\,dx\). In a term with indices \(i_1<\cdots<i_k\), the first factor integrates to \(b_\alpha\); conditioning backwards from the last gap, each later factor separated by \(j\) is bounded by \(b_\alpha K_j\), \(K_j=[4\pi h(j-3/4)]^{-1}\). This is the supremum of the planar density with covariance \(2h(j-3/4)I_2\), given the earlier skeleton through \(X(2h(i+1))\). Weight the gap sum by \(e^{sm}\prod e^{-sj}\ge1\) to obtain the geometric sum
\[
 \log Ee^{\alpha U}\le
 \frac{\lambda m b_\alpha e^{sm}}{1-b_\alpha\sum_{j\ge1}K_j e^{-sj}}
\]
when the denominator is positive. For fixed \(0<\eta<1\), take \(s=1/t\) and \(\alpha=2h(1-\eta)2\pi/(b_h\log t)\). The shifted harmonic sum is \(\sim(\log t)/(4\pi h)\), so the ratio subtracted in the denominator tends to \(1-\eta\). The entire bound is \(O(t/\log t)=o(t\log\log t/\log t)\). Markov's inequality in (2) yields liminf at least \((1-\eta)(1-\varepsilon)2\pi/b_h\) for the normalized negative log. The first term in (2) is negligible at that speed. Send \(\eta,\varepsilon\) to zero and then \(h\) to infinity.

## 2. A stationary condenser tilt

Fix \(\varepsilon>0\), put \(H=t+1\), \(R=\sqrt t/(\log t)^2\), and \(M=(1+\varepsilon)\log\log t/v\). Let \(a_0\) be a fixed positive number with \(\overline A\subset B(0,a_0)\), and let \(h_R\) be smooth radial, equal to 1 on \(B(0,a_0)\), vanishing outside \(B(0,R)\), with \(0\le h_R\le1\) and
\[
 \|\nabla h_R\|_\infty=O(1/\log R),\qquad
 \int_{\mathbb R^2}|\nabla h_R|^2=(2\pi+o(1))/\log R .                     \tag{3}
\]
For example take \(h_R(r)=I_R^{-1}\int_r^\infty \zeta_0(s)\zeta_\infty(s/R)\,ds/s\), with smooth cutoffs in \([0,1]\), the first zero on \([0,a_0]\) and one on \([2a_0,\infty)\), the second one on \([0,1/2]\) and zero on \([1,\infty)\). Here \(I_R=\log R+O(1)\) normalizes \(h_R(0)=1\), and (3) follows by radial integration.

Set
\[
 \phi=\sqrt\lambda+(\sqrt M-\sqrt\lambda)h_R,\qquad
 \rho=\phi^2,\qquad b=\nabla\log\phi .
\]
For \(t\) large, \(\lambda\le\rho\le M\) everywhere, \(\rho=M\) on a neighborhood of \(\overline A\), and \(\rho=\lambda,b=0\) outside \(B(0,R)\). Let \(P\) be the original marked Poisson law on \([0,H]\), and \(Q\) the law with Poisson initial intensity \(\rho(x)\,dx\), each mark an independent diffusion \(dX=dW+b(X)\,ds\) from its initial point. This drift is smooth bounded and compactly supported. The generator is \((2\rho)^{-1}\nabla\cdot(\rho\nabla)\), and its conservative semigroup is symmetric for the measure \(\rho(x)\,dx\), by the Dirichlet form or the ground-state transform. Consequently that possibly infinite measure is invariant: for \(f\ge0\), integrate \(P_s^b f\) against increasing finite restrictions of the measure, use symmetry and \(P_s^b1=1\). The one-time Poisson law under \(Q\) therefore has intensity \(\rho\) at every time.

Let \(E\) say that for each piece of a deterministic partition of \([0,H]\) into intervals of lengths at most \(\ell=(\log\log t)^{-2}\), some one particle stays in \(A\) throughout that piece. Measurability follows on the continuous path space since a continuous path has compact image on each piece and \(A\) is open. At the start of any piece, those particles in \(A_{-\ell^{1/4}}=\{x\in A:\operatorname{dist}(x,A^c)>\ell^{1/4}\}\) have intensity \(M\); its area tends to \(v\). The conditional probability a mark from there serves the piece tends uniformly to 1, by the Brownian maximal bound with the deterministic drift bound \(\ell\|b\|_\infty\). Thus the number of serving particles for that given piece has Poisson mean \((1+o(1))Mv\), and the missing-piece probability is at most \((\log t)^{-1-\varepsilon/2}\). The events of serving pieces are increasing on the Poisson path space and positively associated (split the path space according to the subset of pieces served, then its count coordinates are independent). Therefore
\[
 -\log Q(E)\le C t(\log\log t)^2/(\log t)^{1+\varepsilon/2}.
 \tag{4}
\]
The extra horizon ensures \(E\subset\{T_A>t\}\).

### A uniform mean bound for the quadratic variation

Let \(V=\int_0^H |b(X_s)|^2\,ds\) for one tilted mark. We claim
\[
 K_H:=\sup_x E_x^b V=O((\log\log t)^4).                                  \tag{5}
\]
Indeed the planar Nash inequality and \(\lambda\le\rho\le M\) give
\[
 \|f\|_{2,\rho}^4\le C M^2\lambda^{-3}\mathcal E_\rho(f)\|f\|_{1,\rho}^2,
 \qquad
 \mathcal E_\rho(f)=\tfrac12\int \rho|\nabla f|^2 ,
\]
where \(\|\cdot\|_{q,\rho}\) uses the measure \(\rho\,dx\). Differentiating \(\|P_s^b f\|_{2,\rho}^2\), using \(L^1\) contraction, and then using symmetry and the semigroup at \(s/2\), yields \(L^1(\rho)\to L^\infty(\rho)\) norm at most \(CM^2/s\) (constants may depend on fixed \(\lambda\)). Multiplying by \(\rho(y)\le M\) for the Lebesgue kernel gives \(CM^3/s\). Smoothness gives a version at every start. On the other hand (3) gives
\[
 \|b\|_\infty^2\le C M/\log^2 R,\qquad
 \int|b|^2\,dx\le C M/\log R .
\]
Integrate the trivial supremum bound up to time 1 and the kernel bound for \(1<s<H\). Since \(\log R\sim(\log t)/2\), this proves (5).

### The marked Poisson likelihood

Let \(D_x\) be the single diffusion mark likelihood relative to the Brownian mark of start \(x\), on horizon \(H\). Under \(Q_x\) its logarithm is \(J+V/2\), \(J=\int_0^H b(X_s)\cdot dW_s\), \(\langle J\rangle_H=V\). Put \(\delta=(\log\log t)^{-6}\), \(p_*=\delta^{-1/2}\) and \(p_*'=p_* /(p_*-1)\). Hölder, with the exponential martingale of \(p_*\delta J\), gives
\[
 E_x^b D_x^\delta
 \le \left[E_x^b \exp\{\omega V\}\right]^{1/p_*'},
 \qquad \omega=p_*'(\delta+p_*\delta^2)/2.
\]
The exponential martingale is a true one on this finite horizon because \(b\) is bounded. The ordered-integral expansion and the Markov property give
\[
 E_x^b(e^{\omega V}-1)\le
 \omega E_x^b V/(1-\omega K_H).
\]
In fact the \(k\)-th ordered product in the expansion has expectation at most \(E_x^bV K_H^{k-1}\), by the Markov property after its first time; the remaining horizon is at most \(H\). Now \(\omega K_H=o(1)\) by (5), and concavity of \(z\mapsto z^{1/p_*'}\) gives the uniform bound
\[
 E_x^b D_x^\delta-1
 \le (1+o(1))\,\frac{\delta}{2} E_x^bV .                                  \tag{6}
\]
This choice of Hölder exponents retains the factor \(1/2\) in the leading cost.

For the whole-space Poisson change of measure, it suffices to change only the finite-intensity set of marks visiting \(B(0,R)\) by time \(H\). Outside this set the likelihood is 1: the initial intensity agrees and the drift is zero until entry. The set has finite \(P\)-intensity by the finite-time sausage bound and finite \(Q\)-intensity since starts inside the ball have finite mass and paths from outside have the unchanged law until first entry. On this set the ratio of path intensities is \(r_x=(\rho(x)/\lambda)D_x\), and on its complement it is 1. Thus the usual finite-measure marked Poisson likelihood \(L=dQ/dP\) agrees with the full likelihood and has
\[
 \begin{split}
 \log E_P L^{1+\delta}
  &=
 \int \lambda\left[(\rho/\lambda)^{1+\delta}-(1+\delta)\rho/\lambda+\delta\right]dx\\
 &\quad+\int \rho(\rho/\lambda)^\delta\,[E_x^bD_x^\delta-1]\,dx .
 \end{split}                                                            \tag{7}
\]
This follows by expanding \(\int(r^{1+\delta}-(1+\delta)r+\delta)\,d\mu\) with the original path intensity \(\mu(dx,dw)=\lambda dx\,P_x(dw)\), using \(E_x D_x=1\) and \(E_xD_x^{1+\delta}=E_x^bD_x^\delta\). Equation (6) and invariance also ensure all the integrals displayed here are finite.

Divided by \(\delta\), the first term of (7) is \(O(R^2M\log(M/\lambda))=o(t\log\log t/\log t)\): bound the difference of the exponential in \(\delta\) by its upper derivative and use \((M/\lambda)^\delta=1+o(1)\). The second term divided by \(\delta\) is at most
\[
 (1+o(1))\tfrac12\int \rho(x) E_x^b V\,dx
 = (1+o(1))\frac H2\int \rho |b|^2
 = (1+o(1))\frac H2(\sqrt M-\sqrt\lambda)^2\int|\nabla h_R|^2 .
 \tag{8}
\]
The first equality uses invariance and Tonelli, and the next uses \(\rho|b|^2=|\nabla\phi|^2\). By (3), this equals \(((1+\varepsilon)2\pi/v+o(1))\,t\log\log t/\log t\).

Finally Hölder gives \(-\log P(E)\le (1+\delta)(-\log Q(E))/\delta+\log E_P L^{1+\delta}/\delta\). By (4) the first term is negligible at the target scale, even after dividing by \(\delta\). Use (7)–(8) and send \(\varepsilon\downarrow0\). Together with §1 this proves (1).

## 3. Scope and the transient clause

The one-dimensional proof also works for any nonempty bounded open \(A\subset\mathbb R\), with constant \(1/(\sqrt2\,|A|)\): its \(b_h\) limit is \(|A|\), and a stationary inward-drift particle starts in \(A_{-\ell^{1/4}}\) with probability \((|A|-o(1))q\). These are the only uses of the interval shape. The disk/interval statements and this open-set version are unchanged if the named balls are taken closed, by monotonicity between slightly smaller and larger open balls.

For \(d\ge3\), write \(F(t)=P(T_A>t)\) for a nonempty bounded open \(A\subset\mathbb R^d\). There are almost surely only finitely many paths hitting a bounded window in any bounded time interval, by Campbell and the finite-time sausage bound. Occupancy throughout a closed time interval is measurable by continuity: it is the increasing limit over positive spatial margins of the events of occupying the corresponding closed inner set at all times in a countable dense set. The endpoint remains occupied for a short further time because \(A\) is open, so occupation throughout \([0,t]\) is exactly \(\{T_A>t\}\). By stationarity and classical Poisson association on path space applied to the two consecutive intervals, \(F(t+s)\ge F(t)F(s)\). Continuous-parameter Fekete (using local boundedness) gives existence of \(\lim_{t\to\infty}-t^{-1}\log F(t)\). It is positive and finite by the earlier bounds of PSS for balls and comparison with balls inside/containing \(A\). This simple consequence of their bounds is recorded for completeness, not as a computation of the transient rate. Thus the original detection-order clause is true in each \(d\ge3\) and false in both recurrent dimensions; their actual recurrent asymptotics are (1) and the companion's line formula.