# Sharp finite dynamical Gaussian small balls

Let \(X_i(t)\), \(i=1,\ldots,n\), be independent stationary standard-normal variables refreshed at independent rate-one Poisson clocks; a refresh replaces the value by an independent standard normal. Put \(S_j(t)=\sum_{i\le j}X_i(t)\). Let \(K_E(h)\) be the maximum size of an \(h\)-separated subset of a deterministic nonempty compact \(E\subset[0,1]\); changing the separation convention or using covering intervals changes only absolute constants.

**Theorem.** For each fixed \(\kappa>0\), uniformly over sufficiently small \(\epsilon>0\), integers \(n\) with \(n\epsilon^6\ge\kappa\), and \(E\) as above,
\[
 \mathbb P\!\left\{\exists t\in E:
             \max_{1\le j\le n}|S_j(t)|\le\epsilon\sqrt n\right\}
 \asymp_\kappa K_E(\epsilon^6)\,
                \exp\!\left(-\frac{\pi^2}{8\epsilon^2}\right).
 \tag{1}
\]
For \(E=[0,1]\) this gives the \(\epsilon^{-6}\) prefactor asked for in [Khoshnevisan–Levin–Méndez-Hernández, published Problem 9.4, p. 414](https://link.springer.com/content/pdf/10.1007/s00440-005-0435-6.pdf#page=32) (online 2005, journal 2006; [Problem 9.5 in the 2004 author version](https://pages.uoregon.edu/dlevin/pubs/KLM2.pdf#page=30)). The positive sign in both exponentials of (9.4) is an evident typographical error in the displayed probability bounds; the posed sharp prefactor uses the decaying sign, as in their [continuum Wiener-space Theorem 2.3](https://pages.uoregon.edu/dlevin/pubs/qslower.pdf). Their original \(\liminf n\epsilon_n^8>\pi/\sqrt2\) is contained in our uniform range. The continuum result (including its entropy dependence and the broad two-time second-moment strategy, see its Lemma 2.8 and the Lifshits–Shi estimate used there) is prior; (1) concerns the actual finite-coordinate Poisson resampling dynamics and does not claim the separate exceptional-liminf-time classification (published Problem 9.3). Targeted searches did not locate the exact finite-coordinate result.

Set \(a=\epsilon\sqrt n\), \(\lambda=\pi^2/(8a^2)\), \(p_0=e^{-n\lambda}\), and \(A_t=\{\max_{j\le n}|S_j(t)|\le a\}\). Constants below may depend on \(\kappa\), never on \(E,n,\epsilon\). In particular \(n/a^3\le\kappa^{-1/2}\), \(a\to\infty\) uniformly as \(\epsilon\downarrow0\).

## 1. A Gaussian killed-interval estimate without a logarithmic loss

Fix an absolute \(C_0\ge4\). On \([-b,b]\), let \(T_{b,\sigma}\) be the Gaussian one-step transition of variance \(\sigma^2\in(0,1]\), killed outside the interval. Its \(L^2\) operator norm satisfies
\[
 \|T_{b,\sigma}\|\le
 \exp\!\left(-\frac{\pi^2\sigma^2}{8(b+C_0)^2}\right).
 \tag{2}
\]
Indeed let \(k=\pi/[2(b+C_0)]\), \(f(x)=\cos(kx)>0\) on the interval. Full-line Gaussian convolution multiplies this cosine by \(e^{-k^2\sigma^2/2}\). The integral of the extended cosine on the discarded right tail is nonnegative for every \(x\in[-b,b]\). To see this, write \(y=b+u,d=b-x\ge0\); the cosine is \(\sin(k(C_0-u))\). On \(0\le u\le C_0/2\) its integral is at least \(kC_0^2 p_{\sigma^2}(d+C_0/2)/(2\pi)\), with \(p_v\) the centered Gaussian density of variance \(v\). Negative parts for \(u>C_0\) have magnitude at most \(k(u-C_0)\); since \(\sigma^2\le1\), their integrated magnitude is at most \(k p_{\sigma^2}(d+C_0/2)e^{-3C_0^2/8}\). The left tail is the same by reflection. The resulting pointwise bound \(T_{b,\sigma}f\le e^{-k^2\sigma^2/2}f\), the symmetry of the kernel, and the weighted Schur test give (2).

Here is a useful density consequence for any deterministic list of variances \(\sigma_j^2\in[1/2,1]\). If \(m\ge4a^2\), their walk killed outside \([-a,a]\) has \(m\)-step density uniformly bounded, in both endpoints, by
\[
 \frac{C}{a}\exp\!\left(-\frac{\pi^2}{8(a+C_0)^2}
                         \sum_{j\le m}\sigma_j^2\right).
 \tag{3}
\]
Use the first and last \(\lfloor a^2\rfloor\) steps to produce endpoint \(L^2\) norms \(\le C/\sqrt a\) by domination by the unrestricted Gaussian kernels. Apply (2) to the intervening operators. Removing the first and last \(O(a^2)\) variances in the exponential changes it only by a constant factor. Integrating (3) gives the analogous probability bound. This applies at \(m=n\) or \(\lfloor n/2\rfloor\) for small \(\epsilon\). In (3) replacing \(a+C_0\) by \(a\) makes a relative error of at most a constant, since \(n/a^3\le\kappa^{-1/2}\). In particular
\[
 cp_0\le \mathbb P(A_0)\le Cp_0.
 \tag{4}
\]
The lower bound follows by embedding the Gaussian walk as Brownian values at the integers and imposing continuous survival in \([-a,a]\), whose first eigenmode gives the bound when \(n/a^2=\epsilon^{-2}\) is large.

## 2. The two-time spatial kernel and its extra confinement energy

For dynamical time lag \(s\), let \(q=1-e^{-s}\), the refresh probability of each coordinate. The two spatial walks \(S_j(0),S_j(s)\) have independent increment pairs across \(j\). In coordinates \(U=(S(0)+S(s))/2,\ V=(S(0)-S(s))/2\), an increment is \((N,0)\) with probability \(1-q\), \(N\) standard normal, and independent Gaussians in both coordinates with variances \(1/2\) with probability \(q\). The joint event is survival in the diamond \(\mathcal D=\{|U|+|V|\le a\}\). The killed transition \(T_q\) on \(L^2(\mathcal D)\) is symmetric positive semidefinite, by its nonnegative full-space Gaussian convolution multipliers before compression.

For \(\epsilon^6\le q\le q_0\) with \(q_0>0\) small enough depending only on \(\kappa\), we show
\[
 \|T_q^m\|\le C\exp[-m(\lambda+cq^{1/3}/a^2)]\quad(0\le m\le n).
 \tag{5}
\]
Extend \(f\in L^2(\mathcal D)\) by zero. The quadratic form of \(I-T_q\) is bounded below by \((1-q)\) times the horizontal variance-one form, plus \(q\) times the vertical variance-\(1/2\) form: the full multiplier of the refreshed operator is at most that of vertical smoothing alone. In each horizontal section at \(v\), (2) gives energy at least
\[
 1-\exp\!\left(-\frac{\pi^2}{8(a-|v|+C_0)^2}\right)
 \ \ge\ \lambda-C/a^3+c|v|/a^3 .
\]
For the last inequality, first use the value at \(v=0\) and then the positive derivative of the displayed expression in \(|v|\), bounded below by \(c/a^3\) throughout \([0,a]\).

The horizontal \(|v|\)-cost and the vertical Fourier multiplier \(q(1-e^{-\xi^2/4})\) together contribute at least \(c_\kappa q^{1/3}/a^2\) times the squared norm. Here is the elementary uncertainty argument. Put \(w=a q^{1/3}\ge\sqrt\kappa\). If at least half the norm squared is outside \(|v|\le w\), use the horizontal cost. Otherwise a constant portion of Fourier energy is outside \(|\xi|\le d/w\) for a small absolute \(d>0\): projection to that Fourier band followed by restriction to \(|v|\le w\) has operator norm bounded by its one-coordinate Hilbert–Schmidt norm \(\sqrt{4d/(2\pi)}<1/4\). This also applies with the horizontal coordinate as a Hilbert-valued parameter. The vertical multiplier there costs at least \(c_\kappa q/w^2=c_\kappa q^{1/3}/a^2\). Thus the form lower bound is \(\lambda+c_\kappa q^{1/3}/a^2-C(q/a^2+a^{-3})\). Absorb \(q/a^2\) by choosing \(q_0\) small and \(m/a^3\le\kappa^{-1/2}\) in the constant. Positivity of the spectrum gives (5).

## 3. Turning spectral decay into a relative rare-event bound

Write \(N_j\) for the number of refreshed steps of this spatial pair among the first \(j\), and \(m=\lfloor n/2\rfloor\). Conditional on all Bernoulli refresh indicators, the \(U,V\) walks are independent Gaussian walks with variance clocks \(j-N_j/2,\ N_j/2\), respectively. Dropping the vertical and diamond restrictions, horizontal survival costs at most \(Cp_0e^{\lambda N_n/2}\) by (3). Consequently configurations with \(N_m<mq/2\) or \(N_n>2nq\) contribute at most \(Cp_0e^{-c n q}\). For the first event, split the independent binomial counts before and after \(m\), and apply a Chernoff lower-tail bound and the binomial moment at \(\lambda/2\). For the second apply Markov to \(e^{\eta N_n}\) with a small fixed \(\eta>0\): \(e^{\eta+\lambda/2}-1-2\eta<0\) for \(\epsilon\) small. Since \(a^2q^{2/3}\ge\kappa\), this contribution is \(Cp_0e^{-c_\kappa n q^{1/3}/a^2}\).

On the good configurations, the first \(m\) steps have \(mq/2\le N_m\le2nq\). Retain only this first-\(m\) condition while applying the independent killed kernel to the remaining steps. The killed midpoint density has norm bounded by
\[
 C[a\sqrt{nq}]^{-1/2}\exp(-m\lambda+C n q/a^2).
 \tag{6}
\]
In fact, conditional on those first \(m\) refresh indicators, drop the diamond restriction, retain horizontal survival, and use the density bound (3) and the independent centered vertical Gaussian density of variance \(N_m/2\). The latter is at most \(C(nq)^{-1/2}\exp(-c v^2/(nq))\); integrate the squared product over \(|U|\le a\) and \(v\in\mathbb R\), then average. This proves (6) without any uncontrolled planar norm factor even near the smallest \(q\).

Partition terminal vertical coordinates into bands \(j\sqrt{nq}\le |V|<(j+1)\sqrt{nq}\), \(j=0,1,\ldots\). The \(L^2\) norm of a band's indicator in the diamond is at most \(C[a\sqrt{nq}]^{1/2}\). Use (5) on the last \(n-m\) steps with (6), and absorb \(C n q/a^2\) by decreasing \(q_0\) again. This bounds each band's good contribution by \(Cp_0 e^{-c n q^{1/3}/a^2}\). A second bound on the same contribution, conditional on all clocks and using horizontal survival and the final Gaussian \(V\)-tail on \(N_n\le2nq\), is \(Cp_0 e^{C n q/a^2-c'j^2}\). The minimum is bounded by their geometric mean; another fixed decrease of \(q_0\) absorbs the \(C n q/a^2\) term, and then the \(e^{-c'j^2/2}\) factors are summable. Including the bad indicators proves
\[
 \mathbb P(A_0\cap A_s)\le
 Cp_0\exp(-c q^{1/3}/\epsilon^2),\qquad \epsilon^6\le q\le q_0.
 \tag{7}
\]
For \(q\ge q_0\), this correlation is decreasing in \(s\): it is the squared \(L^2\) norm of the reversible dynamical-time semigroup at half the lag applied to \(\mathbf1_A\). Apply (7) at \(q_0\). As \(q\asymp s\) on \([0,1]\), we obtain the same bound with \(s^{1/3}\) and adjusted constants for \(2\epsilon^6\le s\le1\). For smaller lags use \(Cp_0\) from (4).

## 4. Matching the separated-set lower bound and covering upper bound

For any ordered \(h=\epsilon^6\)-separated points \(t_1,\dots,t_N\in E\), sum \(\mathbf1_{A_{t_i}}\). Its mean is at least \(c N p_0\), while the second moment is at most \(C N p_0\) by (7) and the summability of \(\exp(-c j^{1/3})\), since \(|t_i-t_{i+j}|\ge jh\). The second-moment inequality gives the lower bound in (1) with a maximal separated set.

For the upper bound we use near-ball persistence, not a continuum approximation. Call a dynamical state good if \(\sum_{i\le n}X_i^2\le Dn\), with \(D\) a large absolute constant. The chance of any bad state on \([0,1]\) is at most \((1+n)e^{-cn}\): condition on all jump times, use the stationary normal vector at each post-jump state, and average the number of states. This is negligible compared with \(p_0\) in our range. At any good state in \(A\), look time \(s\le h\) later. Conditional on the current vector \(x\), each replacement increment \(Z_i\) is zero if unrefreshed and an independent \(N(0,1)-x_i\) if refreshed. The spatial prefix means have modulus at most \(qa\), and the total variance is at most \(q(n+\sum x_i^2)\le Cnh\). Doob's inequality for the independent centered increments bounds the future prefix displacement by \(C\sqrt{nh}\) with probability at least \(1/2\), uniformly for \(0\le s\le h\). Thus the state lies in the widened event \(A^+\) with threshold \(a+C\sqrt{nh}\) with probability at least \(1/2\). Its stationary probability is at most \(Cp_0\) by (3), since \(n\sqrt{nh}/a^3=1\).

On any interval of length \(2h\), stop at the first time in \(A\) and a good state if it exists. The finite-coordinate jump process is strong Markov; on that event the ensuing \(h\)-interval contributes at least \(h/2\) conditional expected occupation of \(A^+\). The stationary expected occupation of \(A^+\) on the original interval enlarged by \(h\) to the right is at most \(3h C p_0\). Therefore any such interval hits \(A\) in a good state with probability at most \(Cp_0\). A maximal \(h\)-separated set in \(E\) covers it by \(K_E(h)\) intervals of length at most \(2h\). Summing these bounds and the global bad-state probability proves (1).
