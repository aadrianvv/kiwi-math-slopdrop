# Sharp uniform harmonic-descent occupation errors, and both weighted Ansätze fail

**Exact target and closest prior.** [Aldous–Janson II, §4.7, Open Problem 8 and Ansatz 20, arXiv:2303.02529v3 PDF pp.39–40](https://arxiv.org/pdf/2303.02529v3#page=39) ask for explicit bounds on \(|a(n,m)-a(m)|\), with two assertions for all polynomially bounded nonnegative weighted tests. Here \(a(n,m)\) is the probability of visiting \(m\) when the harmonic descent chain starts at \(n\), \(a(m)=aH_{m-1}/(m-1)\), \(a=6/\pi^2\), and \(H_j=\sum_{i=1}^j1/i\). [Brandenberger–Chin–Mossel, Theorem 1.1](https://arxiv.org/abs/2505.24821) give sharp fixed-size exponents and growing-size bounds; [Svihla, arXiv:2611.00347v2, Theorem 2.1](https://arxiv.org/pdf/2611.00347v2#page=4) gives a residue asymptotic for \(m=o(n)\) (the latest version broadens its original range). [Chorbadzhiyska–Minchev–Savov, Theorem 2.4](https://arxiv.org/pdf/2608.18320#page=8) already provide the full positive residue representation of the tagged potential; we use it, not claim it. The author's [December 2026 status bibliography](https://www.stat.berkeley.edu/~aldous/beta_bibliography.pdf) still records the explicit nonasymptotic bound as open. The new conclusions here are the explicit two-sided **all sizes** bound, the positive-ratio and near-diagonal equivalents beyond \(m=o(n)\), and direct refutations of both literal Ansätze.

**Theorem.** Let \(s_1\) be the largest negative root of \(\psi(s)=\psi(1)\) and \(\delta=|s_1|=0.567\ldots\). For every \(2\le m<n\), put \(k=n-m\) and
\[
 F(n,m)=\frac{H_{m-1}}{k}\left(\frac mn\right)^\delta
                 \big[\log(en/k)\big]^{-2}.
\]
Then
\[
 \frac{e^{-4}}{16384(1+\pi^2)}F(n,m)
 \ \le\ a(n,m)-a(m)\ \le\ 8192 F(n,m). \tag{1}
\]
If \(m/n\to\theta\in(0,1)\), then \(a(n,m)-a(m)\sim H_{m-1}R(\theta)/n\), with the explicit positive \(R\) in (2) below. If \(1\le k=o(n)\), then
\[
 a(n,n-k)-a(n-k)\sim \frac{H_{n-k-1}}{k[\log(n/k)]^2}. \tag{2a}
\]
The diagonal is the exact \(a(n,n)=1\), not covered by a near-diagonal substitution with a zero denominator. Both weighted convergence claims in Ansatz 20 are false, the second even with the regular weight \(f(m)=m\).

## 1. Residues at both ends of the Mellin measure

The exact tagged potential identity [Aldous–Janson IV, (4.8), (5.3)](https://arxiv.org/pdf/2412.12319#page=12) is
\[
 a(n,m)=H_{m-1}\binom{n-1}{m-1}
          \int_0^1 x^{m-1}(1-x)^{n-m}\,\Upsilon(dx).
\]
The corresponding logarithmic potential has Laplace transform \(1/(\psi(z+1)-\psi(1))\). Its positive residue representation is [Chorbadzhiyska–Minchev–Savov, Theorem 2.4 or Proposition 3.1](https://arxiv.org/pdf/2608.18320#page=13). Changing variables back from the negative logarithm, in the present case (with no atom at 1) it reads
\[
 \Upsilon(dx)=(a/x+R(x))\,dx,\qquad
 R(x)=\sum_{j\ge1}c_j x^{|s_j|},\qquad
 c_j=1/\psi'(s_j),\quad s_j\in(-j,-j+1). \tag{2}
\]
The absence of an atom follows also directly by taking \(z\to\infty\) in the Laplace transform. The \(a/x\) term in the occupation integral is exactly \(a(m)\), by the beta integral.

Write \(s_j=-j+\epsilon_j\). The digamma reflection identity gives
\[
 \pi\cot(\pi\epsilon_j)=\psi(1-s_j)-\psi(1)=A_j,
 \qquad H_{j-1}<A_j<H_j.
\]
Here \(1-s_j\in(j,j+1)\), and the digamma function is strictly increasing on the positive axis. Thus \(0<\epsilon_j<1/2\), and the differentiated reflection identity gives \(\psi'(s_j)=\pi^2+A_j^2-\psi'(1-s_j)\). As \(\psi'(1-s_j)\le\zeta(2)\), we have
\[
 \frac1{(1+\pi^2)[\log(ej)]^2}\le c_j\le
       \frac2{[\log(ej)]^2},\qquad c_j\sim(\log j)^{-2}. \tag{3}
\]
This uses \(H_{j-1}\ge\log j\), \(H_j\le1+\log j\), and \(1+(\log j)^2\ge(1+\log j)^2/2\).

In particular \(R(x)\sim c_1x^\delta\) at zero. At the other end,
\[
 R(x)\sim\frac1{(1-x)[\log(1/(1-x))]^2}\qquad (x\uparrow1). \tag{4}
\]
Indeed \(x^{|s_j|}/x^j\in[1,x^{-1/2}]\) uniformly. With \(y=-\log x\), normalize the positive series by \(y[\log(1/y)]^2\). In the range \(\epsilon/y\le j\le M/y\) the coefficients multiplied by \([\log(1/y)]^2\) converge uniformly to one, and the Riemann sum tends to \(\int_\epsilon^M e^{-u}\,du\). Terms \(j\le y^{-1/2}\) contribute \(o(1)\) after normalization; the remaining lower tail contributes \(O(\epsilon)\) by (3), and the upper tail \(O(e^{-M})\). This proves (4), since \(y\sim1-x\).

We also need the following explicit global comparison, with \(L(y)=\log(e/y)\):
\[
 \frac{e^{-4}}{8(1+\pi^2)}
 \frac{x^\delta}{(1-x)L(1-x)^2}
 \ \le\ R(x)\ \le\
 64\frac{x^\delta}{(1-x)L(1-x)^2}. \tag{5}
\]
For \(x\le1/2\) the series \(R(x)/x^\delta\) is at least \(c_1\) and at most \(c_1+\sum_{j\ge2}2x^{j-2}\le6\); the factor \(1/[(1-x)L(1-x)^2]\) is between \(1/4\) and 2 there. For \(x\ge1/2\), compare the series \(R(x)/x^\delta\) using (3) and \(x^j\le x^{|s_j|-\delta}\le4x^j\). Set \(y=1-x\le1/2\). The sum \(\sum_j x^j/[\log(ej)]^2\) is at least \(e^{-4}/[8yL(y)^2]\) by taking \(1/y\le j\le2/y\): at least \(1/(2y)\) integers, \(x^j\ge e^{-4}\), and \(\log(ej)\le2L(y)\). For the upper bound, at \(j\le y^{-1/2}\) use the count \(y^{-1/2}\le4/[yL(y)^2]\), and above that threshold use \(\log(ej)\ge L(y)/2\) and the geometric sum. The upper total is at most \(8/[yL(y)^2]\). This proves (5) with the displayed rational and elementary constants.

## 2. Beta smoothing uniform to the diagonal

Inserting (5) into the occupation integral, its positive error is bounded above and below by the corresponding constants from (5) times
\[
 H_{m-1}\frac{\Gamma(m+\delta)}{\Gamma(m)}
          \frac{\Gamma(n)}{\Gamma(n+\delta)}\frac1k
      \mathbb E\!\left[L(V)^{-2}\right],
 \quad V\sim\operatorname{Beta}(k,m+\delta). \tag{6}
\]
For integer \(b\ge1\) and \(0<\delta<1\), Jensen and the Paley–Zygmund inequality for a unit-scale gamma variable \(X_b\) of shape \(b\) give
\[
 b^\delta/16\le \mathbb E X_b^\delta
   =\Gamma(b+\delta)/\Gamma(b)\le b^\delta.
\]
For the lower bound use \(X_b\ge b/2\) with probability at least \(1/8\), and \(2^{-\delta}\ge1/2\). Thus the gamma ratios in (6) are between \((m/n)^\delta/16\) and \(16(m/n)^\delta\).

Write \(v=\mathbb EV=k/(n+\delta)\) and \(v_0=k/n\), so \(v_0/2\le v\le v_0\). Since \(\mathbb EV^2\le2v^2\), Paley–Zygmund gives \(\mathbb P(V\ge v/2)\ge1/8\). Monotonicity then bounds the expectation in (6) below by \(1/[32 L(v)^2]\ge1/[128L(v_0)^2]\). For the upper bound split at \(\sqrt v\), using \(L(\sqrt v)\ge L(v)/2\) and \(\mathbb P(V>\sqrt v)\le\sqrt v\le4/L(v)^2\). The expectation is at most \(8/L(v)^2\le8/L(v_0)^2\). Combining (5)–(6) proves (1).

For \(m/n\to\theta\in(0,1)\) the exact error is \(H_{m-1}/n\) times \(\mathbb E R(X)\) for \(X\sim\operatorname{Beta}(m,k+1)\). The beta law concentrates at \(\theta\); the only potentially unbounded endpoint is \(X=1\). From (5) dominate its tail expectation by a constant times \(\mathbb E[(1-X)^{-1}\mathbf1_{\{X>u\}}]\) for fixed \(u>\theta\); this is \(n/k\) times the corresponding tail probability for \(\operatorname{Beta}(m,k)\), which tends to zero. Thus the expectation converges to \(R(\theta)\).

For \(1\le k=o(n)\) use the exact identity
\[
 a(n,m)-a(m)=\frac{H_{m-1}}k\,\mathbb E[V R(1-V)],
 \qquad V\sim\operatorname{Beta}(k,m).
\]
With \(v=k/n\to0\), \(V\in[v^{1+\epsilon},v^{1-\epsilon}]\) with probability \(1-o(1)\) for every fixed \(0<\epsilon<1/2\). For the upper tail use Markov, with probability at most \(v^\epsilon\); for the lower, use \(\mathbb E V^{-1/2}\le C v^{-1/2}\), by the beta negative moment formula: \(\Gamma(n)/\Gamma(n-1/2)\le\sqrt n\) by Jensen, and \(\Gamma(k)/\Gamma(k-1/2)\ge c\sqrt k\) by Paley–Zygmund on a gamma variable of shape \(k-1/2\ge1/2\). The lower probability is \(O(v^{\epsilon/2})\). On the good event (4) shows \(VR(1-V)\log^2(1/v)\) lies asymptotically between \((1+\epsilon)^{-2}\) and \((1-\epsilon)^{-2}\). On the lower exceptional event (5) bounds this product by a constant, and on the upper event \(VR(1-V)\) is bounded while \(v^\epsilon\log^2(1/v)\to0\). Letting \(\epsilon\downarrow0\) proves (2a), including fixed \(k\). For comparison, when \(m/n\to0\), the same beta argument tilted by \(X^\delta\) gives the small-ratio leading equivalent already consistent with Svihla v2:
\[
 a(n,m)-a(m)\sim \frac{c_1H_{m-1}}n
       \frac{\Gamma(m+\delta)\Gamma(n+1)}
            {\Gamma(m)\Gamma(n+1+\delta)} .
\]
Indeed the tilted beta law has parameters \(m+\delta,k+1\), concentrates at zero, and its tail weighted by \((1-X)^{-1}\) is bounded by \((n+\delta)/k\) times a \(\operatorname{Beta}(m+\delta,k)\) tail, tending to zero.

## 3. The two weighted claims fail

For the convergent case, take a rapidly increasing sequence of integers \(n_j\ge2\) with \(\sum_j a(n_j)<1/2\), possible since \(a(m)\to0\). Use \(f(m)=\mathbf1_{\{m=n_j\text{ for some }j\}}\). This bounded nonnegative \(f\) meets the stated hypotheses, but at \(n=n_j\) the finite weighted sum is at least its diagonal contribution \(1\). Thus it cannot converge to \(\sum_j a(n_j)<1/2\).

For the divergent case, take \(f(m)=m\). The proposed comparison sum is
\[
 \sum_{m=2}^n ma(m)=a\sum_{m=2}^n\frac{mH_{m-1}}{m-1}\sim a n\log n.
\]
The actual sum has coefficient \(1\), already implicit in [Aldous–Janson II, §4.9.5](https://arxiv.org/pdf/2303.02529v3#page=43): their total cophenetic index has mean asymptotic to \(n^2\log n/2\), and counts \(\binom m2\) per nonroot clade of size \(m\), giving \((n/2)\sum_{m=2}^{n-1}(m-1)a(n,m)\) in expectation. The root contribution and the mean hop-height sum \(O(\log^2 n)\) are negligible at scale \(n\log n\). The following independent beta-integral derivation makes the contradiction to the Ansatz explicit: set \(\omega(dx)=R(x)\,dx/x\), which is finite by (5), and \(Z\sim\operatorname{Bin}(n-1,x)\) in the tagged occupation formula. The difference between the actual and comparison sums is
\[
 \int_0^1 x\,\mathbb E[(Z+1)H_Z]\,\omega(dx).
\]
Divided by \(n\log n\) its integrand converges to \(x^2\) and is bounded uniformly, since \(Z\le n-1\) and at fixed \(x>0\), \(Z/n\to x\) and \(H_Z/\log n\to1\) in probability. Also \(\int x^2\,d\omega=1-a\): the Mellin identity at exponent 1 gives \(\int x\,\Upsilon(dx)=[\psi(2)-\psi(1)]^{-1}=1\). Thus the actual sum is asymptotic to \(n\log n\), and the ratio is \(1/a=\pi^2/6\ne1\). This answers both literal polynomial-weight clauses negatively while (1) supplies the requested uniform nonasymptotic bound.
