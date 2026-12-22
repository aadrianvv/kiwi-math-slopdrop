# Prepending a Brownian path: exact realizability and optimal mean delay

Research proof, 19 December 2026.

**Source/scope.** Burdzy–Scheutzow, [*Forward Brownian motion*, Probab. Theory Relat. Fields 160 (2014), 95–126, Problem 7.5, preprint PDF p. 26](https://arxiv.org/pdf/1302.6958#page=26), ask whether one can prepend a finite random piece to a path whose law is equivalent to Wiener measure, making the entire path Brownian. The answer is yes for every absolutely continuous target, with an integer-valued prepend length if desired. We also give the exact minimum possible mean delay for arbitrary real lengths, distinguish it from the integer-grid optimum by a concrete equivalent Wiener tilt, and identify the role of anticipation. This does not claim their neighboring Problems 7.1–7.4 or 7.7.

**Priority.** The affirmative answer to the literal P7.5 existence question is a prior-method application, not a new general embedding theorem. The integer existence proof specializes the classic [Baxter–Chacon discrete filling scheme, 1976, §3](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-20/issue-3/Stopping-times-for-recurrent-Markov-processes/10.1215/ijm/1256049786.pdf#page=2) to the deterministic shift of a Wiener future, with a direct stationary ergodic exhaustion proof (no irreducible transition density assumption on path space). The general shift-coupling ideas and greedy mass transport also appear in [Holroyd–Peres 2005, Theorems 10 and 17](https://personal.math.ubc.ca/~holroyd/papers/extra.pdf#page=16) for Palm targets. Optimal exit occupation constructions of this kind have classical antecedents; see [Aldous–Fill, §9.1.2, Theorem 9.4](https://www.stat.berkeley.edu/users/aldous/RWG/Book_Ralph/Ch9.S1.html) in the finite-state case. Our more specific conclusions are the explicit Wiener-transfer finite-mean criteria and values for the real and lattice problems and their strict separation. No claim is made that the filling scheme, occupation balance or mass transport is new.

## 1. Statement

Let \(\nu\) be standard Wiener measure on \(E=C_0([0,\infty),\mathbb R^d)\), with compact-open topology; \(\theta_t w(s)=w(t+s)-w(t)\). For a nonnegative measurable function \(g\) on E, define
\[
 P_t g(w)=\mathbb E_b[g(b_{[0,t]}\oplus w)],
\]
where b is an independent Wiener path and concatenation is continuous from its position at time t. Thus \(P_t\) is the measure transfer adjoint of the future shift under \(\nu\). If the desired law is \(\mu=f\nu\), set \(G_T=\int_0^T(P_t f-1)\,dt\), a Bochner \(L^1(\nu)\) integral. A realization consists of a standard Wiener path W and an almost surely finite \(\tau\ge0\), possibly randomized and anticipating, with \(\theta_\tau W\sim\mu\). This is equivalent to prepending a random piece to a given path with law \(\mu\), by disintegrating the joint law over the shifted future and allowing an extension of the input probability space.

1. For every \(h>0\), realization with \(\tau\in h\mathbb N_0\) is possible exactly for \(\mu\ll\nu\).
2. Among all realizations with arbitrary real \(\tau\), finite mean is possible iff \(G_T\) converges in \(L^1(\nu)\) to G as \(T\to\infty\), and \(\operatorname{ess\,sup}G<\infty\). Under these conditions the minimum attained \(\mathbb E\tau\) is exactly \(\operatorname{ess\,sup}G\).
3. On the fixed grid \(h\mathbb N_0\), replace \(G_T\) by \(G_n^{[h]}=\sum_{j=0}^n(P_{jh}f-1)\). The same criterion holds and the minimum attained \(\mathbb E\tau\) is \(h\operatorname{ess\,sup}G^{[h]}\).
4. The real criterion does not imply the fixed-grid criterion for any \(h>0\). Already in dimension one, for \(0<p<1\) and \(0<\lambda\le1\), the equivalent law of density
\[
 f(w)=1-\lambda+\lambda\,|w(1)|^{-p}/\mathbb E|Z|^{-p},\qquad Z\sim N(0,1),
\]
has real optimal mean \(\lambda p/(2-p)\), while every realization on every fixed positive grid has infinite mean.

Here \(P_t\) is a positive contraction semigroup on \(L^1(\nu)\) preserving integrals and constants: \(\int \varphi P_tg\,d\nu=\int(\varphi\circ\theta_t)g\,d\nu\). It is strongly continuous, first for bounded continuous finite-cylinder functions by almost sure continuity of concatenation with a vanishing independent prefix, then for all L¹ functions by density and contractivity. Moreover \(P_tg\to\int g\,d\nu\) in L¹ as \(t\to\infty\): for a function of a finite initial segment this holds exactly once the fresh prefix contains the segment, and such functions are L¹ dense.

## 2. Finite integer-grid realization: explicit forward filling

Fix h, write \(P=P_h\). For any realization, a ν-null set cannot be hit by any of \(\theta_{jh}W\), \(j\ge0\), by countable subadditivity and stationarity; thus \(\mu\ll\nu\) is necessary. For sufficiency let \(a_0=1,\ d_0=f\). Iteratively stop density \(s_j=\min(a_j,d_j)\) at step j, set \(d_{j+1}=d_j-s_j\), and send the remaining density forward, so \(a_{j+1}=P(a_j-s_j)\). Implement this on W by fresh independent uniforms with stop probability \(s_j/a_j\) on the incoming paths; define the probability arbitrarily where \(a_j=0\). At each step \(a_j\) is the distribution density of the shifted state of those not previously stopped, and \(d_j\) is the residual target density.

If \(D=\{\lim_j d_j>0\}\) has positive measure, then \(s_j=a_j\) on D at every step. The stationary future shift \(\theta_h\) is ergodic (the independent h-block decomposition), so almost every W visits D, and every as-yet-unstopped path at such a visit is stopped, outside a null event. Thus the probability of never stopping is zero. But that probability equals \(\int \lim_j d_j\,d\nu\) by the mass balance and monotone convergence, contradicting positive measure. Hence the exit law is \(f\nu\), and the stop is finite. This direct exhaustion requires neither knowledge of a two-sided past nor a stopping time in the original Brownian filtration.

More strongly, if \(H_{-1}=0\) and \(H_j=\sum_{i\le j}(a_i-s_i)\) is cumulative continuing occupation, then
\[
 H_j=(1-f+P H_{j-1})_+ .                                                \tag{1}
\]
Indeed cumulative incoming density is \(1+P H_{j-1}\), and at a given state the cumulative stopped portion is the minimum of this and f by greedy filling. Thus \(H=\uparrow\lim H_j\) is pointwise the least nonnegative solution of \(f+H=1+P H\), allowing infinite occupation. Every realized delay, even without the greedy stopping rule or a finite expected delay, has such an occupation density: re-root each continuing state to get the next incoming density by applying P and sum the nonnegative measures. It therefore dominates H. In particular this scheme simultaneously minimizes every nonnegative additive state-cost charged at continuing lattice steps, not just mean length.

## 3. Exact lattice mean

For a finite mean realization, its continuing occupation density H belongs to L¹, and \(P H-H=f-1\), with \(\int H=\mathbb E\tau/h\). Iteration gives \(G_n^{[h]}=P^{n+1}H-H\to\int H-H\) in L¹. Hence the required essential sup is at most \(\mathbb E\tau/h\).

Conversely, assuming convergence with finite \(C=\operatorname{ess\,sup}G^{[h]}\), the function \(H_*=C-G^{[h]}\) is nonnegative, integrable, of mean C, and \(P H_*-H_*=f-1\) by applying P and telescoping. Thus the filling occupation in (1) is bounded by \(H_*\); its mean is at most C. Necessity proves equality and attainment.

## 4. Exact real mean

For an arbitrary possibly anticipating finite-mean realization let \(q\ge0\) be the occupation density
\[
 \int \varphi q\,d\nu=\mathbb E\int_0^\tau \varphi(\theta_s W)\,ds,
 \qquad \int q\,d\nu=\mathbb E\tau .
\]
This measure is absolutely continuous by stationarity at every deterministic s and Fubini, not by any adaptedness claim. For bounded Borel \(\varphi\), use the exact pathwise interval subtraction
\[
 \int_0^\tau[\varphi(\theta_{s+t}W)-\varphi(\theta_s W)]\,ds
 =\int_\tau^{\tau+t}\varphi(\theta_s W)\,ds-\int_0^t\varphi(\theta_s W)\,ds .
\]
Using the exit law and stationarity gives \(P_tq-q=G_t\) in L¹. By the transfer mixing above, \(G_t\to\int q-q\) in L¹, so \(\operatorname{ess\,sup}G\le\mathbb E\tau\). This necessity is for all couplings, not just rate-based constructions.

For sufficiency let \(C>\operatorname{ess\,sup}G\) and \(q=C-G\), bounded below by a positive constant, with mean C. The identity \(P_tq-q=G_t\) follows by integrating the semigroup and shifting the integral defining G; the term over [T,T+t] tends to zero in L¹ by mixing. Writing A for the L¹ generator of P, this identity gives \(q\in\mathcal D(A)\) and \(Aq=f-1\). Set \(\lambda=f/q\ge0\). It is integrable. Take independent mean-one exponential randomness, and stop at cumulative rate \(\int_0^t\lambda(\theta_s W)\,ds\) crossing that exponential. This integral is finite on every finite interval almost surely by stationarity and integrability.

For a bounded cutoff \(\lambda_M=\min(\lambda,M)\), the killed transfer semigroup \(P_t^{\lambda_M}\) is the \(L^1\) dual of the future-shift operator weighted by \(\exp(-\int_0^t\lambda_M(\theta_s w)\,ds)\). The semigroup property is by additivity of the integrals and \(\theta\)'s composition. Its generator is \(A-\lambda_M\), by the bounded multiplication perturbation/Duhamel formula; all these semigroups are positive \(L^1\)-contractions. Applying the generator identity to q gives
\[
 P_t^{\lambda_M}q
 =q-\int_0^t P_s^{\lambda_M}1\,ds
       +\int_0^t P_s^{\lambda_M}(f-\lambda_M q)\,ds.
\]
The last term has norm at most \(t\|f-\lambda_M q\|_1\to0\) by dominated convergence. Positivity on the left and monotone convergence of the killed weights (equivalently of their transferred nonnegative densities or paired measures) give \(\int_0^tP_s^\lambda1\,ds\le q\), then the same bound at infinity. This is exactly the continuing occupation density of the exponential stop. In particular the stop is finite a.s. with mean at most C. Its finite-time conditional hazard density gives exit density \(\lambda\int_0^\infty P_s^\lambda1\,ds\le \lambda q=f\); since the exit law has mass one, the density is exactly f.

Finally take \(C\downarrow C_*=\operatorname{ess\,sup}G\). Joint laws of \((W,\tau_C)\) are tight: the W marginal is fixed Wiener and the means are uniformly bounded. A weak limit has W marginal Wiener, finite delay, and by compact-open continuity of \((w,t)\mapsto\theta_t w\) has shifted future law \(\mu\). Lower semicontinuity of mean and the necessity bound show that its mean is exactly \(C_*\). This proves attainment even if the minimal q vanishes somewhere. In particular a finite-mean optimal joint law can always be used to prepend to a given X by a regular conditional distribution of the prefix and length given the future.

## 5. Examples and the anticipation distinction

For the power tilt in the statement, \(P_t f=1\) for \(t\ge1\). For \(0<t<1\) the nonconstant part is the convolution of \(|x|^{-p}\) with a Gaussian of variance t, evaluated at \(w(1-t)\) and divided by \(m_p=\mathbb E|Z|^{-p}\). It is maximized at zero: write the power as a layer integral of centered intervals, and each translated interval has its greatest Gaussian mass when centered. Thus \(G_T\) stabilizes at T=1 and
\[
  \operatorname{ess\,sup}G_1
   = \lambda\int_0^1(t^{-p/2}-1)\,dt
   = \lambda p/(2-p).
\]
For equality in the essential sup, take Brownian paths uniformly close to zero on [0,1], an event of positive probability for each tolerance, and use continuity of the Gaussian convolution for t>0 dominated by \(t^{-p/2}\) in the time integral. On every fixed grid the sum stabilizes too, but its j=0 term f is unbounded, while all other finitely many terms are at least −1. Hence no fixed grid has a finite mean for this law.

Even bounded positive densities can require infinite real mean. For example take \(r_j=4^j\), \(c_j=2^{-3j/2}/4\), and
\[
  f(w)=1+\sum_{j\ge1}c_j\,\mathrm{sgn}(w(r_j+1)-w(r_j)).
\]
Here \(1-\sum c_j\le f\le 1+\sum c_j\). With \(g_j\) the indicated sign, \(G^{(j)}=\int_0^\infty P_tg_j\,dt\) equals \(\int_0^{r_j}\mathrm{sgn}(w(s+1)-w(s))\,ds\) plus a term bounded by one (the overlap t∈[r_j,r_j+1]). Independent signs at distance at least one give \(L^2\) norm \(O(\sqrt{r_j}+1)\) uniformly for the truncated integrals as well. Thus \(G_T\to G=\sum_j c_j G^{(j)}\) in L¹. But \(G\) is unbounded above: condition on \(w|_{[0,L]}\) and take the positive-probability event all its full unit increments are positive, e.g. a sufficiently small uniform neighborhood of \(3s\) on [0,L]. Each term with \(r_j+1\le L\) then has conditional mean at least \(r_j-1\); all terms together outside that range have conditional mean at least \(-2\sum_j c_j\), since full increments beyond L have mean zero, the straddling part has length at most one, and the final overlap term is bounded by one. Since \(\sum_j c_j r_j=\infty\), the conditional means have no uniform upper bound, and neither does G. The Q7.5 prepending still exists almost surely finitely; it cannot have a finite mean.

For a genuine Brownian stopping time (even with independent initial randomness), strong Markov makes the shifted law Wiener, so nontrivial target changes necessarily use anticipation in the Brownian sense. Also if the allowed length takes values in a fixed countable set, a nontrivial prepend cannot be a deterministic Borel function of the given future. For each fixed t>0, under the resulting Wiener law the prefix of length t and the re-rooted future at t are independent, and the prefix has nonatomic law. Thus on \(\{\tau=t\}\) it cannot equal a prescribed measurable function of that future except on a null event. Sum over the allowed t>0; a deterministic rule that still works must have \(\tau=0\) a.s. and target Wiener. No necessity of auxiliary randomness for arbitrary nonlattice lengths is claimed.