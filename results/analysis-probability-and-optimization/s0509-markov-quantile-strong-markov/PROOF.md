# The unique minimum-action Markov-quantile process need not be strong Markov

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

**Target and filtration.** Boubel and Juillet, [*The Markov-quantile process attached to a family of marginals*, J. Éc. polytech. Math. 9 (2022), §5.5.4, p. 60](https://juillet.perso.math.cnrs.fr/papers/BouJui_JEP.pdf#page=61), ask whether the Markov-quantile process is always strongly Markov and whether the strong Markov property characterizes it for finite-energy curves. With the usual completed, right-continuous natural filtration, both answers are negative: even a compactly supported, stochastically increasing Lipschitz curve in \(\mathcal P_2(\mathbb R)\) can have exactly one minimum-action superposition, and that superposition is the Markov-quantile process but is not strong Markov.

The underlying process, waiting an exponential time at zero and then moving at speed one, is the classical Markov/non-strong-Markov example, attributed to Sharpe's *General Theory of Markov Processes*, Exercise 6.17, in [this 2010 discussion](https://mathoverflow.net/a/43840), and explicitly given in [Neeman's notes, §3.3.1](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Joe_Neeman/introduction.pdf#page=9). Boubel–Juillet's own [Example 5.4, p. 56](https://juillet.perso.math.cnrs.fr/papers/BouJui_JEP.pdf#page=57) also uses an exponential holding mechanism in a different, nonunique-action-minimizer example. The additional points here are the quantile identification and uniqueness of the finite-energy minimizer, with the filtration convention explicit. The stopping time used below need not be a stopping time of the uncompleted, non-right-continuous coordinate filtration. No assertion about an exclusively raw-filtration version of their question is made.

## 1. The Markov-quantile law

Let \(U\) have the rate-one exponential law, and set \(X_t=(t-U)_+\) for \(0\le t\le1\). The one-time marginals are
\[
 \mu_t=e^{-t}\delta_0+\mathbf 1_{(0,t)}(x)e^{x-t}\,dx.
\]
Their quantile function is \(q_t(v)=(t+\log v)_+\) for \(0<v<1\). Since \(e^{-U}\) is uniform, the same \(U\) at every time gives precisely the quantile process. Its paths are nondecreasing and 1-Lipschitz; the common coupling consequently makes \(t\mapsto\mu_t\) stochastically increasing and 1-Lipschitz in \(W_2\). If the index is all of \(\mathbb R\), extend the paths and the curve constantly before 0 and after 1.

For \(0\le t\le1\), the raw natural past equals \(\sigma(X_t)\): positive \(X_t\) gives \(U=t-X_t\) and the whole past, while on \(X_t=0\) the whole past is zero. Hence \(X\) is Markov at deterministic times. Equivalently, within the active time interval its transition is deterministic drift from positive states, and from zero the residual wait is again rate-one exponential. By [Boubel–Juillet, Remark 1.8(b), p. 5](https://juillet.perso.math.cnrs.fr/papers/BouJui_JEP.pdf#page=6), a quantile process already Markov is its Markov-quantile process. The continuous path representative is unique in law because rational-time coordinates determine a continuous path.

The deterministic-time Markov property survives usual augmentation. Indeed, a raw past measurable event at time \(s\) is constant on the unrevealed atom \(\{U\ge s\}\). If an event belongs to every completed past at \(t+1/n\) for sufficiently large \(n\), its almost-sure constants on the nested atoms \(\{U\ge t+1/n\}\) agree, and therefore it is constant almost surely on \(\{U>t\}\). On \(\{U<t\}\), \(X_t\) already reveals \(U\). Since \(U=t\) is null, the completed natural past at \(t<1\) is thus right-continuous modulo null sets.

## 2. The stopping-time failure

In the usual augmentation, \(\tau=U\wedge(1/2)\) is a bounded stopping time: for \(t<1/2\), \(\{U\le t\}\) equals the union of \(\{X_t>0\}\) and the null event \(\{U=t\}\). On \(E=\{\tau<1/2\}\in\mathcal F_\tau\), with positive probability, \(X_\tau=0\) but \(X_{\tau+1/4}=1/4\). Consequently
\[
 \mathbb P(X_{\tau+1/4}=0\mid\mathcal F_\tau)=0
 \quad\text{on }E .
\]
At each deterministic \(t<1/2\), the transition from \(0\) for the same lag gives instead
\[
 P_{t,t+1/4}(0,\{0\})
    =\mathbb P(U\ge t+1/4\mid U\ge t)=e^{-1/4}.
\]
This value is forced at every such \(t\), not merely almost every \(t\), because \(\mu_t(\{0\})>0\). Thus no versions of the deterministic-time kernels permit their use at this stopping time. This contradicts the standard time-inhomogeneous strong Markov identity, equivalently the Markov identity at stopping times after adjoining the deterministic clock, as well as the time-homogeneous kernel identity within the active interval.

## 3. Uniqueness at minimum action

Use the energy convention of [Boubel–Juillet, *On absolutely continuous curves in the Wasserstein space over \(\mathbb R\)*, Proposition 2.3 and Remark 2.6](https://juillet.perso.math.cnrs.fr/papers/BouJui2_acceptee.pdf#page=5): the action of a path law is \(\mathbb E\int_0^1 |\dot Y_t|^2\,dt\), with a finite value only for a law concentrated on absolutely continuous paths of square-integrable speed. Let \(Y\) have the stated marginals and finite action. By continuity and the rational-time marginals it is nonnegative at all times almost surely and \(Y_0=0\). The derivative of an absolutely continuous real function is zero almost everywhere on its zero set. Fubini and absolute continuity give, for almost every \(t\),
\[
 \mathbb E\dot Y_t=\frac d{dt}\,\mathbb EY_t
 =\frac d{dt}(t-1+e^{-t})=1-e^{-t}
 =\mathbb P(Y_t>0).
\]
Writing \(p_t=1-e^{-t}\), Cauchy–Schwarz on the nonzero set gives \(\mathbb E\dot Y_t^2\ge p_t\). The integral lower bound is \(\int_0^1p_t\,dt=e^{-1}\); it is attained by \(X\), whose derivative is \(1_{\{t>U\}}\). The marginal curve has the same energy: in the one-dimensional quantile isometry into \(L^2(0,1)\), its derivative is \(1_{\{v>e^{-t}\}}\) at almost every \(t\).

Equality forces \(\dot Y_t=1_{\{Y_t>0\}}\) jointly almost everywhere by the equality case of Cauchy–Schwarz (equivalently, the expected integral of the squared difference is zero). Pathwise, this implies nondecreasing paths identically zero up to some \(D\in[0,1]\) and equal to \(t-D\) afterwards, with \(D=1\) for the all-zero path. The marginals give \(\mathbb P(D\ge t)=e^{-t}\) for \(0<t\le 1\), uniquely specifying \(D\) as a rate-one exponential time censored at 1. This is exactly the law of \(X\). In particular there exists no strong Markov finite-action minimizer for this curve, even though its Markov-quantile process is the unique minimizer without any Markov constraint.
