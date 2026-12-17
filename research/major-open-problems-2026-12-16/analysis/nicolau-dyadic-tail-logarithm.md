# The sharp tail logarithm for dyadic martingales

17 December 2026. Research draft, independently proof-checked.

**Theorem.** Let \(f\in L^1_{\rm loc}(\mathbb R)\) be real and \(M_n(x)=f_{I_n(x)}\) its averages over the half-open standard dyadic intervals of length \(2^{-n}\). Write \(Q_n(x)=\sum_{k>n}(M_k(x)-M_{k-1}(x))^2\). Almost everywhere this is finite, tends to zero, and
\[
 \limsup_{n\to\infty}\frac{|f(x)-M_n(x)|}{\sqrt{2Q_n(x)\log(1/Q_n(x))}}\ \le 1. \tag{1}
\]
Ignore indices \(Q_n=0\), at which the numerator is also zero almost everywhere. There is bounded real \(f\), supported on \([0,1]\), for which equality holds almost everywhere on \([0,1]\) and \(Q_n>0\) at all finite indices there. In particular \(\log(1/Q_n)\) cannot be replaced by \(\log\log(1/Q_n)\), and the limsup using the latter is infinite almost everywhere on \([0,1]\). A bounded periodic example gives infinity almost everywhere on \(\mathbb R\).

The first of Artur Nicolau's two questions in [Oberwolfach Report 49/2010, printed p. 2872](https://publications.mfo.de/bitstream/handle/mfo/3207/OWR_2010_49.pdf?isAllowed=y&sequence=1#page=60) asks whether the ratio with denominator \(\sqrt{Q_n|\log|\log Q_n||}\) stays bounded almost everywhere under local integrability alone. **The negative answer was already proved by Santosh Ghimire**, [2012 K-State Ph.D. thesis](http://hdl.handle.net/2097/13647), §3.3, pp. 50–59 ([readable thesis copy](https://www.academia.edu/89601753/The_law_of_the_iterated_logarithm_for_tail_sums)). His construction likewise repeats independent Rademacher trials and holds each path fixed for the rest of a stage after its first success. The present refinement is the sharp unconditional replacement \(\sqrt{2Q_n\log(1/Q_n)}\) and attainment of constant one, even by bounded \(f\). Section 2 uses this same first-success principle with trial counts optimized for Gaussian tails at the new scale and an extra predictable cap to ensure uniform boundedness. Section 1 is a different upper argument in realized quadratic-variation time with the grid proof structure of Lévy's Brownian uniform modulus. The positive iterated-logarithm bound under within-interval tail-square-function comparability in Ghimire's thesis Theorem 29 and [Acharya–Ghimire 2016, Theorem 1](https://www.nepjol.info/index.php/JACEM/article/view/16100/13051#page=2) uses a condition absent here. Their stopping-index Theorem 2 is not an all-index assertion. [Ghimire 2020, Lemma 3 and Inequality 2](https://thescipub.com/jmss/jmssp.2020.233.238.pdf) gives the standard dyadic exponential-square method and an essential-supremum-of-tail-square-function bound. Targeted searches found no prior statement of the sharp single-log bound with its attainment; this is not a claim of exhaustive priority.

## 1. Universal upper bound in the predictable clock

Work on one unit interval with normalized Lebesgue measure. Let \(\mathcal F_n\) be its level-\(n\) dyadic sigma-field, \(d_i=M_i-M_{i-1}\) and \(A_n=\sum_{i\le n}d_i^2\), \(A_0=0\). Given \(\mathcal F_{i-1}\), \(d_i\) takes opposite values of equal magnitude with equal probabilities, allowing zero. In particular \(A_i\) is already \(\mathcal F_{i-1}\)-measurable. The same conditional symmetry holds after multiplying an increment by any predictable indicator. Consequently, whenever the total sum of squared retained increments is at most the deterministic \(w>0\), their sum process \(Y\) obeys
\[
 \mathbb P(\sup_n |Y_n|\ge x)\le 2\exp(-x^2/(2w)). \tag{2}
\]
Indeed, for each sign the process \(\exp(\lambda Y_n-\tfrac12\lambda^2\sum_{i\le n}(\Delta Y_i)^2)\) is a nonnegative supermartingale starting at one, by \(\cosh t\le e^{t^2/2}\). Stop at the first threshold crossing in a finite horizon, optimize \(\lambda=x/w\), let the horizon grow, and sum the two signs.

Fix \(0<\eta<1\), \(0<\delta<1\), and one scale \(q\in(0,1)\). For integer \(j\ge0\) put \(u_j=j\delta q\) and \(\tau_j=\inf\{n\ge0:A_n\ge u_j\}\), with value \(\infty\) if the set is empty. For \(w_i\in\{\delta q,(1+\delta)q\}\) use the localized process
\[
 Y^{j,w_i}_N=\sum_{k\le N}{\bf1}_{\{\tau_j<k,\ A_k\le u_j+w_i\}}d_k .
\]
Its indicator is predictable; no increment that causes an overshoot at \(\tau_j\) is counted. If there are any counted increments their squared sum telescopes from \(A_{\tau_j}\ge u_j\) to a value \(\le u_j+w_i\). If there are none, the sum is zero. Thus (2) with \(w=w_i\) bounds the probability that the corresponding supremum exceeds \((1+\eta)\sqrt{2w_i\log(1/q)}\) by \(2q^{(1+\eta)^2}\).

For \(A_n\le R\) only \(1+\lfloor R/(\delta q)\rfloor\) indices \(j\) are needed. Sum the two probability bounds over those deterministic indices and then over \(q=(1+\delta)^{-l}\), \(l\ge1\). The sum is finite since \((1+\eta)^2>1\). Almost everywhere both localized suprema obey their bounds simultaneously for all these \(j\) at all sufficiently small grid scales. For any \(m\ge n\) with \(A_n\le R\) and \(A_m-A_n\le q\), take \(j=\lfloor A_n/(\delta q)\rfloor\). Then \(\tau_j\le n\), \(A_n\le u_j+\delta q\), \(A_m\le u_j+(1+\delta)q\), and
\[
 |M_m-M_n|\le |M_m-M_{\tau_j}|+|M_n-M_{\tau_j}|
 \le (1+\eta)(\sqrt{1+\delta}+\sqrt\delta)\sqrt{2q\log(1/q)}. \tag{3}
\]
Indeed each summand of the difference in question is included in its corresponding localized process between its anchor and the indicated time. The bound holds for all such pairs at once, not merely all fixed deterministically chosen pairs. Taking a countable intersection over integer \(R\) and over \(\eta,\delta\downarrow0\) is valid.

The dyadic differentiation theorem gives \(M_n\to f\) almost everywhere. For completeness, finite \(A_\infty\) on the convergence event follows by elementary localization: for each large integer \(R\), keep increments until an earlier absolute value \(|M_j|\) exceeds \(R\), or until a predictably known magnitude \(|d_i|\) exceeds \(2R\), whichever would first violate these conditions. The latter increment is omitted; any completed increment from \(|M_{i-1}|\le R\) has magnitude at most \(2R\). The resulting martingale is bounded by \(3R\) when \(|M_0|\le R\), so orthogonality makes its total square sum integrable. On a path with \(\sup_n|M_n|\le R\) no increment is removed, since \(|d_i|\le2R\). The convergence event is covered by these events up to a null set.

Now \(Q_n=A_\infty-A_n\downarrow0\). In (3) take \(R>A_\infty\), \(m\to\infty\), and choose the nearest grid \(q\ge Q_n>0\), so \(q/Q_n<1+\delta\). The ratio of the two logarithms tends to one. Sending \(\eta,\delta\) to zero gives (1). Countably many unit dyadic intervals cover \(\mathbb R\). The same proof actually gives a uniform small-clock-increment modulus for all pairs of finite times, on every path with finite total clock.

## 2. A bounded example attaining one

Use independent dyadic signs. Partition their indices into deterministic consecutive stages \(k=1,2,\ldots\). A stage will have \(N_k\) independent trials of \(m_k\) signs each. Put \(\epsilon_k=1/(k+2)\), \(q_0=1\), and choose \(0<q_k<q_{k-1}/2\), \(N_k=\lceil q_k^{-1+\epsilon_k}\rceil\), so small that \(q_k<e^{-1}\) and
\[
 v_k:=N_k q_k\le 2^{-4k}q_{k-1}^{\,2},\qquad
 N_k\,\frac{\mathbb P(Z>x_k)}2\ge k^2,\quad
 x_k=(1-\epsilon_k)\sqrt{2\log(1/q_k)},\quad Z\sim N(0,1). \tag{4}
\]
For each fixed \(k\) these are compatible as \(q_k\downarrow0\): \(N_k q_k\to0\) and the normal lower tail estimate \(\mathbb P(Z>x)\gtrsim(1+x)^{-1}e^{-x^2/2}\) makes the second product diverge, since \(1-\epsilon_k-(1-\epsilon_k)^2>0\). The elementary lower tail bound follows by integrating on \([x,x+1/(1+x)]\), \(x\ge0\). Then choose \(m_k\) large enough that the independent Rademacher normalized \(m_k\)-term sum exceeds \(x_k\) with probability at least \(\mathbb P(Z>x_k)/2\), using the classical central limit theorem at this fixed threshold. Enlarge \(m_k\) if necessary to have \(a_k=\sqrt{q_k/m_k}\le h_k=2^{-k}\sqrt{q_{k-1}}\).

An active increment in stage \(k\) is \(a_k\) times the next sign. Stop taking nonzero increments in the stage at the first of two events: a completed trial whose sum of increments exceeds \(\sqrt{q_k}\,x_k\), or a stage partial sum whose absolute value exceeds \(h_k\). In either case the increment through that event is taken, and all remaining increments in that stage are zero. Whether an increment is active depends only on preceding signs; hence this prescription, reset at every deterministic stage boundary, gives a dyadic martingale. Every stage partial sum has absolute value \(\le h_k+a_k\le2h_k\), so the martingale converges uniformly, and its limit \(f\) is bounded with \(M_n=\mathbb E(f\mid\mathcal F_n)\). Extend \(f\) by zero outside the unit interval, or periodically for the whole-line variant.

To analyze a good stage, run its full, unstopped independent walk on the same signs. Its total variance is \(v_k\). By the maximal inequality for the square submartingale, the probability its partial sums ever exceed \(h_k\) in absolute value is at most \(v_k/h_k^2\le 2^{-2k}q_{k-1}\). Independently of this estimate (no conditioning on the cap event is needed), the probability none of the \(N_k\) full-walk trials succeed is at most \(e^{-k^2}\), using trial independence and (4). Both series are summable. Almost surely all sufficiently large stages therefore contain a first success and the cap never affects the stage before that success. Let \(n_k\) be the index just before its first successful trial; this is a retrospective witness, not a stopping time. That trial contributes at least \(\sqrt{q_k}\,x_k\) and contributes exactly \(m_k a_k^2=q_k\) to the square sum. No other increments in this stage follow. The subsequent stages have absolute net contribution at most
\[
 \sum_{\ell>k} 2h_\ell\le 2^{1-k}\sqrt{q_k}
\]
and total squared increments at most \(\sum_{\ell>k} v_\ell\le q_k^2\sum_{\ell>k}2^{-4\ell}=o(q_k)\) deterministically. Thus \(Q_{n_k}=q_k(1+o(1))\), and the quotient on the left of (1) at \(n_k\) is bounded below by \(1-\epsilon_k-o(1)\). The indices go to infinity; the infinitely many success trials also make \(Q_n>0\) at every finite index almost everywhere in the unit interval. Together with (1), this proves equality. The ratio between the logarithm and iterated-logarithm normalizers diverges along the same sequence.