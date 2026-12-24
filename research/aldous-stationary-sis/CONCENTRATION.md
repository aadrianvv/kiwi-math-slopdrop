# Stationary concentration and subsequential onset for weighted contact systems

Research draft, 15 December 2026. Companion to [the stationary-threshold counterexample and bounded-degree marked-local result](PROOF.md). The estimates here concern stationary two-state Markov systems with external activation, not a final-size or zero-field extinction statistic.

## 1. A graph-uniform variance bound

Let \(G\) have \(n\ge2\) sites, symmetric nonnegative weights \(w_{xy}=w_{yx}\) on \(x\ne y\), positive finite reset rates \(\mu_x\), and a uniform external activation rate \(\epsilon>0\). A directed arrow \(x\to y\) has rate \(\theta w_{xy}\); it activates \(y\) if \(x\) is active. All clocks are independent. Let \(Y(\theta,\epsilon)\) be the stationary active fraction and
\[
 K_\theta=\max_x \sum_{y\ne x}\theta w_{xy}.
\]
There are no separate bounds on degree, edge weights, or the reset rates. For every real \(T\ge0\),
\[
 \operatorname{Var}Y(\theta,\epsilon)
 \ \le\ \frac{2e^{2K_\theta T}}{n}+2e^{-\epsilon T}.
 \tag{1}
\]
In particular,
\[
 \operatorname{Var}Y(\theta,\epsilon)
 \ \le\ 4n^{-\epsilon/(2K_\theta+\epsilon)} .
 \tag{2}
\]
Taking an upper bound for \(K_\theta\) gives a uniform estimate on a bounded interval of \(\theta\) whenever total incident weight is bounded. Consequently \(\epsilon_n\log n\to\infty\) suffices for concentration about the mean on this whole class, including dense deterministic networks. No limit topology is invoked for (1) or (2).

### 1.1. Backward exploration and memory

To test a site \(x\) at time \(0\), reverse the time coordinate on \([-T,0]\) and reverse each arrow's direction. In these backwards coordinates, independent Poisson arrows \(y\to z\) have rates \(\theta w_{zy}=\theta w_{yz}\), and the two types of site marks keep their rates. The zero-field backward cluster \(C_t\) starts at \(\{x\}\), adds \(z\) when a reverse arrow \(y\to z\) occurs with \(y\in C_t\), and deletes a site at its reset mark. The flag \(F_t\) records whether a mark for external activation has occurred on \(C\) by backwards time \(t\). Continue \(C\) after the flag is set. Then \(F_T\) is the exact indicator when the system starts all inactive at time \(-T\); denote the resulting active fraction at \(0\) by \(Y_T\).

Couple to a stationary configuration at \(-T\) with the same subsequent clocks. Its indicator is at least the empty-start indicator, and a difference requires \(C_T\ne\varnothing\) and \(F_T=0\). On the former event the space-time volume of \(C\) before \(T\) is at least \(T\). Conditional on the arrow and reset marks the probability of no external mark there is at most \(e^{-\epsilon T}\). Averaging the site indicators gives
\[
 0\le Y-Y_T\le1,\qquad \mathbb E(Y-Y_T)\le e^{-\epsilon T}.
 \tag{3}
\]

### 1.2. The common and independent stopped generators

For one root also track the raw growing set \(A_t\), using the same reverse arrows but ignoring resets and external marks: every arrow from \(A_t\) adds its endpoint, and there are no deletions. Thus \(C_t\subseteq A_t\). A one-root exploration is the finite-state Markov chain \((A_t,C_t,F_t)\).

Now take roots \(x,x'\) and compare the two explorations in the common graphical environment to those in two independent copies. Let \(\sigma\) be the first intersection of their raw sets, with \(\sigma=0\) for equal roots. The stopped laws through \(\sigma\) in the common and independent systems are identical. Indeed at a state \(A\cap A'=\varnothing\), reverse arrows are acted upon by an exploration only when their reverse source is in its own raw set. The source ranges are disjoint, even when an unoriented edge has one endpoint in each raw set: its two directed clocks are independent. Reset and external clocks are consulted on the respective \(C,C'\), which are also disjoint. So every clock that changes the pre-hit joint state acts on one coordinate only, with precisely its independent-system rate. This includes the first arrow from one raw set into the other: its source is in just one raw set, so it changes that coordinate and may enter the collision set, but it does not simultaneously update the other coordinate. Consequently even the rates into the stopping set agree. Finite-state Markov chains stopped there are determined by this generator, which proves the claim and gives a coupling agreeing outside the event \(\sigma\le T\).

For two independent explorations from independent uniform roots \(U,V\), let
\[
 q_T(x,z)=\mathbb P_x(z\in A_T).
\]
Since a raw growth path from \((x,0)\) to \((z,T)\) allows waiting at every site, time reversal with reversal of every arrow gives \(q_T(x,z)=q_T(z,x)\). Here the reverse-arrow law agrees with the original one by symmetry of the weights. Raw growth is increasing. Its birth rate from a set \(A\) is at most \(K_\theta |A|\), so \(\mathbb E_z |A_T|\le e^{K_\theta T}\) by the generator and Gronwall's inequality. Therefore, in the independent system,
\[
 \begin{split}
 \mathbb P(\sigma\le T)
 &=\mathbb P(A_T(U)\cap A'_T(V)\ne\varnothing)\\
 &\le\sum_z\left(\frac1n\sum_x q_T(x,z)\right)^2
 =\frac1{n^2}\sum_z\bigl(\mathbb E_z|A_T|\bigr)^2
 \le \frac{e^{2K_\theta T}}{n}.
 \end{split}
 \tag{4}
\]
The upper bound is also valid when it exceeds one. In the finite graph the stochastic intensity bound and the directed clock model require only finite rates for each graph, not uniform boundedness across size.

For uniform \(U,V\) the expectation of the product of the two common-environment flags at time \(T\) is \(\mathbb E Y_T^2\), while under independence it is \((\mathbb E Y_T)^2\). Their difference is at most (4) by the stopped-law coupling. In particular \(\operatorname{Var}Y_T\le e^{2K_\theta T}/n\). Combine this with (3) and \(\operatorname{Var}(X+Z)\le2\operatorname{Var}X+2\operatorname{Var}Z\), using \(\mathbb E(Y-Y_T)^2\le\mathbb E(Y-Y_T)\), to obtain (1). Setting \(T=\log n/(2K_\theta+\epsilon)\) yields (2).

## 2. A constant threshold on an extracted subsequence under bounded total weights

Suppose \(G_n\) are deterministic weighted networks with
\(\sup_{n,x}\sum_{y\ne x} w_{xy}<\infty\). Assume the two bracketing regimes from Aldous's stationary SIS question, as stated in [§1 of the main note](PROOF.md): for all sufficiently slowly vanishing \(\epsilon_n\), the fractions at fixed \(\theta_*,\theta^*\) are respectively \(o_{\mathbb P}(1)\) and \(\gg_{\mathbb P}0\). Then every infinite subsequence of sizes has a further subsequence with a *constant* onset \(\theta_c\in[\theta_*,\theta^*]\): for each positive margin (when the lower parameter is in the domain), the fractions at \(\theta_c-\delta\) and \(\theta_c+\delta\) have the corresponding zero and bounded-away-from-zero behavior. On each extracted subsequence this holds for every sufficiently slowly vanishing field, with its lower envelope allowed to depend on that subsequence. No local weak convergence is assumed in this statement, and [the main counterexample](PROOF.md) rules out the resulting full-sequence claim.

To prove it, enumerate a countable dense set \((q_i)_{i\ge1}\) of positive rates, including both bracket endpoints. In the given infinite subsequence, extract a further subsequence \(J\) of sizes on which every
\[
 m_n(q_i,1/j)=\mathbb E Y_n(q_i,1/j)
\]
has a limit \(m(q_i,1/j)\), simultaneously for all \(i,j\ge1\), by countable diagonal extraction in \([0,1]\). Put \(h(q_i)=\inf_j m(q_i,1/j)\). It is nondecreasing in \(q_i\). Choose a further diagonal lower envelope on \(J\) as follows: for each \(j\) choose increasing \(N_j\ge j\) so the error at field \(1/j\) is at most \(1/j\) on all \(q_i\) with \(i\le j\), at sizes \(n\in J\) above \(N_j\). Write \(j(n)=\max\{j:N_j\le n\}\) and take
\[
 b_n=\max\{1/j(n),(\log(n+e))^{-1/2}\}\quad(n\in J)
\]
after a harmless finite beginning. For any \(\epsilon_n\downarrow0\) on \(J\) eventually at least \(b_n\), monotonicity in the field gives \(\liminf_{n\in J}m_n(q_i,\epsilon_n)\ge h(q_i)\) by comparison at \(1/j(n)\); comparison from above with every fixed \(1/j\) gives \(\limsup_{n\in J}m_n(q_i,\epsilon_n)\le h(q_i)\). Equation (2) gives \(Y_n(q_i,\epsilon_n)\to h(q_i)\) in probability, as \(\epsilon_n\log n\to\infty\).

At \(\theta_*,\theta^*\), compare with a field also slow enough for the original bracketing assumption. Such a field on \(J\) is obtained by taking the maximum of the two decreasing lower envelopes restricted to \(J\); extend the extracted envelope as a step function between successive sizes if a field sequence on all sizes is needed. It follows \(h(\theta_*)=0\) and \(h(\theta^*)>0\). Define
\[
 \theta_c=\inf\{q_i:h(q_i)>0\}.
\]
This belongs to \([\theta_*,\theta^*]\). For each fixed positive margin, choose dense-set comparison rates strictly between the lower parameter and \(\theta_c\) and between \(\theta_c\) and the upper parameter. Their \(h\)-values are respectively zero and positive, and stochastic monotonicity in \(\theta\) gives the asserted limits. The same lower envelope on \(J\) works for every such margin; no separate diagonalization by the margin is needed.

## 3. Full-sequence profile under a nonexplosive marked local limit

There is a separate extension of the positive result of the main note, with *no uniform bound on total weights in the finite networks*. Suppose the empirical marked rooted balls of deterministic networks converge locally in distribution to a locally finite random rooted marked graph \((G,o)\), with finite symmetric edge-weight and reset marks at each site/edge. Keep the discrete graph incidences in the marks/local topology (a limiting edge may have weight zero), and retain all reset and transition rates in the marks. Assume that on \((G,o)\) the raw graphical exploration with edge rates \(w_{xy}\), no resets and initial set \(\{o\}\), visits only finitely many sites in every finite time interval almost surely. This assumption implies the same at all fixed \(\theta\) by time scaling of the raw process; it is in particular satisfied when the total incident weight on the limiting rooted component is uniformly bounded. Finite reset rates in the graphs are taken positive so that their stationary laws with \(\epsilon>0\) are unambiguous.

Then for a common sufficiently slow class of fields on the *full sequence*,
\[
 Y_n(\theta,\epsilon_n)\xrightarrow{\mathbb P}
 h(\theta)=\mathbb E_{(G,o)}\mathbb P_{G,\theta}^{\{o\}}(
            \text{zero-field process survives forever})
 \quad\text{at every fixed }\theta>0.
 \tag{5}
\]
In particular the constant critical rate in the main note gives the conclusion under the bracketing assumption. This statement does not use the bounded-total hypothesis of §2 or the variance bound (2); the lower envelope can be slower than the quantitative one there.

For each fixed \(\theta,\epsilon,T,R\), the expectation of the indicator computed on a time-\(T\) radius-\(R\) ball with empty initial data is a bounded continuous function of that marked ball. The probability that the unrestricted backwards raw exploration exits that ball by time \(T\) is also a bounded continuous function of the marked radius-\((R+1)\) ball. Indeed, until first exit only these finitely many clocks are needed, and conditional on any fixed combinatorial ball the chance that two coupled rate-marked clock samples disagree by \(T\) is bounded by \(T\) times the sum of the rate differences. The exit probability therefore converges after averaging over a uniformly rooted vertex, by marked local convergence. Its limiting average tends to zero as \(R\to\infty\) for every fixed \(T\), by the hypothesis on the limiting raw process. The expectation comparison between the localized and stationary indicators is at most this exit probability plus \(e^{-\epsilon T}\), first on the finite networks and then on the limiting network. The latter term is the same memory bound as (3).

For the finite localized indicators, conditioning on their roots, sites farther apart than \(2R\) use independent clocks. The variance of their spatial average is at most
\[
 \frac{1}{n^2}\sum_{x\in G_n}|B_{G_n}(x,2R)|.
\]
For fixed \(R\) this tends to zero: rooted size \(|B(U_n,2R)|\) is tight by local convergence to finite balls, and \(\mathbb E|B(U_n,2R)|/n\le C/n+\mathbb P(|B(U_n,2R)|>C)\). Thus the localized spatial average converges in probability to the limiting localized expectation. Send \(R\to\infty\) at fixed \(T\), and then \(T\to\infty\). The comparison bounds show that at fixed \(\theta,\epsilon\), the stationary fraction converges in probability to
\[
 m_\infty(\theta,\epsilon)
   =\mathbb E_{(G,o)}\mathbb E_{G,\theta}^{\{o\}}[1-e^{-\epsilon A}],
\]
where \(A\) is zero-field backward-cluster time-volume, as in the main note. Nonexplosion on finite time intervals implies this volume is finite on extinction and infinite on survival, so \(m_\infty(\theta,\epsilon)\downarrow h(\theta)\) as \(\epsilon\downarrow0\).

To see the single slow class, enumerate positive rationals and all discontinuities of the monotone function \(h\), and include the bracket endpoints if given. For the first \(j\) enumerated rates choose increasing \(N_j\) so that for \(n\ge N_j\), the probability of deviation from \(m_\infty(\theta,1/j)\) by more than \(1/j\) is at most \(1/j\), simultaneously on those rates (one may take the individual bounds, or a union bound). For a sequence \(\epsilon_n\downarrow0\) with \(\epsilon_n\) at least \(1/j(n)\) eventually, where \(j(n)=\max\{j:N_j\le n\}\), stochastic comparison at \(1/j(n)\) gives the lower limit of \(Y_n(\theta,\epsilon_n)\) in probability at every listed \(\theta\). Comparison with each fixed \(1/j\) and then \(j\to\infty\) gives the upper limit. Rational monotone comparisons fill in all unlisted points. This proves (5), with no use of uniform time or space localization at a moving field.

### Scope of comparisons

Aldous's formulation is the stationary positive-field process, [Oberwolfach Report 57/2017, printed p.3435](https://ems.press/content/serial-article-files/46721?nt=1#page=9). The [main note](PROOF.md) distinguishes the separate SIR final-size and ordinary bond-percolation quantifier counterexamples. The finite-time empirical-measure/localization framework for broad classes of sparse graph jump systems is prior: e.g. [Ganguly–Ramanan, Theorems 4.7, 4.10–4.11 and Corollary 4.12](https://arxiv.org/pdf/2205.01587#page=18). Section 3 uses a contact-specific nonexplosion condition, the uniform positive-field memory bound, and the slow-field diagonal limit. It makes no claim to a new general finite-time hydrodynamic limit. Sections 1–2 instead have a graph-uniform quantitative estimate without sparsity or local convergence. [Jahnel–Lüchtrath–Mönch](https://arxiv.org/abs/2505.22471) study related locality principles for extinction and metastable density in the zero-field finite process, not the stationary measure used in (1)–(5).
