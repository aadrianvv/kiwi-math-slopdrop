# Compactness itself can fail for an Aldous–Towsner limit

Research companion to the [main theorem](GENERAL-MEASURES.md), December 2026. The main theorem gives a Polish strong-Feller model; the following example explains why its state space cannot in general be required to be compact. This is a scoped negative result, not an obstruction to a complete separable Feller model on the canonical quotient.

**Theorem.** There is a bounded, normalized sequence of finite continuous-time reversible chains with **uniform** stationary measures and a density-array limit such that no compact metrizable realization of that limit has a stochastically continuous Feller transition semigroup, even in the weak sense of preserving continuous functions at positive times. State labels and null-state augmentations are arbitrary in the competing realization.

Here “bounded, normalized” is as in [Towsner, Definitions 2.4–2.5](https://arxiv.org/pdf/1404.3815v3#page=3): the heat trace at time 1 is 2, and all positive-time traces are bounded in the sequence. The question in [Aldous, slides 18–20](https://www.stat.berkeley.edu/~aldous/Talks/OP2018.pdf#page=20) in fact only asks for complete separable and Feller, which is compatible with this example. An instantaneous mixture at an entrance boundary is a classical type of issue in Ray compactifications; the point here is that it is forced for this particular density-array limit inside the uniformly stationary finite-chain framework.

## 1. The infinite model and its two-point entrance law

Take the countable state space \(\{0,1,2,\ldots\}\) with \(\pi_0=\pi_1=1/4\) and \(\pi_i=2^{-i}\) for \(i\ge2\). For each leaf \(i\ge2\), jump to each of 0 and 1 at rate \(i/2\). From either center jump to \(i\) at rate \(2i\,2^{-i}\). Between centers use rate 1 in both directions. All unspecified jumps are zero. The rates satisfy detailed balance, all exit rates are finite, and the chain is conservative: infinitely many jumps would entail infinitely many visits to the two centers, whose holding rates are fixed finite constants. Denote the transition probabilities by \(P_t\). Both centers have exit rate \(1+\sum_{i\ge2}2i\,2^{-i}=4\).

Let \(q=\tfrac12(\delta_0+\delta_1)\). For every fixed \(t>0\),
\[
P_t(i,\cdot)\longrightarrow qP_t \quad\hbox{in total variation as } i\to\infty.
\tag{1}
\]
Indeed the first jump from \(i\) occurs after an exponential time of parameter \(i\) and lands at the law \(q\). The probability of no jump by time \(t\) vanishes. The terms \(qP_{t-s}\) for \(s\downarrow0\) converge in total variation to \(qP_t\), since \(q\) is supported on finite-rate states and the semigroup is contractive (for \(s<t\), compare \(qP_{t-s}\) with \((qP_s)P_{t-s}\)). This proves (1).

## 2. Finite trace, and an actual uniformly stationary approximation

Conjugate the positive generator \(-Q\) on \(L^2(\pi)\) to ordinary \(\ell^2\) by multiplying coordinates by \(\sqrt{\pi_i}\). It is a self-adjoint diagonal operator of diagonal \(4,4,2,3,4,\ldots\), plus a bounded finite-rank self-adjoint matrix; the center-to-leaf off-diagonal entries in absolute value are \(i\sqrt{2^{-i}}\), an \(\ell^2\) sequence. To verify that this self-adjoint operator is the generator of the displayed chain, finite support functions belong to the generator domain and its pointwise rate derivative is the generator on them: bounded functions have jump difference bounded in absolute value by \(2\|f\|_\infty\) times the exit rate times the elapsed time; the exit rate is in \(L^2(\pi)\). The pointwise derivative on finite support functions then gives an \(L^2\) derivative by dominated convergence. Finite support is a core for the diagonal operator and remains so under the bounded perturbation. The reversible Markov generator is self-adjoint, so agrees with this closure. The min–max principle gives eigenvalues at least \(k-O(1)\) in increasing order. In particular \(G(t)=\operatorname{tr}P_t\) is finite at each positive time, tends to infinity at zero and to 1 at infinity, and is strictly decreasing and continuous, because zero is a simple generator eigenvalue and all other eigenvalues are positive. Thus \(G(\tau)=2\) at a unique \(\tau>0\).

For \(N\ge2\), truncate to states \(0,\ldots,N\), retaining rates between them, and let \(\pi^N\) be the restricted stationary probability vector renormalized by \(1-2^{-N}\). Couple the truncated and infinite chains from any one of these states by suppressing jumps from a center to \(i>N\). Their chance of disagreement by any fixed time \(T\) is at most \(T\sum_{i>N}2i\,2^{-i}\). This also proves convergence for times tending to a strictly positive time, by the same total-variation time continuity for a fixed starting state. The traces of the truncated chains converge to \(G(t)\) for every \(t>0\): in ordinary \(\ell^2\), pad the truncated positive generator by the purely diagonal tail \(i>N\). The padded operator differs from the original by \(o(1)\) in operator norm, since the center exit-rate correction tends to zero and the removed center-to-leaf vector has \(\ell^2\) norm tending to zero. Its eigenvalues hence converge at each fixed index by min–max and have the same uniform linear lower bound. Dominated summation of exponentials proves trace convergence, after subtracting the vanishing trace of the padding.

Blow up every state \(i\le N\) into \(c_i=2^N\pi_i\) copies. Their total is \(n_N=2^N-1\), and \(c_i/n_N=\pi_i^N\). From a copy of \(i\) to each copy of \(j\ne i\) use rate \(Q^N(i,j)/c_j\). These microscopic rates are symmetric, as \(c_iQ^N(i,j)=c_jQ^N(j,i)\). Inside a fiber use the generator \(N^2(\mathrm{average}-\mathrm{identity})\). The macro subspace has the truncated original generator; on the zero-average subspace of fiber \(i\) each eigenvalue of the positive generator is \(N^2+q_i^N\), with multiplicity \(c_i-1\), where \(q_i^N\) is the macro exit rate. Thus the added contribution to each positive-time heat trace is at most \(n_N e^{-N^2 t}\), which vanishes. If \(\tau_N\) is the time at which the microscopic trace is 2, then \(\tau_N\to\tau\) by monotonicity and pointwise trace convergence evaluated at \(\tau\pm\eta\). Rescale time by \(\tau_N\). The resulting finite chains are uniform reversible and normalized, and are bounded since their positive-time heat traces converge to \(G(\tau t)\): squeeze between the limits at \((\tau-\eta)t,(\tau+\eta)t\).

For their full density arrays, from copy \(a\) of \(i\) to copy \(b\) of \(j\), the transition density at time \(s\) before rescaling is
\[
\frac{P^N_s(i,j)}{\pi^N_j}
+\mathbf1_{\{i=j\}} n_N e^{-(N^2+q_i^N)s}
         \left(\mathbf1_{\{a=b\}}-1/c_i\right).
\tag{2}
\]
The error tends uniformly to zero at every fixed positive rescaled time (since \(\tau_N\to\tau>0\)). The macro indices of stationary independent samples have law \(\pi^N\) and converge jointly in law to iid \(\pi\). The macro kernels for fixed indices converge by the coupling above. By restricting to finitely many indices of arbitrarily large \(\pi\)-mass one deduces convergence of every finite array and every finite set of positive times, diagonals included, to the density array of \(p_t(i,j)=P_{\tau t}(i,j)/\pi_j\).

## 3. No compact Feller realization, even with freely relabeled atoms

Suppose first that a compact metric model with stochastically continuous semigroup \(S_t\) realizes these stationary atomic transitions modulo null-state changes. Its stationary support contains pairwise distinct embedded states \(x_i\) of masses \(\pi_i\). In that state space compactness gives a subsequence of \(x_i\), for \(i\ge2\), tending to some point \(x_*\). Use (1) after the deterministic time change \(\tau\). For any continuous \(f\) and any \(t>0\) at which the transitions agree on the embedded states,
\[
S_t f(x_*)=\tfrac12(S_t f(x_0)+S_t f(x_1)).
\tag{3}
\]
This follows by continuity of \(S_t f\) and total variation convergence in (1), which is unaffected by a relabeling. Letting \(t\downarrow0\) through rational times in (3), stochastic continuity would imply
\(f(x_*)=(f(x_0)+f(x_1))/2\) for every continuous \(f\). Continuous functions distinguish probability measures on a compact metric space, so this would make a point mass equal to the nontrivial average of two distinct point masses, impossible.

For completeness the same obstruction applies if the alternate realization is only asked to reproduce the **density array**, not specified state labels. For iid stationary samples \(\xi_i,\xi_j\), equality of their rational-time density rows can be read from the array. For a fixed rational \(t>0\), by the conditional strong law,
\[
\lim_{m\to\infty}\frac1m\sum_{\ell=1}^m
     |p_t(\xi_i,\xi_\ell)-p_t(\xi_j,\xi_\ell)|
=\|p_t(\xi_i,\cdot)-p_t(\xi_j,\cdot)\|_1
\]
almost surely; omit the finitely many \(\ell=i,j\) if desired. Countably many pairs and times may be considered simultaneously. In any stochastically continuous realization, equal rows at all positive rational times imply the same sampled state by \(S_t(\xi,\cdot)\Rightarrow\delta_\xi\). Conversely, identical states have identical rows. Therefore the equivalence relation of being the same sampled state is recovered from the array. Its classes have the empirical limiting frequencies of the stationary atom masses. In the displayed limit every sample belongs to a positive-frequency class; an alternate realization with nonatomic stationary mass would instead have singleton sample classes from that mass, which the same array rules out. In a coupling with identical arrays, match the atoms by the sample equivalence classes in one realization and the other. Rational-time transition probabilities between atoms are the array entries multiplied by the target atom's mass, so are matched under that relabeling. For each rational \(t\) these identities hold at every atom (none has measure zero). This suffices for (3) and the contradiction. Additional stationary-null points have no effect on it.
