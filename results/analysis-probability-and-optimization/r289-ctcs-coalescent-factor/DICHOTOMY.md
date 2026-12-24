# Addendum: activity and symmetry obstructions for general binary fragmentations

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r289.md)

Proposed proof. The review is internal, not peer review or formal verification.

This companion to [*A one-way path factor from the critical beta-splitting tree to the beta coalescent*](PROOF.md) is separate from the CTCS result. Its notion of a factor and its clocks are those of that paper. In particular causality is in the completed natural filtration, and the factor uses no auxiliary randomness.

Consider a homogeneous, conservative binary fragmentation $F$, with no erosion. Its dislocation intensity in the **smaller mass fraction** is a nonzero measure $\nu$ on $(0,1/2]$ satisfying $\int x\,\nu(dx)<\infty$. At such a split a fraction $x$ of the parent mass goes to one daughter, the rest to the other, by independent paintbox assignments. In other words, along a fixed label the points $(s,x)$ have intensity $ds\,\nu(dx)$ and the retained daughter is chosen by its relative mass. This is equivalent to specifying on each finite clade of size $m$ the rate of a particular unordered bipartition of sizes $k,m-k$ as
$$
\int \left(x^k(1-x)^{m-k}+(1-x)^k x^{m-k}\right)\nu(dx).
$$
Use the same finite $\Lambda$ on $(0,1)$, dust assumption and notation $\gamma(dp)=p^{-2}\Lambda(dp)$, $f(p)=\min(p,1-p)$ as in the main theorem.

**Theorem.** A deterministic, causal, permutation-equivariant factor to the full $\Lambda$-coalescent whose singleton set is a whole clade at every time exists if and only if all three conditions hold:
$$
f_\#\gamma=\nu,\qquad \nu((0,1/2])=\infty,\qquad \nu\{1/2\}=0.
$$
The first condition parallels Pitman–Winkel's scalar Markovian embedding theorem as explained in the main paper. The other two are obstructions to the deterministic labeled problem.

## 1. Folding and sufficiency

The proof of necessity of folding in §3 of the main paper is unchanged: along a fixed label the smaller fraction, now allowing ties, has compensator $ds\,\nu(dx)$. Use the same predictable least-surviving-label selector.

For sufficiency suppose the three conditions hold. The reference peeled intensity replaces $dp/p$ by
$$
\int g(p)\gamma_0(dp)=\int\big[(1-x)g(x)+xg(1-x)\big]\nu(dx)
$$
for nonnegative measurable $g$. It folds to $\nu$ and $\int p\,\gamma_0(dp)=2\int x(1-x)\nu(dx)<\infty$. The same finite-rate integral on the ghost restriction verifies the Poisson representation, including conditional independence of side evolutions. The absence of a balanced split allows the same hierarchy order. With $h=d\gamma/d\gamma_0$, the relation
$(1-x)h(x)+xh(1-x)=1$ holds $\nu$-almost everywhere by folding, and $\int|h-1|\,d\gamma_0<\infty$ follows as before since the upper halves are finite. The weighted ray and terminal averaging proofs of §4 are identical.

Two small replacements allow atoms away from $1/2$ in the deterministic seed argument. First, the ghost mass at any fixed positive elapsed time has no atoms. Indeed its negative logarithm is a sum of positive jumps with infinite Poisson intensity. Split off $m$ independent Poisson components of intensity $\log 2$ each (split atoms by independent thinning if needed). In law each component contributes an independent fair Bernoulli times a positive variable of the conditional nonzero law, independently of the rest. Given the positive variables and the remainder, any fixed sum corresponds to an antichain of subsets. By Sperner's bound its probability is at most $2^{-m}\binom{m}{\lfloor m/2\rfloor}$; let $m\to\infty$. The largest-clade-mass CDF therefore yields a uniform as in (3). Second, ties for largest peel on the previous time slab can be settled by the earliest time in that finite tie. There are infinitely many points and only finitely many exceeding any positive cutoff. Consequently all of §5, including the summable entrance comparison and the independent secondary arrays, applies.

## 2. Finite activity cannot supply the marks

Now let $\lambda=\nu((0,1/2])\in(0,\infty)$ and assume folding, as otherwise there is already no factor. The coalescent singleton history reveals its first two loss times $T_1,T_2$, fractions $p_1,p_2$ and sets of labels lost at each time. In the Poisson construction the gap $G=T_2-T_1$ is exponential of rate $\lambda$ and independent of $p_2\sim\gamma/\lambda$. Conditional on this entire singleton record through the second loss, the first secondary block joins the second one with probability $p_2$, since those flags are independent of primary assignments given the points. Denote the joining indicator by $J$. Thus any prediction of $J$ from this record makes an error on $\{G\le\varepsilon\}$ with probability at least
$$
(1-e^{-\lambda\varepsilon})\,\mathbb E[\min(p_2,1-p_2)]=\Theta(\varepsilon).
$$

On the asserted ray coupling the first CTCS-style input split must be at $T_1$. Unless an extra input split has occurred, the singleton record gives the **entire input** through $T_2$: split off the first lost set at $T_1$, then split off the second from the remainder at $T_2$. Hence a deterministic causal factor supplies a predictor from exactly the data just conditioned on. For rigor, complete this reconstructed input by freezing after $T_2$. Evaluate the deterministic through-time rules for the two lost sets' least labels at decreasing dyadic times strictly above $T_2$, and use the eventual joining indicator if it exists, a default otherwise. Choose Borel versions at these countably many dyadic times. When there was no extra split, the assumed inputs agree through these times eventually, since the finite-activity input has a positive gap to its next event; the output also has a positive gap. Thus this prediction is correct except possibly when there was an extra input event.

On $\{G\le\varepsilon\}$ an extra event requires at least two further global input splits in the $\varepsilon$ after the very first split. The successive global waiting times there have rates $2\lambda,3\lambda$, so the probability is $O(\varepsilon^2)$. This contradicts the preceding lower bound. This argument does not require equivariance; conditioning on the whole observed singleton record is essential.

## 3. A balanced split cannot be oriented equivariantly

Suppose $\nu\{1/2\}>0$. Fix an ordinary label $l$ and the $k$th balanced split time $\tau$ on its ancestral line, $k\ge1$. The time is a stopping time of the input: the labeled history reveals the clade of $l$ and relative losses, and a balanced split is a loss $1/2$. Such points have finite positive rate. Let $B$ be the pre-split clade of $l$. Conditional on the pre-split history together with $\tau$ and the fact of this balanced split, the assignment to the two daughters can be made by independent fair bits on $B$, erasing their names. This is the fixed-label Poisson construction: choosing a fresh fair name for the daughter of $l$ makes the bits independent also for $l$. No other clade has a simultaneous split, as is seen on countably many label histories using independent side evolutions. In particular the entire input history through $\tau$ is given by the pre-split data and these fair bits.

We spell out why causality at deterministic times suffices here. The history through $\tau$ generates a sigma-field $\mathcal H$, including $\tau$. The future, conditionally on $\mathcal H$, is fresh independent fragmentation in the current clades: use the Poisson construction along $l$ at its $k$th balanced point and the independent side processes, or the strong Markov property. In the former verification the split time is determined on the line of $l$, independently of the internal side evolutions. The sigma-field of input histories through $\tau+1/n$ decreases to $\mathcal H$ modulo null sets. Indeed for any bounded future cylinder observing finitely many labels at fixed positive offsets from $\tau$, its conditional expectation given history through $\tau+1/n$ is, for large $n$, the finite-chain transition formula starting from the restriction at $\tau+1/n$ with the first offset reduced by $1/n$. This converges to the conditional expectation given $\mathcal H$ by right continuity and continuity of finite-chain transitions. Multiplying by bounded $\mathcal H$-measurable functions and using a monotone class proves the sigma-field assertion. Evaluating the deterministic output at dyadic times rounding $\tau$ strictly upward and taking right limits on each finite restriction therefore makes the output at $\tau$ measurable in $\mathcal H$. Its singleton set $S_\tau$ is measurable there too.

Fix the pre-split data. Finite permutations supported inside $B$ fix the pre-split history; they act only by permuting the assigned bits on the new split. By equivariance, the event that $S_\tau$ equals the daughter with bit one is invariant under these finite permutations of the bits. Here we may use the stopped-history version just obtained: on the original histories the output is equivariant simultaneously for all finite permutations and times, and permutations supported in $B$ do not change $\tau$ (every member has the same balanced-split history through this split). Passing to conditional versions costs only null sets, by countability of the permutation group. The clade $B$ is infinite almost surely. By the Hewitt–Savage zero-one law the conditional probability of this event is zero or one. Flipping all bits preserves the input and interchanges the two daughter events, which are disjoint, so their conditional probabilities are both zero. Thus $S_\tau$ almost surely cannot choose either daughter of this split.

Take the countable union over all $l,k$. Any balanced split on the selected ray would be counted in that union and would have to choose one daughter. Yet by folding the target singleton process has balanced losses at positive rate. This contradiction proves the last necessity.
