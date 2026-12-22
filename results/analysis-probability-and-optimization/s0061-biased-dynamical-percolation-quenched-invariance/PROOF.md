# Quenched invariance principle for the biased walk on dynamical bond percolation

**Status.** Research manuscript. Not externally refereed. This answers the quenched invariance conjecture in [Andres–Gantert–Schmid–Sousi, Ann. Probab. 52 (2024), 2051–2078, Remark 3.3](https://arxiv.org/pdf/2301.05208#page=9) for all parameters in their exact model, including dimension one. It also identifies the covariance with the correctly time-centered regenerative covariance; the variance written in their Proposition 3.2 at nonzero bias is not generally that covariance (see §6).

Let each unoriented nearest-neighbor bond of \(\mathbb Z^d\), \(d\ge1\), independently refresh at rate \(\mu>0\) to Bernoulli \(p\in(0,1)\), initially in the product stationary law. From 0 the walk attempts a jump at rate one, chooses \(z\) with probabilities proportional to \(e^{\lambda z_1}\), \(|z|_1=1\), with fixed finite \(\lambda\ge0\), and crosses the bond if open. Write \(P_\eta\) for the conditional law given the whole dynamic bond environment. There is a deterministic \(v\in\mathbb R^d\) and positive definite \(\Sigma\) such that, for almost every \(\eta\), under \(P_\eta\)
\[
 \left(\frac{X_{nt}-vnt}{\sqrt n}\right)_{0\le t\le1}
 \ \Longrightarrow\ \mathrm{BM}_d(\Sigma).                       \tag{1}
\]
Here \(v\) is the original annealed speed, \(v=v_1 e_1\), and there is no environment-dependent centering. The convergence holds for linear interpolation on the physical integer grid in the continuous uniform topology, hence for the usual jump path in \(D\) with \(J_1\) topology.

**Prior and scope.** The one-walker empty-memory regeneration comes from Peres–Stauffer–Steif [2015, §3](https://arxiv.org/pdf/1308.6193#page=7); Hermon–Sousi's multiset variant [2020, §3](https://arxiv.org/abs/1902.02770) is used for biased annealed regeneration in the original paper. The two-copy variance strategy belongs to the Bolthausen–Sznitman method. [Bandyopadhyay–Zeitouni 2006, Theorem 2.7](https://alea.impa.br/articles/v1/01-09.pdf#page=5), the work cited in Remark 3.3, studies a discrete-time, site-Markovian model under stronger hypotheses including a high-dimensional restriction; it is not the literal all-parameter statement. [Biskup–Rodriguez 2018](https://doi.org/10.1016/j.jfa.2017.12.002) treat symmetric dynamic rates in \(d\ge2\). The later [critical-bias curve paper](https://arxiv.org/abs/2502.08568) and [more general dynamic conductance speed paper](https://arxiv.org/abs/2508.13664) address velocity rather than this quenched conjecture. Targeted searches did not locate the same full theorem. The new mechanism is a common *simultaneous* observation reset for two walkers and a uniform one-coordinate occupation estimate for its relative-position chain, with centered block errors rather than errors in jump counts.

## 1. One or two walkers can forget all observed bonds simultaneously

Use a deferred-revelation description, first for both walkers sharing one stationary dynamical environment. Their rate-one attempt processes and direction marks are independent, as they are in the conditional experiment. At a bond attempt, if the bond's present bit is not known, expose a fresh Bernoulli \(p\) bit. Remember that bit until the first subsequent refresh of that bond. Observe the timing of this refresh, but not its replacement value, and then erase the memory entry. An attempt while the entry is active reads its remembered bit. The exploration filtration contains the previous attempts, read bits and refresh observations of active bonds up to the current time, but no unread marks and no future Poisson events. Given this filtration, dormant bits are independent Bernoulli \(p\), and the residual lifetimes of the active entries have independent rate-\(\mu\) exponential laws. This is obtained sequentially using memorylessness of each refresh clock, independently across bonds: a newly erased bond has an unread fresh value, and observations at other bonds or of the attempt clocks do not read that value. Thus the exploration has the true joint walk law, including after stopping, and at an empty memory time the future environment is fresh product. The same description works for one walk, or for two walks on separate environments if the environment identity is part of the bond address.

From a blank time look at the first positive integer offset when the memory is blank, and repeat this rule. Denote the successive block lengths by \(D_k\). Given any pair of starting positions at a blank time, the next length and total attempt count \(J_k\) have uniform exponential tails; the same holds for one-walker blocks. In fact add a particle with exponential lifetime of rate \(\mu\) at every attempt. For a newly exposed bond use that particle's lifetime as the memory lifetime; for a repeat attempt it is only a dummy. Conditional births and lifetimes realize a rate-at-most-two immigration–death process starting at zero, with the active entries a subset of its surviving particles. The sampled immigrant population at consecutive integer times has transition
\[
m\mapsto \mathrm{Bin}(m,e^{-\mu})+\mathrm{Pois}\big(b(1-e^{-\mu})/\mu\big),\quad b\le2 .
\]
For \(V(m)=e^{\theta m}\) its one-step expected ratio to \(V(m)\) tends exponentially to zero in \(m\). Outside a finite set choose it at most \(1/2\), giving an exponential moment for the time to enter that set by the stopped drift inequality. From each state in the finite set the next population is zero with probability uniformly bounded below. Successive failed trials and returns to the set have a uniformly bounded exponential moment in their lengths (the first-step exponential moment of \(V\) is finite there). At an exponent small enough the expected exponential weight times the indicator of failure is uniformly less than one, by continuity from exponent zero. This proves an exponential moment for the first positive integer zero, and hence for \(D_k\). The tail of \(J_k\) follows by bounding it by the Poisson attempt count up to a small deterministic constant times its candidate threshold, except on the exponential event that the block lasts longer.

A single walk consequently has i.i.d. block triples \((D,U,J)\), where \(U\) is its displacement. Set \(v=\mathbb EU/\mathbb ED\), \(\Sigma=\mathbb E[(U-vD)(U-vD)^{\mathsf T}]/\mathbb ED\). Ordinary i.i.d. vector Donsker, the renewal strong law, and the negligible maximum within-block attempts and lengths give its annealed functional limit centered by \(v\), and the renewal reward law identifies the original speed. The covariance is positive definite: in a block of length 1, each event of no attempts or exactly one successful proposed step in any chosen direction with memory erased by time 1 has positive probability.

We will use two simple renewal consequences. If a deterministic time \(t\) falls in block \(K\), then every fixed moment of \(D_K+J_K\) is uniformly bounded in \(t\). If the block starts at integer \(\ell\le t\), its fresh duration must exceed \(t-\ell\). Since at most one block can start at any given \(\ell\), summing the ensuing expectation gives the bound \(\mathbb E[(D+J)^q D]\) for the \(q\)-th moment. The first block endpoint strictly after \(t\) has bounded block index at most \(\lfloor t\rfloor+1\), so Wald applied to the centered i.i.d. block displacements gives
\[
                 \sup_{t\ge0}|m(t)|<\infty,\qquad m(t)=\mathbb E[X_t-vt].       \tag{2}
\]
Indeed the error between that centered endpoint and the time-\(t\) centered walk is bounded by the containing block's attempts plus \(|v|\) times its length. Also for all deterministic \(s,h\ge0\),
\[
 \mathbb E\sup_{0\le u\le h}|(X_{s+u}-v(s+u))-(X_s-vs)|^4
                      \le C(1+h)^2.                             \tag{3}
\]
Discard the initial containing block using the uniform fourth moment just proved. After the following regeneration, new centered block endpoints are centered i.i.d. sums, with at most \(\lfloor h\rfloor+1\) blocks available; their maximum fourth moment is \(O((1+h)^2)\) by Doob. The maximum fourth moment of all within-block errors is bounded by the sum of their fourth moments. This gives (3) with uniform \(s\).

## 2. Pair blocks are spatially decoupled away from the diagonal and individually centered

At the common blank times, the position difference \(Z_k=X^1_{\tau_k}-X^2_{\tau_k}\) of the shared-environment pair is Markov: the conditional environment at a reset is fresh, and its common-translation invariance leaves only the current difference. For the independent-environment pair, the block law of the duration and two relative paths is independent of the two start positions by *separate* translations; in particular its difference increment law \(q\) is fixed, symmetric by exchange of the two walkers, and has exponential tails.

There is a coupling of the shared block from separation \(x\) and the independent block such that their durations and both relative paths agree except on an event of probability at most \(C e^{-c|x|_1}\). Couple the proposal clocks and marks; map each independent trajectory's queried bonds by translation to the corresponding shared start position, and use its marks and lifetimes for the shared walk as long as the mapped queried bond sets of the two walkers are disjoint. Until the first attempt at a bond previously queried by the other walker, all allocated marks and clocks in the shared model are separately fresh or exact reuses of its own past, as required by the exploration. This collision test is made at the first offending query, *before* attempting to read or assign a new mark there. From that instant complete the shared block using its true conditional exploration law, and the independent block using its own; if no offending query occurs they have synchronized empty times and stop together. To query a common spatial bond before the independent blank time, the total number of attempts through that time must be at least \(|x|_1-1\), since the paths have traveled to endpoints of that same bond. The uniform exponential tail proves the coupling bound. This coupling also gives bounds \(C e^{-c'|x|_1}\) on expected fixed powers of durations and displacement discrepancies restricted to its failure event, by Cauchy–Schwarz and the exponential moment bounds.

For either coordinate walk of either pair, the mean of \(U^i-vD\) in its next *pair block*, conditional on the pair starting positions, is zero. This cannot be inferred merely from one-walker regeneration, because the two-walker stopping time samples paths differently. To prove it, take an independent exponential horizon \(E_\gamma\) of parameter \(\gamma\). At the next common blank time \(D\), future marginal law of either walker relative to its new start is again the one-walker annealed law. Conditional on \(E_\gamma>D\) and on the stopped exploration, the remaining horizon is fresh exponential. Hence
\[
 \mathbb E[X^i_{D\wedge E_\gamma}-X^i_0-v(D\wedge E_\gamma)]
   =(1-\mathbb E e^{-\gamma D})\,\mathbb E m(E_\gamma).
\]
The right side tends to zero by (2). The absolute value on the left is bounded by \(J+|v|D\); letting \(\gamma\downarrow0\) proves the conditional centering. This also applies if blocks are sampled under the coupling just constructed, since its two marginals are the correct block laws.

## 3. A uniform one-coordinate occupation bound for the relative chain

The shared difference \(Z_k=X^1_{\tau_k}-X^2_{\tau_k}\) is itself an exact martingale: the zero-mean centered increments of the two walkers proved in §2 share the same duration, so subtracting cancels \(vD\). The conditional second moment of each difference increment is uniformly bounded by §1. For the first coordinate \(Y_k=(Z_k)_1\) there is uniform positive conditional probability of \(\Delta Y=+1\) and of \(-1\). Use the event of exactly one attempt during the next unit interval, by a selected walker in direction \(+e_1\), on a fresh open queried bond whose visit is erased by time 1. This event certifies a length-one pair block even when the walkers share their start.

For an arbitrary integer \(a\), Jensen gives nonnegative conditional drift of \(|Y_k-a|\). At \(Y_k=a\) the drift is at least a uniform positive \(c\) by the one-attempt events. Telescoping and orthogonality of martingale differences give, uniformly in the initial difference,
\[
 c\,\mathbb E\sum_{k=0}^N \mathbf 1_{\{Y_k=a\}}
 \le \mathbb E|Y_{N+1}-a|-|Y_0-a|
 \le \mathbb E|Y_{N+1}-Y_0|\le C\sqrt{N+1}.                      \tag{4}
\]
In particular, for any fixed \(c'>0\),
\[
                 \mathbb E\sum_{k=0}^N e^{-c'|Z_k|_1}\le C_{c'}\sqrt{N+1},  \tag{5}
\]
by bounding the weight by \(e^{-c'|Y_k|}\) and summing (4) over the integer levels. This short argument was suggested in independent review.

## 4. Compare the two pairs in physical time

Couple a shared pair and an independent pair block by block as in §2, conditionally on both pasts. In the independent pair map the two paths by separate translations before coupling; its conditional intrinsic block law does not depend on either start, and remains exactly that of two independent complete annealed walks after concatenation. The shared pair has the exact pair law with one common environment. Write \(\tau_k\) and \(\sigma_k\) for their respective block endpoint times, \(U_k^i,\widetilde U_k^i\) for their two displacements in the blocks, and \(D_k,\widetilde D_k\) for the corresponding time increments. The centered displacement differences
\[
 M_k^i=\sum_{j\le k}\big[(U_j^i-vD_j)-(\widetilde U_j^i-v\widetilde D_j)\big]
\]
are martingales by the conditional centering in §2. On each matched block both time and spatial increments agree. The conditional squared mismatch and conditional absolute time mismatch are bounded by \(C e^{-c|Z_{k-1}|_1}\). From (5) and Doob, uniformly through \(n+1\) blocks,
\[
 \mathbb E\max_{k\le n+1}|M_k^i|^2\le C\sqrt n,\qquad
 \mathbb E\max_{k\le n+1}|\tau_k-\sigma_k|\le C\sqrt n.             \tag{6}
\]
The maximum within-block attempt count and length have logarithmic-size tails by the uniform exponential bounds and a union bound.

For physical \(u\le n\), use the last shared endpoint \(k\) with \(\tau_k\le u\), so \(k\le n\), and match it to independent time \(\sigma_k\). Compare the centered shared walk at \(u\) first to that at \(\tau_k\), then use \(M_k^i\), then compare the centered independent walk at \(\sigma_k\) to that at \(u\). By (6), with probability \(1-O(n^{-1/4})\), all the corresponding physical-time offsets \(|u-\sigma_k|\) are at most \(L=\lceil n^{3/4}\rceil\), covering only times at most \(2n\). The independent walks' centered oscillation over all intervals of length \(L\) in \([0,2n]\) is bounded by twice the maximum of oscillations on \(O(n/L)\) deterministic covering blocks of length \(2L\). By (3), its probability to exceed \(n^{1/2-\delta}\) is \(O(n^{-1/4+4\delta})\). Taking \(\delta=1/32\), (6) and the exponential bound on within-block errors therefore yield
\[
 \mathbb P\!\left(\max_{i=1,2}\ \sup_{u\le n}
 |(X^i_u-vu)-(\widetilde X^i_u-vu)|>C n^{1/2-\delta}\right)
              \le C n^{-1/8}.                                    \tag{7}
\]
The same bound for the deterministically interpolated paths follows by evaluating at physical integers and linearly interpolating.

## 5. From two-copy decorrelation to the quenched theorem

Let \(F\) be a bounded Lipschitz test on the continuous path space equipped with the uniform norm, and \(W_n\) the interpolated walk centered and scaled as in (1). Products of \(F\) for the shared pair compute \(\mathbb E[(E_\eta F(W_n))^2]\) because conditional on the dynamic environment the two original walks use independent proposal clocks and marks; those for the independent pair compute \((\mathbb E F(W_n))^2\). Subtracting and using (7),
\[
              \operatorname{Var}_\eta(E_\eta F(W_n))\le C_F n^{-1/32}.
\]
Along \(n_j=\lfloor j^{64}\rfloor\) these variances are summable. Chebyshev and Borel–Cantelli for a countable convergence-determining bounded-Lipschitz class, combined with the annealed invariance principle, give quenched weak convergence along this sequence. For \(n_j\le n\le n_{j+1}\) the interpolated \(W_n\) is exactly \(\sqrt{n_{j+1}/n}\,W_{n_{j+1}}((n/n_{j+1})\,\cdot)\); the ratios tend to one. Quenched subsequence tightness in the uniform topology and continuity of the limit extend convergence to all \(n\). Finally the maximum difference between the true path and this interpolation is at most the maximum number of proposals in a unit interval through \(n\), divided by \(\sqrt n\). Its Poisson bound holds under each \(P_\eta\), so it tends to zero in probability and gives the asserted jump-path result.

## 6. The nonzero-bias variance in the source needs the cycle duration

For any single-walker regeneration with i.i.d. clock and displacement pairs \((T,U)\), the annealed Brownian covariance under deterministic time centering is
\[
             \frac{\operatorname{Cov}(U-vT)}{\mathbb ET},\qquad
                   v=\mathbb EU/\mathbb ET.                       \tag{8}
\]
This follows by the same renewal time change of the centered i.i.d. pair rewards above and hence is the same \(\Sigma\) for the source's continuous multiset regeneration (2.3). The expression \(\operatorname{Var}(U_1)/\mathbb ET\) in its Proposition 3.2 is correct at \(v=0\) but not in general. Here \(U_1\) refers to the first coordinate of the displacement in a cycle, not the cycle label.

An explicit separation occurs for every fixed \(p\in(0,1)\) and positive finite bias when \(\mu\) is sufficiently large. In their cycle let \(W\) be the time to its first attempt, \(\mathrm{Exp}(1)\), independent of the mark and direction of that attempt. The remaining multiset busy period tends to zero in \(L^2\): its mean is \(e^{1/\mu}-1\) by their Lemma 2.2, and it is dominated in higher moments for \(\mu\ge1\) by the busy period at \(\mu=1\), coupling all immigration times and shortening each lifetime. By Lemma 2.3 or that same coupling, the number of attempts has uniformly bounded higher moments and tends to one in probability. Thus the cycle's first-coordinate displacement tends in \(L^2\) to \(Q\), the axial increment of the first attempt accepted with probability \(p\), independent of \(W\); the clock tends in \(L^2\) to \(W\). The first-coordinate speed tends to \(m=\mathbb EQ=p(e^\lambda-e^{-\lambda})/(e^\lambda+e^{-\lambda}+2d-2)>0\). Formula (8) tends to \(\operatorname{Var}(Q-mW)=\operatorname{Var}(Q)+m^2\), while the printed expression tends to \(\operatorname{Var}(Q)\). This does not change their unbiased Einstein relation.
