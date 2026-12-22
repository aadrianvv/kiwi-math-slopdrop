# The negative-drift asymptotic of the Cauchy longest-increasing-subsequence exponent

Let \(C\) be the symmetric unit Cauchy Lévy process, \(\mathbb E e^{iuC(t)}=e^{-t|u|}\). Write \(\beta(\mu)\) for the common ordinary, strict, and each fixed positive-gap logarithmic LIS exponent of the integer observations of \(C(t)+\mu t\), in mean and almost surely. Existence and universality within its uncentered domain of attraction are proved in the [stable attraction theorem](../../../../projects/monotone-subsequences-of-walks/supporting/one-dimensional-stable-domain-of-attraction-lis-exponent.md).

**Theorem.** For \(M\to\infty\),
\[
                 \boxed{\quad \beta(-M)\sim\frac{\log 2}{\log M}.\quad}               \tag{1}
\]
In particular the ratio to the ascending-record exponent \(\rho(-M)=\tfrac12-\arctan(M)/\pi\sim1/(\pi M)\) is asymptotic to \(\pi(\log2)M/\log M\). This is an asymptotic of the power exponent, not an assertion about a leading asymptotic equivalent of the LIS length at a fixed drift. At the positive endpoint, the same methods and the record lower bound give the two-sided order \(1-\beta(M)\asymp 1/M\), without an exact constant.

[Mendonça, arXiv:2605.29185v2 §VII, p. 8](https://arxiv.org/pdf/2605.29185v2#page=8) proposes biased Cauchy as the infinite-variance counterpart to drifted Gaussian walks and points out the varying record exponent. The [stable strict-gain companion](../../../../projects/monotone-subsequences-of-walks/supporting/symmetric-stable-lis-all-indices-strictly-above-record-exponent.md) establishes \(\rho(\mu)<\beta(\mu)<1\) at each finite \(\mu\). The continuity companion does not specify the extreme-drift rate. Targeted searches did not locate (1). The upper proof below uses a count of the actual rare jumps that can connect separated times, not a simultaneous good-event claim about all levels of a recursively chosen chain.

## 1. A Poisson jump-count upper bound

Keep \(M\) large and let \(m\ge1\) be any integer. Use \(S_t=C(t)-Mt\), with \(L_N\) its weak score over positions \(0,\ldots,N-1\). Choose integers \(D\ge2,\ B=2D\), and \(\delta>0\) below; over \([0,Bm]\) separate the Cauchy jumps of magnitude \(>h=\delta M m\). Their count \(Q\) is Poisson of mean \(\theta=2B/(\pi\delta M)\), by the Cauchy Lévy measure \(dz/(\pi z^2)\). The remaining compensated process \(C^\le\) is independent of the removed jumps. Symmetry gives no drift correction. Its two exponential moments at \(\pm h^{-1}\) at time \(Bm\) have logarithms bounded by \(C Bm/h=C B/(\delta M)\): on \(|z|\le h\), \(e^{\pm z/h}-1\mp z/h\le C z^2/h^2\). The exponential maximal inequality therefore gives
\[
  \Pr\big(\sup_{t\le Bm}|C^\le(t)|>Mm/4\big)
           \le 2\exp[-1/(4\delta)+CB/(\delta M)]
           \le 2e^{-c/\delta}                                                       \tag{2}
\]
if \(B/M\) is sufficiently small. This bound is uniform in \(m\).

On the complementary good event, two observations in the same interval between removed jumps at least \(m\) time units apart are strictly decreasing: their deterministic difference is at most \(-Mm\) and their small-noise difference is at most \(Mm/2\). Thus the part of any increasing chain lying in one such interval has time span \(<m\). Its score is bounded by the largest score \(Z\) of the small-jump-only walk \(C^\le(t)-Mt\) over the windows of \(2m\) successive positions starting at multiples of \(m\) (use the last full window for any span entirely in the last \(m\)-block). The removed-jump displacement is constant on each of its \(Q+1\) intervals, so
\[
                                L_{Bm}\le (Q+1)Z
\]
on the good event. This uses all jump intervals, including for a chain selected after seeing the entire path. The count \(Q\) is independent of the whole small path and hence of \(Z\).

Each small-only \(2m\)-position score has \(p\)-moment at most \(\exp(4/(\pi\delta M))\,\mathbb E L_{2m}^p\), by conditioning an original such block on the independent event of no removed jumps during its internal time. Taking a maximum over the at most \(B\) small-only windows then costs at most \(B\) in the \(p\)-th moment. Further, for \(p\ge1\), \((q+1)^p\le 2^{pq}\) for integer \(q\ge0\), so \(\mathbb E(Q+1)^p\le e^{\theta 2^p}\). It follows that
\[
        \mathbb E[L_{Bm}^p;\mathrm{good}]
                 \le B e^{4/(\pi\delta M)+\theta 2^p}\mathbb E L_{2m}^p.              \tag{3}
\]

To control the rare failure in (2) uniformly in the fine length, for any iid walk the score \(L_N\) has an absolute exponential tail in units of its own mean. In fact for \(v=\lceil 2\mathbb E L_N\rceil\) stop at the first prefix reaching \(v\). Its score is exactly \(v\); the probability of the stop is at most \(1/2\) by Markov, and the independent post-prefix score is dominated by an original \(N\)-position score. Since a split can only increase the sum of separate optima, induction gives \(\Pr(L_N\ge kv)\le2^{-k}\). In particular \(\|L_N\|_{2p}\le C p\,\mathbb E L_N\le Cp\|L_N\|_p\). Thus Cauchy–Schwarz bounds the bad-event contribution to \(\mathbb E L_{Bm}^p\) by
\[
    \Pr(\mathrm{bad})^{1/2}(Cp)^p\,\mathbb E L_{Bm}^p ,
\]
without any upper bound growing with \(m\) in the relative factor.

Put \(a=(\log M)^{2/3}\), \(D=\lceil e^a\rceil\), \(\delta=e^{-a}\), and \(p=\lfloor(\log M-3a)/\log2\rfloor\) for sufficiently large \(M\). Then \(B/M\to0\), \(\theta 2^p=O(e^{-a})\), and the preceding bad-event factor is \(o(1)\) since \(e^a\) dominates \(p\log(Cp)\). Absorbing it in (3) gives for every \(m\ge1\)
\[
                     \mathbb E L_{2 D m}^{p}\le C B\,\mathbb E L_{2m}^{p} .
\]
Iterate at \(m=1,D,D^2,\ldots\), then use monotonicity between powers to get
\[
           \beta(-M)\le \frac{\log(CB)}{p\log D}
              \le \frac{\log 2}{\log M}(1+O((\log M)^{-1/3})).                       \tag{4}
\]

## 2. A matching binary insertion lower bound

For \(M\ge1\), with a sufficiently large absolute \(H\), an integer child block of \(m\) observations has probability at least \(7/8\) of staying within \(HMm\) of its own start. Indeed the deterministic drift costs at most \(Mm\), and the law of \(m^{-1}\sup_{0\le t\le m}|C(t)|\) is the same finite-in-probability random variable for every \(m\). This confinement uses only the child's internal increments if tested on its observed positions. It does not depend on the block's scale or on its score.

In a trial use \(3m\) positions in three consecutive \(m\)-blocks, taking the first and third as children. If each child has probability at least \(1/2\) of supplying a given target fixed-gap score, then its simultaneous rich and confined event has probability at least \(3/8\), by the union bound. The connector from the last observation of the first child to the start of the third has \(m+1\) increments independent of both internal child paths. Its probability of advancing by at least \(4HMm\) is at least \(c_H/M\): its displacement has law \((m+1)(C(1)-M)\), and a unit Cauchy has right tail of order \(1/y\). On both confined events every later-child value exceeds every earlier-child value by at least \(HMm\ge1\), allowing both local unit-gap chains to concatenate.

Let \(J=3\lceil A M\rceil\) for an absolute \(A\) large. A parent block of \(Jm\) observations has \(\lceil AM\rceil\) disjoint trials of this kind with independent internal increments, each of success probability at least \((3/8)^2 c_H/M\). Probability of some success is at least \(1/2\), uniformly in \(m,M\). Starting at \(m=1\) and iterating, a block of \(J^k\) observations has probability at least \(1/2\) of unit-gap score at least \(2^k\). Richness never conditions on confinement in future trials; at every induction step the same uniform confinement bound is intersected with the unconditioned rich event. The fixed-gap mean exponent therefore satisfies
\[
                       \beta(-M)\ge\frac{\log 2}{\log J}
                              =\frac{\log2}{\log M+O(1)} .
\]
Together with (4) this proves (1).

## 3. Positive drift: order but not a constant

The established record lower bound gives \(\beta(M)\ge \rho(M)=1-\arctan(1/M)/\pi\). For the reverse order, consider \(3m\) positions for the walk \(C(t)+Mt\). Each outer block independently has probability bounded below of both reaching half its mean and staying within \(HMm\) of its start, by the mean-scale second-moment bound from the tail argument and uniform Cauchy confinement with larger absolute \(H\). The independent connector from the end of the first to the start of the third has probability at least \(c_H/M\) of dropping by \(4HMm\) or more, by the left Cauchy tail. On that event no increasing chain can use both outer blocks, and taking expectations loses at least \(c/M\) times the \(m\)-block mean from the sum of the three block means. Thus \(b_{3m}\le(3-c/M)b_m\) uniformly in \(m\). Iteration gives \(\beta(M)\le \log(3-c/M)/\log 3\). Combining the two estimates shows \(1-\beta(M)\asymp 1/M\). No asymptotic constant on this side is claimed.
