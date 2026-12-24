# Tree explosion for rapidly varying lower tails: sharp regimes and a separation

*Research draft. Independently checked; no external peer review.*

Let \(G\) be the distribution function of a finite nonnegative edge weight, with \(G(0)=0\) and \(G\) continuous and strictly increasing near zero. Let \(Q(p)=\inf\{x:G(x)\ge p\}\), and write \(f_i\) for the number of children of every vertex at generation \(i-1\) in a spherically symmetric rooted tree. All edge weights are independent. Let \(M_n\) denote the minimum total weight from the root to level \(n\), and write
\[
        H(n)=\sum_{i=1}^n\log f_i,\qquad
        \widetilde f_i=\exp\big(\widetilde H(i)-\widetilde H(i-1)\big),
\]
where \(\widetilde H\) is the lower convex envelope of the points \((n,H(n))\), \(n\ge0\), with \(H(0)=0\). This is the original Pemantle–Peres convexification.

**Theorem.** Put \(\phi(x)=-\log G(x)\) near zero. The following two classes admit the exact explosion criterion:
* \(G\) is rapidly varying at zero, meaning \(G(cx)/G(x)\to\infty\) for every \(c>1\), and \(\phi\) is convex near zero;
* \(\phi\) is regularly varying at zero of negative index \(-\beta<0\), with no convexity assumption.

If \(\widetilde f_i\) is bounded there is no explosion. If \(\widetilde f_i\to\infty\), let \(a_i=Q(1/\widetilde f_i)\) for all sufficiently large \(i\). There is almost surely an explosion exactly when \(\sum_i a_i<\infty\); otherwise, almost surely,
\[
                     \limsup_n\frac{M_n}{\sum_{i\le n}a_i}=1.          \tag{1}
\]
For nondecreasing unbounded \(f_i\) this is a limit, with \(\widetilde f_i=f_i\). The normalization and criterion use only the tail of the series: any finitely many unused \(a_i\)'s may be assigned arbitrary finite positive values. In particular a finite stem of unary vertices does not introduce a spurious \(Q(1)=\infty\).

**Separation.** For every \(G\) rapidly varying at zero in the above regularity convention, the \(G\)-small condition \(\sum_i Q(1/f_i)<\infty\) implies explosion for the nondecreasing class. However rapid variation alone does **not** make this necessary: there is a continuous strictly increasing \(G\), smooth with positive density in a right neighborhood of zero, and nondecreasing \(f_i\), for which the series diverges but the tree is explosive.

**Original/prior scope.** [Pemantle–Peres (1994), Theorems 3–4, Proposition 7 and question (12)](https://arxiv.org/pdf/math/0404044#page=18) give the sharp exponential/power-law cases and ask about general weight distributions. [Amini–Devroye–Griffiths–Olver, Question 1.5, Theorems 1.7 and 1.9](https://arxiv.org/pdf/1411.4426#page=5) settle the nondecreasing case for two-sided controlled ratios and give counterexamples in mixed-ratio cases; they explicitly leave the full characterization open. In the rapid class both \(G(cx)/G(x)\) and \(G(x)/G(x/c)\) diverge at each \(c>1\); neither their bounded controlled condition nor the comparisons of limsups/liminfs in Theorem 1.9 apply. The positive proof uses the earlier forest comparison and summation-by-parts mechanisms with a different scale-dependent Laplace bound yielding the exact constant one. The separation uses the authors' two-stage branch-amplification strategy (their §4.3), with a log-tail construction satisfying rapid variation everywhere, not the bounded ratio on one side used there.

## 1. A weighted Laplace estimate with constant one

For any small \(a>0\) let \(u=\phi(a)=-\log G(a)\). We show that for every fixed \(\eta>0\) there is a positive choice \(\lambda(a)\) increasing as \(a\) decreases, with \(\lambda(a)a\to\infty\), such that for all sufficiently small \(a\),
\[
             \log\big[G(a)^{-1}\mathbb E e^{-\lambda(a)X}\big]
                       \le -(1-\eta)\lambda(a)a.                      \tag{2}
\]
In the convex case let \(s(a)=-\phi'_-(a)\). This is nondecreasing as \(a\) decreases, is positive sufficiently near zero, and \(a s(a)\to\infty\): by convexity \(a s(a)\ge\phi(a)-\phi(2a)\), and the difference diverges by rapid variation. The supporting line
\[
                         \phi(t)\ge\phi(a)-s(a)(t-a)
\]
holds for all \(t>0\) once \(a\) is sufficiently small. Indeed it holds in the fixed convex neighborhood. Fix a positive interior endpoint \(t_0\) of a smaller neighborhood. Since \(s(a)\to\infty\), \(\phi(a)/s(a)\to0\): for any fixed \(r\in(0,t_0)\), \(\phi(a)\le\phi(r)+r s(a)\) when \(a<r\), and then let \(r\downarrow0\). Thus the support line is nonpositive from \(t_0\) onwards, where \(-\log G(t)\ge0\) regardless of its shape. Choose \(\lambda=(1+\varepsilon)s(a)\) with small fixed \(\varepsilon>0\). Integration by parts, using \(G(0)=0\), gives
\[
       G(a)^{-1}\mathbb E e^{-\lambda X}
       =G(a)^{-1}\lambda\int_0^\infty e^{-\lambda t}G(t)\,dt
       \le e^{-s(a)a}\frac{\lambda}{\lambda-s(a)}.
\]
Choose \(\varepsilon\) so \(1/(1+\varepsilon)>1-\eta\); the fixed prefactor is negligible compared with \(\lambda a\to\infty\). This proves (2).

In the regularly varying case set \(\lambda(a)=\beta u/a\), again monotone as \(a\) decreases. After substituting \(t=av\), the same integral is
\[
           e^u\beta u\int_0^\infty
                    \exp[-\beta uv-\phi(av)]\,dv .
\]
On a fixed compact interval \(0<d\le v\le D\), \(\phi(av)/u\to v^{-\beta}\) uniformly; this follows by monotonicity and a finite grid from pointwise regular variation. The minimum of \(\beta v+v^{-\beta}\) is \(1+\beta\), at \(v=1\). Below \(d\) bound the integral by \(d e^{-\phi(ad)}\) and choose \(d^{-\beta}>1+\beta+1\). Above \(D\) discard \(\phi\) and choose \(\beta D>1+\beta+1\), integrating the exponential exactly. We obtain a log bound \(-(\beta-o(1))u\), proving (2). Also \(\phi(a)-\phi(ca)\sim(1-c^{-\beta})u\to\infty\) for every \(c>1\), so this case is rapid as well.

## 2. Arbitrary growth and sharp speed

If \(\widetilde f_i\) is bounded, there is an infinite sequence of depths with \(H(n)/n\) bounded. For if \(H(n)/n\to\infty\), for every \(L>0\) a function of the form \(\max(0,Ln-B_L)\) is a convex minorant, forcing the limiting envelope slope to be infinite. At a depth of the bounded subsequence, for fixed \(T>0\) the union–Laplace bound is \(\Pr(M_n\le T)\le e^{sT}|T_n|(\mathbb E e^{-sX})^n\). Choose \(s\) large so it is summable along that subsequence, possible because \(G(0)=0\). Thus there is no explosion. In the remaining case \(\widetilde f_i\to\infty\) and \(H(n)/n\to\infty\). The convex envelope has increasing contact depths \(n_j\to\infty\) and is linear between consecutive contacts. For instance, from a contact choose the last point attaining the smallest forward slope; it exists by superlinear growth, and this constructs successive chords. Thus \(H(n_j)=\widetilde H(n_j)\), and \(a_i,\lambda_i=\lambda(a_i)\) are constant within each open-left contact block.

Fix small \(\eta>0\) in (2), and choose \(\lambda_i\) positive and constant also in each of the finitely many initial blocks before (2) applies, so the entire sequence is nondecreasing. Assign those unused \(a_i\)'s finite values. For a path ending at a contact \(n_j\), write \(S^*(v)=\sum_{i\le n_j}\lambda_i X_i(v)\). By (2) and the equality of degree products at contacts,
\[
     \mathbb E\sum_{|v|=n_j}e^{-S^*(v)}
       =\prod_{i\le n_j} f_i\mathbb E e^{-\lambda_i X}
       \le C_\eta\exp\left[-(1-\eta)\sum_{i\le n_j}\lambda_i a_i\right].
\]
The product \(f_i/\widetilde f_i\) cancels **over the entire contact prefix**, not necessarily at intermediate depths. The first-moment probability that some such \(S^*(v)<(1-2\eta)\sum_{i\le n_j}\lambda_i a_i\) is summable in \(j\), since \(\lambda_i a_i\to\infty\). Almost surely all sufficiently late contacts meet the stated inequality simultaneously for all paths to that depth. To undo the weights at contact \(n_j\), apply
\[
      \sum_{i\le n_j}X_i(v)
       =\frac{S^*(v)}{\lambda_{n_j}}+
         \sum_{i<n_j} S^*(v_i)(\lambda_i^{-1}-\lambda_{i+1}^{-1}).
\]
The nonnegative differences vanish except at contacts, so the lower bound is available at every time that matters. The finitely many earlier deficits contribute a bounded additive error, since all weights and the true prefix sums are nonnegative. It follows that \(M_{n_j}\ge(1-2\eta)\sum_{i\le n_j}a_i-O(1)\). Letting \(\eta\downarrow0\) proves nonexplosion for a divergent series and the lower direction of (1). When \(f_i\) is already nondecreasing, every depth is a contact (or the same first-moment estimate is used at every depth), giving the liminf.

For the upper, use the reference spherically symmetric tree of nondecreasing degrees \(g_i=\lfloor\widetilde f_i\rfloor\), which is stochastically dominated by the original tree by [Pemantle–Peres Theorem 1](https://arxiv.org/pdf/math/0404044#page=3), because it has at most as many vertices at every level. With \(a'_i=Q(1/g_i)\) we have \(a'_i/a_i\to1\) by rapid variation: \(g_i\le\widetilde f_i\), their ratio tends to one, and \(G((1+\varepsilon)a_i)/G(a_i)\to\infty\) for every \(\varepsilon>0\). In the reference tree keep only edges at level \(i\) of weight at most \((1+\varepsilon)a'_i\), starting at any sufficiently late level. At each parent the mean number of retained children is \(g_iG((1+\varepsilon)a'_i)\to\infty\), so by a binomial lower-tail bound each late offspring law dominates a fixed supercritical law on \(\{0,2\}\). There is uniformly positive probability of an infinite eventually-retained ray. Apply the domination theorem to the finite-prefix events with conditions starting at the same fixed level, then take their decreasing limit by König's lemma, to get positive probability in the original tree. The existence of a ray satisfying the edge bounds **eventually** is a tail event, hence has probability one. Summation along its path, with an almost surely finite initial prefix, proves explosion for a convergent tail series and the sharp upper constant for divergence as \(\varepsilon\downarrow0\). This upper argument alone proves the \(G\)-small implication for every rapid \(G\) in the nondecreasing regime. It does not involve the mean of a greedy minimum and imposes no upper-tail moment.

## 3. Rapid variation alone does not give necessity

Here is a smooth near-zero version of the two-scale branch-amplification construction. Let \(T_i=10i^2\), \(x_i=e^{-T_i}\), and \(\Delta_i=(T_i+i\log2)^2-T_i^2\). Put \(R_i=2^{i+4}(\Delta_i+10)\). Choose a smooth nondecreasing function \(\psi\) equal to zero on \((-\infty,-\log2]\) and one on \([0,\infty)\), and for \(t\ge1\) define
\[
 H_0(t)=t^2+\sum_{i\ge1}R_i\psi(t-T_i),\qquad
                         G(e^{-t})=\exp[-H_0(t)].
\]
Extend continuously and strictly increasingly on the rest of the positive half-line, with limit one at infinity. The sum is locally finite. The baseline \(t^2\) makes \(H_0(t)-H_0(t-\log c)\to\infty\) for every \(c>1\), so \(G\) is rapid, and its derivative is positive and smooth near zero for \(x>0\). The ramp separations imply
\[
     \log\frac{G(2x_i)}{G(x_i)}\ge R_i,\qquad
     \log\frac{G(x_i)}{G(2^{-i}x_i)}=\Delta_i .                        \tag{3}
\]
The first ratio and the second both tend to infinity. More generally the ratios in Amini–Devroye–Griffiths–Olver Theorem 1.9 diverge on **both** sides for every fixed \(c>1\) and every \(x\downarrow0\).

Use a block of \(L_i=\lceil 1/x_i\rceil\) levels with constant degree \(B_i=\lfloor1/(2G(x_i))\rfloor\), concatenating the blocks in order. These degrees are nondecreasing. Since \(1/B_i>G(x_i)\), the block contributes at least \(L_i x_i\ge1\) to the quantile series, so the series diverges. In block \(i\), keep the first \(r_i=\lceil 2^{-i}L_i\rceil\) generations only at threshold \(2x_i\), and the remaining generations at threshold \(2^{-i}x_i\). Every such block crossing costs at most \(2x_i r_i + 2^{-i}x_i L_i\), summable in \(i\). We show that from any single starting vertex the failure probabilities for these block crossings are summable.

In the first stage the binomial offspring mean \(m_i=B_iG(2x_i)\) is at least \(e^{R_i}/4\). Whenever there are \(z\ge1\) individuals, a Chernoff bound makes the next count at least \(zm_i/2\) except with probability at most \(e^{-z m_i/8}\). Thus except with probability \(r_i e^{-m_i/8}\) we obtain at least \((m_i/2)^{r_i}\) individuals. These first-stage error probabilities are summable since \(\log L_i=O(T_i)\) and \(R_i\ge 2^{i+4} T_i\). For the second threshold, \(B_i G(2^{-i} x_i)\) is between \(e^{-\Delta_i}/4\) and \(e^{-\Delta_i}/2\) by (3). A single vertex has at least one permitted child with probability at least \(e^{-\Delta_i}/8\). Following one eligible child at each step, the probability of crossing the remaining stages from one first-stage endpoint is at least \(\exp[-L_i(\Delta_i+\log8)]\), with independent trials across the endpoints. The log of their number times this probability is at least
\[
           r_i(R_i-\log8)-L_i(\Delta_i+\log8)\ge L_i .
\]
So the conditional second-stage failure probability is at most \(\exp(-e^{L_i})\). Starting sufficiently late, choose one successful endpoint after each block and reveal no descendants beyond the block; the product of the uniform success lower bounds is positive. All chosen block costs are summable. An explosive ray therefore exists with positive probability, and hence almost surely by the usual tail argument. This establishes the separation for a fixed explicit rapid distribution and a fixed nondecreasing degree sequence.

