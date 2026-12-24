# Compact near-contact of an iid Kac polynomial

This is a proof note for the compact sign-decision step of R033, not a proof of the complete persistence equivalent. The argument works with atoms, with no moment or symmetry hypothesis, and does not assume that the coefficient law has a density.

Let $P_n(x)=\sum_{j=0}^{n-1}a_jx^j$, where the $a_j$ are iid with a non-point-mass real law $\nu$. Fix a nonempty compact $I\subset\{x:d\le |x|\le r\}$ with $0<d\le r<1$ and fix $s\in(0,1)$. Then for some $c,C>0$ (depending on $\nu,d,r,s$ but not $n$),
$$
\Pr\!\left[\left|\min_{x\in I}P_n(x)\right|\le s^n\right]\le C e^{-cn}.
$$
The same conclusion holds after adding an arbitrary continuous background independent of the selected coefficients. The bound is uniform over the chosen background.

**Proof.** Choose support points $u<v$ of $\nu$, and put $a=(v-u)/3$. If $U,V$ are independent samples from $\nu$, then
$$
p=\Pr(a\le V-U\le5a)>0:
$$
the event on the left contains $U\in(u-a,u+a)$ and $V\in(v-a,v+a)$. Fix an even $k$ so that $r^k\le1/11$. At sites $0,k,\ldots,(N-1)k$ sample iid pairs $(U_j,V_j)$ and independent fair bits selecting one value from each pair. The resulting coefficients are still iid with law $\nu$. Call a pair good when its difference is between $a$ and $5a$.

Condition on all pairs, the background, and the bits at bad pairs. Two distinct remaining bit strings have a first differing good pair, say at index $j$. Orient their order so that the second string increases that coefficient. At every $x\in I$ put $z=x^k=|x|^k$. The total increase in the polynomial is at least
$$
a z^j-5a\sum_{\ell>j} z^\ell
\ \ge\ z^j\left(a-\frac{5az}{1-z}\right)
\ \ge\ \frac{a}{2}\,d^{kN}.
$$
Thus the two functions are strictly and uniformly ordered throughout $I$, even if $I$ has pieces on both sides of zero. If $2s^n<(a/2)d^{kN}$, at most **one** choice of the good bits can have its minimum in the target band. Conditional probability is at most $2^{-G}$, where $G$ is the number of good pairs. Averaging over the independent pair draws gives $(1-p/2)^N$ exactly. Choose an integer $J\ge k$ with $s^J<d^k$ and take $N=\lfloor n/J\rfloor$. For all sufficiently large $n$ the required separation holds. Exponential decay follows, after increasing $C$ for finitely many $n$.

**Why this matters for the original proof.** An ordinary $O(n^{-1/2})$ anti-concentration estimate would require the sharp short-prefix exponent in the conditioned law. Here every fixed polynomial loss is harmless, even after Cauchy–Schwarz. If the limiting coefficient law satisfies a polynomial finite-prefix comparison and uniformly bounded one-site first moments, compact truncation also works under that law: Markov and Borel–Cantelli give $|a_j|\le t^{-j}$ eventually for each fixed $0<t<1$. Choose $t$ with $r/t<s$. Uniformly for $|x|\le r$, the tail is then bounded by $(r/t)^n/(1-r/t)\le s^n$ eventually. If the limiting series were nonnegative throughout $I$ and zero somewhere in $I$, its finite truncations would be in the near-contact band eventually. Their conditioned probabilities tend to zero, which excludes that event.

The compact-set restriction $0<d\le |x|\le r<1$ is essential to this argument. It does not settle behavior at $0,\pm1$, convergence of the conditioned endpoint laws, the value of the stationary persistence exponent, or positivity of the original leading constant. No independent novelty claim is made for this lemma.

**Lean coverage at publication.** [The finite-product theorem](KiwiLean/R033/ActualLacunary.lean) treats the actual full $n$-coefficient Kac polynomial, not just its selected terms. [The sample-pair separation](KiwiLean/R033/PairSeparation.lean) and [the conditional-bit estimate](KiwiLean/R033/LacunaryBand.lean) are also kernel-checked. [The original iid sample-space theorem](KiwiLean/R033/OriginalLacunary.lean), its [super-polynomial cutoff](KiwiLean/R033/LacunarySuperpoly.lean), the [uniform compact power-series tail](KiwiLean/R033/SeriesTail.lean), and the [limiting infinite-series contact exclusion](KiwiLean/R033/ConditionalSeriesContact.lean) have also passed strict Lean. The last theorem explicitly assumes the polynomial finite-prefix comparison and a uniform first-moment bound for the limiting law. It does not assume the sharper prefix exponent (2) or the value of the stationary persistence exponent. No full R033 formalization is claimed.
