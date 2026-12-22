# The \(1/d\) LIS exponent in high dimension with independent stable coordinates

Fix \(0<\alpha<2\). In dimension \(d\) let the increments have independent real symmetric stable coordinates with common characteristic function \(\exp(-|u|^\alpha)\). For \(r>0\), \(L_N(r)\) is the maximum length of a time-ordered subsequence of \(S_0,\dots,S_{N-1}\) with every coordinate of each consecutive difference at least \(r\); \(L_N(0)\) uses weak coordinatewise order.

**Theorem.** For all sufficiently large \(d\) there are numbers
\[
 a_d=\frac{1-O_\alpha((\log d)/d)}d,\qquad
 b_d=\frac{1+O_\alpha(d^{-1/3})}d
\]
such that, for each fixed \(d\) and fixed \(r\ge0\), both the logarithmic mean growth and the almost-sure logarithmic growth of \(L_N(r)\) have liminf at least \(a_d\) and limsup at most \(b_d\). For every fixed \(d\) and \(r>0\), those logarithmic limits exist and agree and do not depend on \(r\). For \(0<\alpha\le1\) the ordinary and fixed-gap limits also agree for every fixed \(d\). There is no ordinary fixed-\(d\) limit claim for \(1<\alpha<2\). In particular all these exponents, or their two subsequential extremes when existence is not asserted, are \((1+o(1))/d\) as \(d\to\infty\).

**Positioning.** [Angel–Balka–Peres Question 5.2](https://arxiv.org/pdf/1407.2860v3#page=17) asks for high-dimensional improvement for **simple** walks. The [existing main high-dimensional P5d theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/supporting/walks/high.md) already gives the stronger quantitative \(1/d\) asymptotic for every walk with covariance \(I_d\); no new simple-walk result is claimed here. The present product stable law has infinite variance, with coordinates independent in the actual walk, unlike the [elliptic/common-clock stable companion](elliptic-stable-walk-lis-all-index-cone-exponents.md). We retain the main compatible-pair and clustered-run argument, replacing Gaussian sup-norm regularity simultaneously in all coordinates by an independent-coordinate bad-count estimate. Targeted searches did not locate this infinite-variance high-dimensional law.

## 1. Uniform moment doubling and compatibility of two blocks

The prefix restart proof in [Angel–Balka–Peres, (2.4)](https://arxiv.org/pdf/1407.2860#page=11) implies, for every integer \(p\ge1\) and any \(n,r\), the absolute bound
\[
                             \|L_n(r)\|_{2p}\le C\|L_n(r)\|_p.                       \tag{1}
\]
Indeed set \(u=\lceil2\|L_n(r)\|_p\rceil\le3\|L_n(r)\|_p\). Markov gives \(\Pr(L_n(r)\ge u)\le2^{-p}\). Stopping at the first successful prefix, that prefix has score exactly \(u\), and the independent suffix score is dominated by a full \(n\)-position score. Hence \(\Pr(L_n(r)\ge k u)\le2^{-pk}\). Integrating the tail using \(\lfloor x\rfloor\ge x/2\) for \(x\ge2\) and \((2p)!\le (2p)^{2p}\) yields (1). The same argument using \(p=1\) gives exponential tails at mean scale and a uniform positive probability of attaining half the mean by Paley–Zygmund.

In one coordinate, an \(\ell\)-step displacement has law \(\ell^{1/\alpha}S_1\) and satisfies
\[
   \Pr(|S_\ell|>u)\le C_\alpha \min\{1,\ell/u^\alpha\}.
\]
The same bound with a constant factor holds for the maximum absolute displacement through \(\ell\), by Lévy's maximal inequality. Also \(\Pr(S_1\ge-1/d)\le1/2+C_\alpha/d\) and \(\Pr(S_1>1/d)\ge1/2-C_\alpha/d\) by symmetry and its bounded density. These follow from the standard stable density estimate, for instance [Bogdan–Grzywny–Ryznar, Corollary 23 and Eq. (2)](https://arxiv.org/pdf/1305.0976#page=17).

Consider two blocks of \(m\) observations with at least \(m\) steps from the last observation of the first to the first of the second. For \(m\ge \lceil d^4\rceil\) partition each into \(\lceil d^4\rceil\) consecutive pieces of nearly equal length. Fix a pair of pieces. In any one coordinate, if they contain an ordered pair, either the displacement between their starts is at least \(-2 m^{1/\alpha}/d\), or some piece oscillates from its own start by more than \(m^{1/\alpha}/d\). The first event has probability at most \(1/2+C_\alpha/d\) by stable scaling, since the starting-time difference is at least \(m\). The second has probability \(O_\alpha(d^{\alpha-4})\) by the one-coordinate maximal bound. No independence with the starting-time displacement is needed. The necessary coordinate events are independent across the \(d\) coordinates since each uses only its own coordinate path. A union bound over the piece pairs shows
\[
                  \Pr(\text{two given separated blocks admit a comparable pair})
                              \le \rho_d:=2^{-d+O_\alpha(\log d)}.                    \tag{2}
\]
The count of all common witness times is not invoked; coordinate witnesses need not occur at the same times for this necessary test.

## 2. Upper bound: clustered runs and a controlled fraction of failed coordinates

Put \(h=\lceil d^{2/3}\rceil\), \(M=\exp(C_\alpha d^{1/3})\) with the constant to be fixed large, and \(G=\lceil C_\alpha d^\alpha M^\alpha\rceil\) with a large constant. Let
\[
  A=\lceil64G^{31}\rceil,\quad D=\lceil e^{d^{2/3}}\rceil,\quad B=AD,\quad
  p=\lfloor d-h-100\log_2 B-C'_\alpha\rfloor .
\]
For large \(d\), \(p\) is a positive integer with \(p=d-O_\alpha(d^{2/3})\), \(\log A=O_\alpha(d^{1/3})\). We show for \(m\ge\lceil d^4\rceil\)
\[
                     \mathbb E L_{Bm}(0)^p\le 2B\,\mathbb E L_{Am}(0)^p.            \tag{3}
\]
Divide the observations into \(B\) blocks of size \(m\), and charge the \(p\)-th power of any optimizing chain to its pattern of occupied blocks. If these fit within \(A\) consecutive blocks, summing over all at most \(B\) windows gives cost at most \(B\,\mathbb E L_{Am}(0)^p\).

For a fixed pattern of \(k\ge32\) occupied blocks, group their indices in consecutive fours. In each full group a comparable pair from its first and third blocks is necessary. Its test depends only on the increments from that first block's start to the third block's last observation, a time window disjoint from all other tested windows. Bound the total contribution of the pattern by the \(p\)-th power of the sum of its individual block scores, which is at most \(k^{p-1}\) times the sum of their \(p\)-th powers. When charging an individual block discard the test for its own group (discard nothing if it is in the remainder); all retained test windows are then disjoint from its internal increments. By (2), after summing over the patterns the cost relative to \(\mathbb E L_{Am}(0)^p\) is at most
\[
                 \sum_{k\ge32}^B B^k k^p \rho_d^{\lfloor k/4\rfloor-1}=o(1).
\]
Here \(\lfloor k/4\rfloor-1-\log_2 k\ge k/32\) for \(k\ge32\); \(\log B=o(d)\) and \(p\le d\), so the terms are at most \(2^{-dk/64}\) for large \(d\).

It remains to charge a fixed pattern with \(2\le k\le31\) that does not fit in \(A\) consecutive blocks. Among the 31 disjoint ranges \([G^j,G^{j+1})\), \(0\le j\le30\), one contains none of the at most 30 successive index differences. Write it \([s,Gs)\) and group neighbors with index difference below \(s\) into runs. A run consists of the entire observation interval from the beginning of its first block through the end of its last block, has length at most \(31sm\le Am\), and the gap in steps from one run's last observation to the next start has length \(l\ge(Gs-1)m\). There are \(2\le q\le31\) runs by the large span.

Condition on the **internal increments of the runs**, translated to their respective starting positions. In a coordinate call the runs regular if in each run of length \(u\) that coordinate stays within \(Mu^{1/\alpha}\) of its own starting value. One coordinate is not regular with probability at most \(31C_\alpha M^{-\alpha}\), by the maximal bound. The irregular-coordinate indicators are independent. Hence the probability of more than \(h\) irregular coordinates is at most
\[
            \binom dh(31C_\alpha M^{-\alpha})^h \le e^{-C_0 d},
\]
with \(C_0\) arbitrarily large by increasing \(C_\alpha\) in \(M\), since \(h\asymp d^{2/3}\). This is a bad-**count** bound, not a simultaneous light-tail oscillation bound.

In the regular coordinates, a chain meeting every run requires the displacement of each connecting gap of length \(l\) to exceed \(-l^{1/\alpha}/d\) in that coordinate. The two endpoint corrections cost at most \(3M(31sm)^{1/\alpha}\), which is at most \(l^{1/\alpha}/d\) by the choice of \(G\). Gaps use disjoint increments both from each other and from the internal run histories. Thus on at most \(h\) irregular coordinates the conditional probability of all required gaps is at most \(2^{(-d+h+C'_\alpha)(q-1)}\). Charging the sum of run scores by convexity as before, the \(p\)-moment cost is at most
\[
                  q^p 2^{(-d+h+C'_\alpha)(q-1)}\mathbb E L_{Am}(0)^p
\]
in this case. Since \(\log_2 q\le q-1\), the ratio is at most \(B^{-100}\) by the definition of \(p\), increasing \(C'_\alpha\) if needed. On the exceptional bad-count event, Cauchy–Schwarz and (1) instead bound this ratio by \((Cq)^p e^{-C_0 d/2}\). Take \(C_0\) sufficiently large once and for all. Summing both bounds over at most \(31B^{31}\) patterns gives \(o(1)\), completing (3).

Iterate (3) at \(m=m_0D^j\) for \(m_0\ge\lceil d^4\rceil\), using \(B=AD\). Monotonicity then gives \(\|L_N(0)\|_p\ll_{\alpha,d} N^{b_d}\) for
\[
                             b_d=\frac{\log(2B)}{p\log D}
                                 =\frac{1+O_\alpha(d^{-1/3})}{d}.
\]
The expectation bound and the almost-sure upper exponent (Markov and Borel–Cantelli on dyadic \(N\)) transfer to all stronger orderings.

## 3. Matching lower bound and fixed-gap existence

For the lower bound it suffices to construct chains with any fixed positive margin \(r\). Choose \(M_0=d^{C_\alpha}\) so large that a block of \(l\) positions fails confinement within \(M_0 l^{1/\alpha}\) of its start, in some coordinate, with probability \(O_\alpha(d^{-2})\). This follows by the one-coordinate maximal inequality and a union bound. Let \(G_0\) be an integer polynomial in \(d\), with \(G_0^{1/\alpha}\ge d(2M_0+r+1)\). A trial comprises two child blocks of length \(l\) separated by \(G_0l\) unused positions. If both child paths are confined, a gap displacement larger than \((3M_0+r)l^{1/\alpha}\) in each coordinate ensures all values in the second child exceed those in the first by margin at least \(r\); the gap is measured from the first child's last observation to the second child's start. Enlarge \(G_0\) by a constant factor if necessary so the threshold is at most \(1/d\) times the gap scale. This gap event has probability at least \((1/2-C_\alpha/d)^d=2^{-d-O_\alpha(1)}\), independent of both internal paths.

Use \(Q=\lceil d^2 2^d\rceil\) disjoint trials per parent, of parent/child ratio \(J=Q(G_0+2)\). By induction a block of length \(J^j\) supplies a chain of score at least \(2^j\) with probability at least \(1/2\): in each child the score and confinement event has probability at least \(1/2-O_\alpha(d^{-2})\), and the independent gap and two such child events make a successful trial of probability at least \(2^{-d-O_\alpha(1)}\). Failure of all trials has probability \(e^{-c_\alpha d^2}\le1/2\) for large \(d\). For arbitrary \(N\), take many disjoint blocks of the largest such length at most \(N/(\log N)^2\); failure of all blocks is summable along dyadic \(N\). The score then has lower exponent
\[
                       a_d=\frac{\log2}{\log J}
                           =\frac{1-O_\alpha((\log d)/d)}d .
\]
For fixed \(r\) one may start the induction at any fixed child length \(l_0\) with \(l_0^{1/\alpha}\ge r\), and use the gap construction with margin one in normalized units. This makes the polynomial \(G_0\), \(J\), and the lower exponent independent of \(r\).

For fixed \(d\), the conditional block bridge argument in the [one-dimensional companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/stable-walk-lis-fixed-index-exponent.md) works coordinate by coordinate: the endpoint-conditioned prefix likelihood is the product of the one-dimensional density ratios, each bounded below uniformly in its endpoint when that prefix is confined in the corresponding stable-scale band. On a large fixed confinement band the norm-tail bound and the score second moment retain constant probability of a rich prefix. Coarse starting values after normalization are an original copy of the walk. Choose a gap-\(r\) chain from those endpoints only and retain every fixed sufficiently large number of terms to leave room for the bands in all coordinates. Averaging the successful blocks gives \(\mathbb E L_{nm}(r)\ge c_{\alpha,d,r}\mathbb E L_n(r)\mathbb E L_m(r)\). Iterating at one fixed \(n\), then taking \(n\) along the limsup, gives the deterministic mean exponent as in the companion. Its a.s. upper bound follows by dyadic Markov; the lower follows by \(2^{\lfloor\sqrt j\rfloor}\) independent subblocks of size \(2^{j-\lfloor\sqrt j\rfloor}\), half-mean success in each and a summable failure bound. Thinning by taking every fixed number of terms compares any two positive margins.

When \(\alpha\le1\), the one-dimensional occupancy bound of that same companion applies to each coordinate. With probability \(1-O_{\alpha,d}(N^{-3})\) every fixed-width interval in each coordinate contains only \(O_{\alpha,d,r}((\log(2+N))^2)\) sample positions (one log suffices at \(\alpha<1\)), by uniformly anchored future visit counts and a union bound. In a weak chain retain the first term, then the first future term whose increase is at least \(r\) in *every* coordinate from the last retained one. Each discarded term has at least one coordinate in a width-\(r\) interval above the retained value; the entire group charges at most \(d\) occupancy bounds. Hence the cost is polylogarithmic and the ordinary exponent agrees with the fixed-gap one, both in mean and almost surely. For \(1<\alpha<2\) this last comparison is not used.
