# The logarithmic chronological trace rate is sharp at degree three

The \((\log n)^2\) speculation of [Benjamini–Gurel-Gurevich–Lyons, *Recurrence of random walk traces*, Ann. Probab. 35 (2007), pp. 732–733](https://rdlyons.pages.iu.edu/pdf/AOP0204.pdf#page=2) fails even on an unweighted transient tree of maximum degree three. More precisely, for every \(\lambda>0\) the construction below has
\[
 \lim_{n\to\infty}\frac{R(n)}{\log n}
 =\frac{2+\lambda}{\lambda\log 2}\qquad\text{a.s.}
 \tag{1}
\]
Here \(R(n)\) is the maximum resistance from the walk's starting vertex in the **unit-edge trace up to step \(n\)**. In particular \(\lambda=1\) gives the limit \(3/\log 2\). Together with the [universal bounded-degree lower bound](benjamini-gurel-gurevich-lyons-trace-resistance-chronological-rates.md), this makes \(\log n\) the sharp order for universal almost-sure limsup statements at bounded degree. It does not assert an optimal universal numerical coefficient, nor a universal all-time lower bound. The original paper itself raised both the squared-log suggestion and the possibility that no unrestricted rate exists; the bounded-degree sharpness is the additional statement here.

Attaching finite bushes as holding traps is classical; e.g. [Lyons–Peres, *Probability on Trees and Networks*, Exercise 13.1](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf#page=445) uses attached unary trees for zero speed. The point here is an exponentially calibrated tree clock and an exact a.s. chronological resistance equivalent, rather than a zero-speed statement or the stopped finite-target bounds of [Benjamini–Gurel-Gurevich–Schramm, §6](https://arxiv.org/pdf/0902.0115#page=11). Targeted searches did not locate the same all-time trace bound.

## 1. Tree and clock upper bound

Subdivide every edge of the rooted infinite binary tree once. Call the subdivision vertices between old depths \(j-1\) and \(j\) the level-\(j\) subdivision vertices; their distance from the root \(o\) is \(2j-1\). To each such vertex attach, by one edge, the root of a full finite binary tree, with all leaves at distance \(h_j=\max(1,\lfloor\lambda j\rfloor)\) from the attachment vertex. No old vertex receives a trap. The graph is a simple tree of maximum degree three. The usual split flow along the skeleton still has finite energy: the \(2^j\) old edges crossing from depth \(j-1\) to \(j\) carry current \(2^{-j}\) through each of their two subdivision edges, and \(\sum_{j\ge1}2^{1-j}<\infty\).

Let \(\sigma_j\) be the first time at any level-\(j\) subdivision vertex. These stopping times are finite almost surely by transience: all vertices reachable before any fixed level form a finite graph. Suppress complete trap excursions and denote the first hit of level \(j\) in skeleton steps by \(\widehat\sigma_j\). The embedded walk is simple random walk on the subdivided tree. Indeed, at a subdivision vertex each attempt chooses the two skeleton neighbors or its trap with equal probability; the latter returns almost surely before the next attempt. Thus the winning skeleton neighbor is uniform. At an old vertex the original transitions require no suppression.

From the root the old vertices occur on even-numbered skeleton steps, since they are at even distances. At such a vertex the conditional drift of distance from \(o\) is at least \(1/3\), and at a subdivision vertex it is zero. When stopped at \(\widehat\sigma_j\wedge N\), distance is at most \(2j-1\), and at least half the steps before this stop start at an old vertex. Summing expected increments and letting \(N\to\infty\) gives \(E\widehat\sigma_j\le6(2j-1)\).

The conditional mean duration before the next skeleton step, started at a level-\(i\) subdivision vertex, is \(2^{h_i}\). The number of failed attempts (trap excursions) before selecting a skeleton neighbor is geometric with mean \(1/2\). A full excursion into this trap and back has mean \(2(2^{h_i}-1)\): in the finite graph consisting of this trap plus its attachment, the two vertices of the attachment edge have resistance one, there are \(2^{h_i}-1\) edges, and the trip from the attachment to the trap root is exactly one step. Apply the commute-time formula. Add one step for the actual skeleton move. At an old vertex the duration is one.

All subdivision levels before the first hit of level \(j\) are less than \(j\). Using the conditional duration bound at each successive skeleton step, and that not yet hitting level \(j\) is known before that step, gives
\[
 E\sigma_j\le 6(2j-1)\max(1,2^{h_j})=O_\lambda(j\,2^{\lambda j}).
\]
For every fixed \(\varepsilon>0\), Markov's inequality and Borel–Cantelli imply \(\sigma_j\le2^{(\lambda+\varepsilon)j}\) for all sufficiently large \(j\), almost surely.

## 2. Lower clock and visited deep leaves

Fix \(0<\eta<1\). At time \(\sigma_i\) there is probability \(1/3\) that the next step enters the attached trap. Starting at distance one in that trap, the distance evolves with outward probability \(2/3\) and inward probability \(1/3\) until it hits a leaf or the attachment. The gambler's-ruin chance of hitting depth \(h_i\) first is \(1/[2(1-2^{-h_i})]\ge 1/2\). After reaching depth \(h_i\), every departure from it starts one step inward and has probability
\[
  \frac{2^{-h_i}}{1-2^{-h_i}}
\]
of reaching the attachment before returning to depth \(h_i\). This is the same gambler's-ruin calculation at \(h_i-1\). In the next \(M_i=\lfloor 2^{(1-\eta)h_i}\rfloor\) steps there are at most \(M_i\) such attempts; by the strong Markov property and the union bound their chance of any success is \(O(2^{-\eta h_i})\).

Call level \(i\) successful if its first move after \(\sigma_i\) enters the trap, that excursion reaches a leaf, and it then takes at least \(M_i\) steps to return to the attachment. This is decided by \(\sigma_{i+1}\) (one must exit the trap first), and conditional on \(\mathcal F_{\sigma_i}\) its probability is at least \(1/12\) for all sufficiently large \(i\). A success guarantees both \(\sigma_{i+1}-\sigma_i\ge M_i\) and a visited vertex at distance \(2i-1+h_i\) from \(o\).

Iterating the conditional failure bound, the probability of no success over \(i=\lceil(1-\eta)j\rceil,\ldots,j-1\) is exponentially small in \(j\), with no independence assumption. Borel–Cantelli gives an eligible success for every sufficiently large \(j\). Consequently
\[
 \liminf_j j^{-1}\log_2\sigma_j\ge\lambda(1-\eta)^2,
 \qquad
 \liminf_j j^{-1}\max_{t\le\sigma_j}d(o,X_t)\ge(2+\lambda)(1-\eta).
\]
Send \(\eta\downarrow0\) on a countable sequence and similarly use the upper clock bound with \(\varepsilon\downarrow0\).

On any tree the connected trace contains the unique full path from the root to each visited vertex, so \(R(n)=\max_{t\le n}d(o,X_t)\). For \(n\in[\sigma_j,\sigma_{j+1})\), no trap above level \(j\) has been entered, and the maximum distance is at most \(\max(2j,2j-1+h_j)\). The preceding leaf lower bound then squeezes \(R(n)/j\) to \(2+\lambda\), while the two adjacent clock limits squeeze \((\log n)/j\) to \(\lambda\log 2\). This proves (1).
