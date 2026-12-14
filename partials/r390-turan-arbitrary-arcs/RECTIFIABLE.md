# Müntz nonspanning on every rectifiable plane arc, with a length bound for Macintyre paths

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Companion to [A one-sided Turán inequality for exponential sums on arbitrary complex curves](PROOF.md). The issue left open here is a general **nonrectifiable** arc, or the full Macintyre conjecture with no control on the cost of crossings.

## 1. Statements and context

Let $\Lambda\subset\mathbb R$ be a set of distinct real frequencies, locally finite, with
$$
\sum_{\lambda\in\Lambda\setminus\{0\}}\frac1{|\lambda|}<\infty. \tag{1}
$$
Both signs are allowed simultaneously. Write $E_\lambda(z)=e^{\lambda z}$.

**Theorem 1.** On every nonconstant rectifiable plane path $\gamma$, each $E_\beta$, $\beta$ real and outside $\Lambda$, has strictly positive uniform distance from the finite linear span of the $E_\lambda$, $\lambda\in\Lambda$. On crossings of a vertical strip of fixed positive width, with a fixed upper bound on length and fixed real position of the strip, this distance is uniform over the paths. In particular the span is not dense in $C(\gamma)$. In fact it has infinite codimension after closure, by adjoining an arbitrary finite list of new exponents and applying the result to one at a time.

Thus for positive integer powers with $\sum_n1/p_n<\infty$, Korevaar's [Problem 9.9, Hayman–Lingham](https://arxiv.org/pdf/1809.07200#page=201) holds on all rectifiable Jordan arcs: restrict to a nonconstant subarc in a disk avoiding zero, use a branch of $\log$, and pull back the obstruction. A continuous function on this subarc extends continuously to the full arc.

**Theorem 2.** Let $f(z)=\sum_{p\in P}c_p z^p$ be nonconstant entire, with $P$ consisting of nonnegative integers and satisfying (1). If $f$ stays bounded on a continuous path tending to infinity, then for every fixed $A>0$, for all sufficiently large $R$ every crossing from $|z|=\sqrt R$ to $|z|=R$ along the path, staying in that annulus, has length greater than $R^A$ (infinite length allowed). Equivalently for the proof, even the length of the logarithmic lift must exceed $R^A$ for all sufficiently large $R$.

In particular no escape path with polynomially bounded lengths of such crossings along a sequence of radii works. The location of a crossing in angle and its winding are unrestricted.

Older references include A. M. Gaisin, [Strong incompleteness of a system of exponentials, and Macintyre's problem](https://doi.org/10.1070/SM1992v073n02ABEH002547) (1992); R. A. Gaisin, [Interpolation sequences and nonspanning systems of exponentials on curves](https://doi.org/10.1070/SM9370) (2021), §4 Theorem 5 and Corollary 1; and A. M. Gaisin–R. A. Gaisin, [Equivalent conditions of strong incompleteness of exponential system](https://doi.org/10.13108/2025-17-4-23) (2025), pp. 24–25 for the Macintyre question. In particular the 2021 paper treats two-sided strong nonspanning with respect to strips, with no common bound on path length, under the summability and additional local concentration condition (1.6). We dispense with concentration conditions but our crossing estimate depends on length. The distinction matters even for integers, as shown below.

## 2. Removing a frequency band near an endpoint

Adjoin the target exponent $\beta$ to the frequency set when appropriate, so it suffices to bound one coefficient of a finite exponential sum by its uniform norm. Constants $C$ in the next estimates are absolute and may change between displays.

Take dyadic $N=2^j$, $j\ge1$, and put
$$
K=K_j=j+1+\#\{\lambda\in\Lambda:|\lambda|\le 3N\},
\qquad \delta=\delta_j=K/N,
$$
where $\Lambda$ now includes any adjoined frequency. There is a cutoff $b_j\in[N,3N/2]$, depending only on this set and $j$, such that
$$
\prod_{|\lambda|\le 3N}
\min(1,\,||\lambda|-b_j|/N)\ge e^{-C K}. \tag{2}
$$
Indeed the integral of $\log^+(1/|v-u|)$ over $1\le u\le3/2$ is uniformly bounded for all $v$, so average the negative logarithm of the product. In particular there is no frequency of absolute value $b_j$.

Let $F$ have frequencies from this set with $|\lambda|\le 3N$ and be bounded by $M$ on a compact path $\Gamma$ of horizontal endpoint separation at least $2\delta$. Let $q$ be its terminal point. Set
$$
H_+(z)=\sum_{\lambda>b_j}c_\lambda e^{\lambda z}.
$$
For every $p$ with $\Re p\le\Re q$,
$$
|H_+(p)|
\le M \exp\left\{ C K(1+\log(1+|p-q|/\delta))
       -N(\Re q-\Re p)\right\}. \tag{3}
$$
There is a reflected estimate at the initial endpoint $q_-$ for $H_-=\sum_{\lambda<-b_j}c_\lambda E_\lambda$, on $\Re p\ge\Re q_-$ with the sign of the horizontal displacement reversed. No monotonicity of the path is needed.

To prove (3), take the terminal portion from the last time at distance $\delta$ from $q$. Its diameter is between $\delta$ and $2\delta$ and it lies in the closed $\delta$-ball about $q$. Put $w=q-\delta$. On this subarc, $e^{3N(z-w)}F(z)$ has nonnegative frequencies and modulus at most $M e^{6K}$. The companion one-sided inequality (1), at the points $w+i r/N$ with $r=0,\ldots,K$, gives
$$
|F(w+i r/N)|\le M e^{C K}. \tag{4}
$$

Here is the uniform spectral projection step, including nearly colliding exponents. Use the distinct nodes $u_\lambda=e^{i\lambda/N}$ for $|\lambda|\le3N$ (their arguments lie in $[-3,3]\subset(-\pi,\pi)$), and let $P(X)$ be their monic product $\prod_\lambda (X-u_\lambda)$. There exists a polynomial $B$ of degree less than the number of nodes with $B(u_\lambda)={\bf1}_{\lambda>b_j}$ and coefficient $\ell^1$ norm at most $e^{C K}$. Indeed use the positively oriented boundary $\mathcal C$ of the sector
$$
1/2<|\zeta|<2,\qquad b_j/N<\arg\zeta<(3+\pi)/2.
$$
On the two circular arcs and upper-angle ray, distances to all nodes have a fixed positive lower bound. On the lower-angle ray the distance to $u_\lambda$ is at least $c\min(1,|\lambda-b_j|/N)$, by the indicated ranges of arguments. Thus $|P|\ge e^{-C K}$ throughout the contour by (2). Use
$$
B(X)=\frac1{2\pi i}\int_{\mathcal C}
\frac{P(\zeta)-P(X)}{(\zeta-X)P(\zeta)}\,d\zeta .
$$
The polynomial quotient in the numerator has coefficient sum bounded by $e^{C K}$ by expanding powers on $|\zeta|\le2$. Evaluation at a node reduces to the Cauchy integral of $1/(\zeta-u_\lambda)$. This proves the assertion, with the empty positive-frequency set interpreted as the zero projection.

Applying this polynomial as a combination of vertical shifts in (4) gives the same bound for $H_+(w)$, and in fact for $H_+(w+iy)$, $|y|\le\delta$, since the very same one-sided estimate gives (4) at these shifted sample sets. For $Q(z)=e^{-b_j(z-w)}H_+(z)$ the frequencies are nonnegative. Applying the companion inequality to this vertical segment bounds
$$
|Q(p)|\le M e^{C K}(1+|p-w|/\delta)^K
$$
for $\Re p\le\Re w$. Restoring the exponential gives (3) in that region. For $\Re w<\Re p\le\Re q$ apply the same inequality to $e^{3N(w-z)}Q(z)$ **after reflection** $z\mapsto -z$, since all frequencies of $Q$ are at most $3N$. The extra cost is at most $e^{3K}$, so (3) holds throughout after changing $C$. Reflection and reversal give the initial-end estimate; one may equally perform the projection with $-\Lambda$ since (2) depends only on the absolute values.

## 3. Summing the losses

Use $N=2^j$ and $\delta_j$ as above. Then
$$
S_J=\sum_{j\ge J}\delta_j\longrightarrow0 \qquad(J\to\infty) \tag{5}
$$
by (1): each nonzero frequency costs at most $C/|\lambda|$ in the sum from $j=1$ onwards. For a path of length at most $L$ define the budget
$$
B_J(L)=C_1 S_J(1+\log(1+L/S_J)), \tag{6}
$$
with a sufficiently large absolute $C_1$. If the initial path has endpoints of real parts $a<b$ with
$$
W=b-a>2 B_J(L), \tag{7}
$$
then from any finite $F$ bounded there by $M$ we can discard all terms $|\lambda|>b_J$, retaining the bound $C M$ on a subpath with horizontal endpoint separation at least $W-B_J(L)$.

To see this, cut downwards in $j$, starting sufficiently high that initially $|\lambda|<b_{j+1}$ for all terms. At each step $|\lambda|<b_{j+1}\le3N$. Orient the current path from its left to its right endpoint $q_-,q_+$ (these need not be its extreme points) and parametrize it by arclength $s\in[0,\ell]$. With $x(s)=\Re z(s)$ and $x_\pm=\Re q_\pm$, call a point left-bad or right-bad, respectively, if
$$
x(s)-x_- \le A\delta_j(1+\log(1+s/\delta_j)),
\qquad
x_+-x(s) \le A\delta_j(1+\log(1+(\ell-s)/\delta_j)).
$$
Here $A$ is a sufficiently large absolute constant. Provided the two bad sets are disjoint, take the last left-bad time and the first following right-bad time. Each of the defining bounds is an equality at its respective cut by continuity. On the retained closed subpath both exponential tails satisfy $|H_\pm|\le M_{\rm current} e^{-K_j}$ by (3), since distance to an endpoint is at most arclength to it. The new norm is bounded by $(1+2e^{-K_j})M_{\rm current}$, and these factors have bounded product since $K_j\ge j+1$.

The horizontal loss is the sum over the two removed lengths $s_{j,\pm}$ of
$$
A\delta_j(1+\log(1+s_{j,\pm}/\delta_j)).
$$
All removed pieces over all stages have disjoint parameter interiors, so $\sum s_{j,\pm}\le L$. Jensen's inequality bounds the accumulated loss by
$$
2 A S_J(1+\log(1+L/(2 S_J)))\le B_J(L).
$$
The same bound applies to the loss so far **plus** the two prospective thresholds at any one parameter of the current path: the two arclengths to that parameter sum to the full current remaining length. Consequently (7) guarantees that the bad sets are disjoint at every stage, and the current width is greater than $2\delta_j$ as required in (3). This proves the assertion.

## 4. Conclusions

For a fixed strip crossing of positive width and a fixed length cap, choose $J$ satisfying (7) by (5)–(6), with $|\beta|<b_J$. The remaining frequencies lie in a fixed finite set. The retained subpath has diameter at least $W/2$, so its norm bounds the coefficient of $\beta$ uniformly. For clarity, translate the initial point of the retained path to zero. For this fixed finite set, the coefficient norm of the translated sum is controlled uniformly by its sup on compact connected subsets containing zero in the closed $L$-disk of diameter at least $W/2$ (the diameter condition is on the subsets). Otherwise normalize the coefficient norm to one, take convergent coefficient and Hausdorff subsequences, and obtain a nonzero analytic function vanishing on a nondegenerate continuum, impossible. Undoing translation affects the absolute coefficient by the real exponential at the initial point, controlled in the fixed strip. This proves Theorem 1 for paths with nonconstant real part, by restricting to a crossing if necessary.

For a vertical interval of positive length write $z=x+iy$. Shift the target to frequency zero. For each sufficiently large $|\lambda-\beta|$, the probability measure assigning equal mass to $\pm\pi/(2|\lambda-\beta|)$ annihilates the frequency $\lambda-\beta$. Their infinite convolution exists as the law of an absolutely convergent sum and has arbitrarily small support radius upon cutting the tail far enough. For the remaining finitely many nonzero differences, a complex measure of total mass one on two arbitrarily close points can annihilate each individual frequency (choose distinct phase values and solve the two linear equations). Convolve and translate to fit the interval. This separates the target and completes the proof.

For Theorem 2 let $W=\frac12\log R$. An annular crossing lifts continuously to a path with real parts in $[W,2W]$, and its lifted length is at most its original length for $R\ge1$. Suppose along an unbounded sequence we have lifted lengths $L\le R^A$ and a common bound $M$ for $f$. Choose $J$ fixed so large that the positive exponent $\beta$ of a chosen nonzero coefficient lies below $b_J$ and, by (5)–(6), $2B_J(R^A)<W$ for all large $R$. Truncate the entire series at any sufficiently high degree to get a finite exponential sum bounded by $M+1$ on each lifted crossing, retaining the chosen coefficient. The conclusion of §3 gives a bound $C(M+1)$ on a retained subpath of diameter at least $W/2$ for the fixed low-frequency sum. Translate a portion of diameter at least one, taken from an endpoint up to the first point at unit distance, into a fixed disk (its diameter is between one and two). The same finite-dimensional compactness argument now gives
$$
|c_\beta| e^{\beta W}\le C_{J,\Lambda}(M+1),
$$
impossible as $R\to\infty$.

## 5. Scope comparison

A concrete illustration of (1) without the additional concentration condition (1.6) of R. A. Gaisin (2021) is obtained by taking, for large integers $n$, consecutive positive integers starting at $N_n=2^{3n}$ in blocks of size $m_n=\lfloor N_n/(n(\log n)^2)\rfloor$. The reciprocal sum converges. At $\lambda=N_n$ the integral of the local counting function of the other nodes divided by the radius, up to radius $\lambda$, is at least $(m_n-1)\log(N_n/m_n)$. A nondecreasing majorant $w$ with those values has divergent $\int_1^\infty w(t)t^{-2}\,dt$, by integrating on the disjoint intervals $[N_n,2N_n]$. Thus the extra hypothesis fails, while Theorem 1 applies even with both signs.

In general a fixed horizontal width and no bound on length are not covered by (6) merely from (1): the estimates use Jensen with the sum of all removed lengths. No conclusion about the unrestricted Macintyre conjecture or every Jordan arc is inferred.
