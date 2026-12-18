# A finite Bessel determinant for Aldous's drift–jump Hammersley stationary law

## Statement and priority

Consider \(k\) ordered particles \(0<X_1<\cdots<X_k\) on the half-line. Between Poisson events they have velocity \(\dot X_i=X_i\); each point \((x,s)\) of a rate-one planar Poisson process moves the least particle strictly to the right of \(x\) to \(x\), if there is such a particle. This is precisely [Aldous's Open Problem (3.1), posted February 2018](https://www.stat.berkeley.edu/~aldous/Research/OP/left_Hamm.html), which requests a fairly explicit description of the invariant distribution. The process and a Poissonized patience-sorting description of its limiting distribution already occur in [Aldous–Diaconis's 1993 notes, §4.1, (40)–(43)](https://www.stat.berkeley.edu/~aldous/Research/OP/patience.pdf#page=36); the text says it does not extract useful information from the balance equation. We derive the following finite-dimensional closed formula, not a new invariant-measure existence claim.

For \(0\le t_1\le\cdots\le t_k\), put \(T=t_k\), \(r=k-1\), \(h_i=T-t_i\), and \(b_i=r-i\) for \(1\le i\le r\). Then the unique stationary law satisfies
\[
 \mathbb P(X_i>t_i,\ 1\le i\le k)
  =e^{-T}\det_{1\le i,j\le r}\left[
     \sum_{m\ge0}\frac{h_i^{\,m-b_i}}{(m-b_i)!}
                         \frac{1}{(m-b_j)!}\right].
 \tag{1}
\]
Terms with negative factorial arguments are zero (whatever the numerator), and \(0^0=1\). Equivalently, the entry is \(h_i^{(i-j)/2}I_{j-i}(2\sqrt {h_i})\), with \(I_{-q}=I_q\), and with the continuous power-series interpretation at \(h_i=0\). The \(0\times0\) determinant for \(k=1\) is 1. Arbitrary real thresholds can be reduced to this case by taking the running maximum with zero, because the particles are strictly ordered. This specifies the full stationary law for every \(k\), compatibly, hence also the infinite process's stationary finite-dimensional marginals.

Closely related exact primary prior: [Gessel 1990, §7](https://people.brandeis.edu/~gessel/homepage/papers/dfin.pdf#page=24) gives the ordinary finite Bessel determinant for the one-threshold longest increasing subsequence; this is exactly the specialization \(t_1=\cdots=t_{k-1}=0\). [Borodin–Olshanski 2004, Theorems 2.3 and 3.3](https://arxiv.org/pdf/math-ph/0402064) identify the Poissonized Young process on admissible curves (including the horizontal pure-birth line) and give its full space–time discrete-Bessel correlation kernel. In particular their theorem gives the probabilities here via infinite-lattice space–time gaps. The additional statement in (1) is the explicit collapse for every ordered multithreshold event to a **finite \((k-1)\times(k-1)\) determinant**, with row-dependent parameters and ordinary modified Bessel functions. A targeted search did not locate this finite formula in those papers or elsewhere; the result is consciously stated as a concrete formula, not as previously unknown abstract determinantal structure.

## 1. The stationary process and a horizontal Poisson growth event

Let \(\Pi\) be a rate-one Poisson process on the positive quadrant with coordinates \((x,u)\). For each \(u>0\), \(Z_i(u)\) is the least horizontal endpoint of an increasing chain of \(i\) points in \(\Pi\) with vertical coordinate at most \(u\), ordered increasingly in both coordinates. Equivalently, it is the \(i\)th patience pile top after scanning the points in vertical order, with the horizontal coordinate as the card value. The equivalence follows by updating the array of least endpoints when inserting one new value \(x\): precisely the least top exceeding \(x\) changes to \(x\). This update applies first inside finite rectangles and is consistent as the rectangles increase. For fixed \(u>0\), all first \(k\) endpoints exist almost surely: choose increasing disjoint vertical subintervals of \((0,u]\), then successively look for a point in each with horizontal coordinate larger than the one previously found. Endpoints are attained and strictly ordered, by local finiteness and distinct coordinates, and dropping the last point of a realizing chain shortens its last horizontal endpoint strictly.

Set \(X_i(s)=e^s Z_i(e^s)\). Under \((x,u)\mapsto (ux,\log u)\), the point intensity remains Lebesgue, since the absolute Jacobian determinant is 1. Between insertions the scaled coordinates have velocity \(X_i\); the leftward updates are exactly those of the stated process. On every bounded time interval, a finite initial \(X_k\) yields a deterministic upper bound for the coordinates from the drift, so the first \(k\) event recursion is well-defined. A translation of \(s\) is equivalent to an area-preserving diagonal dilation of \(\Pi\), giving stationarity of the whole process, not only equality of marginals. The future transformed strip is independent of the past.

For uniqueness couple any two finite positive initial configurations with the same future noise. Undo scaling, and represent each ordered initial configuration by inserting its \(k\) coordinates in increasing order before future points. Choose \(a>0\) less than all initial coordinates in the two configurations. Future points in the strip \(0<x<a,\ u>1\) almost surely provide an increasing \(k\)-chain by a finite vertical time: successively wait in \(k\) fixed disjoint increasing horizontal subintervals of \((0,a)\). Once this happens, the first \(k\) least endpoints are all below \(a\) and hence depend only on points below \(a\); they agree in both copies forever by the update rule. The same coupling works by first conditioning on any two random initial configurations independent of the future. In particular stationarity is unique.

At time \(s=0\), horizontal truncation gives
\[
  X_i>t\quad\Longleftrightarrow\quad
  \lambda_1(t)\le i-1,
 \tag{2}
\]
where \(\lambda(t)\) is the RSK shape of the points of \(\Pi\) in \((0,t]\times(0,1]\), read in *horizontal* order with the vertical coordinates as the letters. The order swap does not change the longest increasing-chain length, and using this order makes \(\lambda(t)\) grow by adding boxes as \(t\) increases. The equivalence uses precisely the RSK longest increasing-subsequence property.

## 2. Growth with delayed rows: continuous sign cancellation

Use the transposed diagram \(\eta(t)=\lambda(t)^\top\). On (2) for all the chosen thresholds, \(\eta\) has at most \(r=k-1\) rows through time \(T\). Row \(i\) cannot acquire its first box on or before \(t_i\), and conversely these \(r\) delay conditions plus no row beyond \(r\) are the whole event: at \(t_i\) row \(i\) must be empty, which forces all rows below it to be empty. Since the shape only grows, it is equivalent to not jumping in that row before its release time. Exact equality with a jump time has probability zero. In the degenerate case \(T=0\) the result is immediate, so assume \(T>0\).

Let the specified final row lengths be \(\eta_1\ge\cdots\ge\eta_r\ge0\), with particle endpoints \(p_i=b_i+\eta_i\), \(p_1>\cdots>p_r\ge0\). Regard a box insertion in row \(i\) as a unit upward jump of walker \(i\), initially at \(b_i\), with allowed jump times in \((t_i,T]\). A legal Young path is precisely a noncolliding such system with those ordered endpoints. Its volume means the Lebesgue measure of the chronologically ordered jump times for each box order, summed over legal orders. One walker from \(b_i\) to \(p_j\) has volume \(h_i^{p_j-b_i}/(p_j-b_i)!\). Thus
\[
 V_{\boldsymbol t}(\eta)=
 \det_{i,j\le r}\frac{h_i^{p_j-b_i}}{(p_j-b_i)!}.
 \tag{3}
\]
Here is the staggered-start justification, without invoking a determinantal result for delayed paths. Expand the determinant into signed independent walker trajectories. With full Lebesgue measure, all jumps occur at distinct times. At the first collision, both colliding walkers are released: an unreleased walker has larger index than every released one and so starts strictly lower than every released walker's lowest possible position. Two unreleased walkers are distinct. The first collision is between exactly two, since previously all positions were distinct. Swap their future jump times after collision. Endpoints exchange; prior histories and the first collision remain the same. This is a measure-preserving involution, as it is a reordering of the finitely many time coordinates on each given global jump-order simplex (the total number of jumps does not depend on the endpoint permutation). This cancels the terms with collisions. With unit jumps every order reversal needs a collision, so surviving trajectories have the identity assignment, and are exactly the legal Young paths. The argument also works at coincident release times or releases equal to \(T\).

With all release times zero and \(T=1\), (3) gives
\[
 \det_{i,j\le r}\frac{1}{(p_j-b_i)!}
   =\frac{f^\eta}{|\eta|!},
 \tag{4}
\]
because each standard tableau is one ordered box-growth path and each has the same unit-interval jump-time simplex volume \(1/|\eta|!\). This is the usual dimension determinant, also derived here by the same cancellation.

## 3. From RSK path probabilities to the finite matrix

For \(m\) points in the strip up to \(T\), the unconditional joint density of their ordered horizontal coordinates is \(e^{-T}\) on the \(m\)-simplex. The vertical-coordinate rank permutation, independently, is uniform among \(m!\) possibilities. For any fixed legal growth path ending in \(\eta\), its transpose specifies the recording tableau of ordinary row-insertion RSK. There are \(f^{\eta^\top}=f^\eta\) insertion tableaux, hence exactly that many rank permutations with this path. Accordingly (2) has probability
\[
 e^{-T}\sum_{\eta:\ell(\eta)\le r}\frac{f^\eta}{|\eta|!}
                                  V_{\boldsymbol t}(\eta).
 \tag{5}
\]
Substitute (3) and (4), and sum over \(p_1>\cdots>p_r\ge0\) by Cauchy–Binet. Reversing the order of the intermediate indices incurs the same factor in both determinants, so no sign remains. First truncate \(p_i\le M\); by (5) all truncated summands are nonnegative, and each single matrix-entry sum converges absolutely by the factorials. Let \(M\to\infty\) to obtain (1). For the Bessel expression use \(m=\max(b_i,b_j)+\ell\) and the defining integer-order power series. In the all-zero-except-final thresholds the row and column powers of \(T\) cancel against each other in the determinant, giving exactly Gessel's one-threshold formula. The first two dimensions are \(e^{-t_1}\) and \(e^{-t_2}I_0(2\sqrt{t_2-t_1})\).

Also, on the strictly ordered positive chamber the joint density is the signed full mixed derivative in the thresholds of (1). The survival is smooth there; integration on boxes whose closure lies in the chamber follows by inclusion–exclusion and the fundamental theorem of calculus, and there is no outside mass by strict ordering and positivity. This is an optional density formulation, not another theorem.
