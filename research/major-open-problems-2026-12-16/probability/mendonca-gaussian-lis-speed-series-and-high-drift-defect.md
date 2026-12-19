# Biased Gaussian LIS speed: an exact convergent series and the first high-drift defect

For iid \(X_j\sim N(\mu,1)\), \(\mu>0\), let \(S_0=0\), \(S_j=\sum_{i=1}^j X_i\), and \(a(\mu)=\lim_{N\to\infty}\mathbb E_\mu\operatorname{LIS}(S_0,\dots,S_{N-1})/N\). Write \(v(\mu)\) for its asymptotic variance per observation and \(\lambda(\mu)\) for the strict upper-record rate. There are almost surely no ties; \(p=\Phi(\mu)\) is the fraction of strictly positive increments.

1. For **every** \(\mu>0\), the speed and variance have the explicit finite-Gaussian-integral series (2) below, with exponentially small truncation error on compact subsets of \(\mu>0\). Both are real analytic and \(a'(\mu)>0\).
2. As \(\mu\to\infty\), the first discrepancy from the positive-increment density has a three-step mechanism and an exact equivalent:
\[
 \Phi(\mu)-a(\mu)\sim \frac{3\sqrt3}{8\pi}\,\mu^{-2} e^{-4\mu^2/3},
 \qquad
 a(\mu)-\lambda(\mu)\sim\frac{e^{-\mu^2}}{4\sqrt\pi\,\mu}.                         \tag{1}
\]
The two discrepancies have different exponential scales.

**Primary positioning.** [Mendonça, *Records, drift, and the longest increasing subsequence of biased Gaussian random walks*, 2026](https://arxiv.org/pdf/2605.29185v2#page=8), §VII, identifies deriving \(a(p)\) as the main open problem; §IV.B reports high-drift numerical saturation near \(p\), and §IV.D gives the known Spitzer record formula. We give an exact convergent integral expression for all positive Gaussian drifts, not a closed elementary expression, and resolve the high-drift corrections in (1). The [companion](mendonca-positive-drift-lis-crossover-and-clt.md) proves the small-drift order and an iid regeneration CLT; the cut mechanism there credits [Sznitman–Zerner](https://doi.org/10.1214/aop/1022874818) and the related one-dimensional use by [Hu–Song–Zhou–Zhou](https://arxiv.org/pdf/2610.02727#page=21). We reuse regeneration, not claim it as new. Targeted searches did not locate the Gaussian series or the high-drift defect law.

## 1. Finite order regions and the speed series

For each \(d\ge1\) and vector of \(d\) increments define \(Y_d=\operatorname{LIS}(S_0,\dots,S_{d-1})\). Let \(I_d\) be the finite order region
\[
  S_d>0,\quad 0<S_j<S_d\ (0<j<d),\quad
  \nexists\, 0<j<d:\ 
       \max_{0\le i<j} S_i<S_j<\min_{j<i\le d} S_i .
\]
This is a finite union of open polyhedral order cells, with the null tie hyperplanes omitted in the Gaussian case. To enumerate its cells, enumerate rank words of the \(d+1\) positions with minimum first and maximum last, and discard each with a separating interior position as defined above. On each cell \(Y_d\) is the ordinary integer LIS score of the first \(d\) ranks. Thus every summand below is specified by finitely many integrals of the product density \((2\pi)^{-d/2}\exp(-\sum_{j=1}^d (x_j-\mu)^2/2)\) over explicit cones. For example, \(I_1=\{X_1>0\}\), \(I_2=\varnothing\), and \(I_3=\{0<S_2<S_1<S_3\}\), with \(Y_3=2\) there. Define
\[
 \begin{split}
 Q(\mu)&=\sum_{d\ge1}d\,\mathbb P_\mu(I_d),\\
 a(\mu)&=\frac{\sum_{d\ge1}\mathbb E_\mu[Y_d\mathbf1_{I_d}]}{Q(\mu)},\\
 v(\mu)&=\frac{\sum_{d\ge1}\mathbb E_\mu[(Y_d-a(\mu)d)^2\mathbf1_{I_d}]}{Q(\mu)} .
 \end{split}                                                                       \tag{2}
\]
The variance here is both the limit of \(\operatorname{Var}(L_N)/N\) and the variance in the regenerative central limit theorem. The same order-region identities, with weak score for ties and the displayed strict cut test, hold for any iid law of positive mean with a finite two-sided exponential moment.

To see (2), extend the walk to two-sided iid increments and call \(j\) a cut if \(S_i<S_j<S_k\) for all \(i<j<k\). Let \(p_*=\Pr_\mu(S_l>0\text{ for all }l\ge1)>0\). The cut event at 0 is the intersection of two independent strict survival tests, so its probability is \(p_*^2\). The event that 0 and \(d\) are consecutive cuts is exactly \(I_d\), strict survival of the reversed past before 0, and strict survival of the future shifted down by \(S_d\) after \(d\). Both outer events use independent increments disjoint from the \(d\) internal increments. Indeed on the outer events and the initial inequalities, past sites are below every internal position and future sites are above every internal position, so whether any internal position is a cut is decided by these same finite order comparisons. Hence, if \(D,Y\) are the next gap and its half-open slab score under conditioning on cut 0,
\[
                     \Pr_\mu(D=d,Y=y\mid 0\text{ is a cut})
                           =\Pr_\mu(I_d,Y_d=y).                                   \tag{3}
\]
Here \(D,Y\) on the left refer to the unshifted two-sided walk before the indicated conditioning. In particular \(\sum_d\Pr_\mu(I_d)=1\) and \(Q=\mathbb E[D\mid 0\text{ cut}]=p_*^{-2}\). The iid renewal law, exact addition of LIS across slabs, and renewal reward formulas are proved in §§2–3 of the companion, including an exponential moment for \(D\). Briefly, each candidate ascending record tests strict survival; on failure the first subsequent visit below it has an exponential defective tail by Chernoff, and the distance back to the running maximum has an exponential tail, by splitting the failure time at a small multiple of the tested distance. The wait to a fresh record above that distance has an exponential moment with a cost exponential in the distance. The defective exponential moment of the failed trial plus recovery therefore tends to \(1-p_*<1\) as its exponent goes to zero. Iteration and conditioning at a successful record give the exponential gap tail. This applies to (3) because conditional on cut 0 the fresh future is exactly the strict-survival law. The renewal speed is \(\mathbb EY/\mathbb ED\), and the variance is \(\mathbb E(Y-aD)^2/\mathbb ED\), proving (2).

Fix \(\mu_0>0\) and allow a nearby complex drift \(z\). Relative to \(\mu_0\), the entire Gaussian likelihood for a \(d\)-step path is
\[
  R_z=\exp\!\left((z-\mu_0)\sum_{j=1}^d(X_j-\mu_0)
                                  -d(z-\mu_0)^2/2\right),
 \qquad \mathbb E_{\mu_0}|R_z|^2=e^{d|z-\mu_0|^2}.
\]
The gap tail from (3) and Cauchy–Schwarz bound any relevant summand with a fixed polynomial weight in \(d,Y_d\) by \(C d^C\exp[-c d/2+d|z-\mu_0|^2/2]\). Normal convergence on a complex neighborhood follows. Each finite Gaussian integral is entire, by Gaussian domination on compact \(z\)-sets, and the denominator stays nonzero locally since \(Q(\mu_0)>0\). For the variance first sum the three contributions with weights \(Y_d^2,Y_dd,d^2\), then insert the analytic \(a\). This proves real analyticity and, by finite covers, exponential truncation on compact positive real intervals.

For \(a'(\mu)>0\), couple \(\mu\) and \(\mu+\delta\) by adding \(\delta j\) to each position, \(0<\delta<1/2\). Each cut at \(\mu\) remains a cut, and local scores on those slabs cannot drop. In a slab with \(X_1,X_3\in(1,2)\) and \(X_2\in(-\delta,0)\), the finite path belongs to \(I_3\) and its score rises from two to three. Conditional on cut 0, (3) gives this event probability at least \(c_\mu\delta\). Applying the renewal reward formula on the common \(\mu\) slabs gives \(a(\mu+\delta)-a(\mu)\ge c_\mu p_*^2\delta\). Analyticity then yields the positive derivative.

## 2. A rarity bound for long slabs at high drift

If \(I_d\) occurs, every interior position \(j=1,\ldots,d-1\) is one endpoint of a nonpositive-displacement interval of times entirely in \([1,d-1]\). Indeed it has an earlier position of at least its height or a later position of at most its height; neither boundary time 0 nor \(d\) can be the other endpoint. The union of these intervals has total length at least \((d-1)/2\): its components have positive integer lengths and a component of length \(l\) contains at most \(l+1\le2l\) integer vertices.

Choose intervals greedily in decreasing length, discarding those that meet an already selected interior, so the selected interiors are disjoint. Each discarded interval is contained within the triple dilation about the midpoint of some intersected, at least equally long selected interval. Thus the selected lengths sum to at least \((d-1)/6\). The selected intervals use disjoint increments; a specified interval of length \(l\) has nonpositive total with probability at most \(e^{-l\mu^2/2}\). There are at most \(4^{d+1}\) families of disjoint-interior integer intervals, because the two endpoint sets determine the family by their increasing orders (a shared endpoint is allowed). Consequently
\[
                  \Pr_\mu(I_d)\le 4^{d+1}e^{-(d-1)\mu^2/12}.
\]
For \(\mu\) large this yields \(\sum_{d\ge20} d\,\Pr_\mu(I_d)
=O(e^{-19\mu^2/12})\), negligible at order \(e^{-3\mu^2/2}\). This high-drift estimate does not replace the ordinary renewal gap tail at small fixed drift.

## 3. Single negative increments that overpower both neighbors

Put \(P_d=\#\{1\le j\le d:X_j>0\}\) and \(\Delta_d=P_d-Y_d\) on \(I_d\). The full path including both cuts can include 0 and \(d\) as endpoints of an optimal chain, because they are the strict minimum and maximum. Its score is \(Y_d+1\). Every interval between two consecutive retained positions must include a positive increment, so \(\Delta_d\ge0\). Conversely, a partition of the \(d\) increments into contiguous intervals of positive sum produces that many increases. The positive-increment renewal reward gives \(\sum_d\mathbb E[P_d\mathbf1_{I_d}]/Q=p\), by the iid increment strong law and the additivity of these counts on cut slabs.

For an increment index \(i\) let \(E_i\) mean \(X_i<0<X_{i-1},X_{i+1}\) with \(X_{i-1}+X_i<0\) and \(X_i+X_{i+1}<0\). If it occurs, none of the four positions \(i-2,i-1,i,i+1\) is a cut: the two consecutive sums, and the single negative step, provide the requisite earlier or later witnesses. They all lie inside one cut slab. Let \(B_d\) count the occurrences of \(E_i\) within that slab. By stationarity and (3),
\[
                         \mathbb P_\mu(E_0)
                         =p_*^2\sum_{d\ge1}\mathbb E_\mu[B_d\mathbf1_{I_d}] .       \tag{4}
\]
For instance, partition the event \(E_0\) by the left endpoint of its unique containing slab and shift each summand to make that cut time zero. We compare \(\Delta_d\) with \(B_d\).

* With no negative increment, both are zero. With just one negative increment it is internal, and both its neighbors are positive, since the two endpoint increments of an \(I_d\) path are positive. If the negative step and either neighbor sum positively, combining those two steps gives a partition with one interval per positive step, so both counts vanish. If both pair sums are negative, a partition with one positive per interval is impossible: the single negative must be assigned to one of these two adjacent positives. Thus the defect is at least one, and is exactly one if the triple sum is positive, by combining all three. The exceptional triple sum is nonpositive with probability at most \(e^{-3\mu^2/2}\).
* With exactly two negative increments, if they are consecutive, combine them with their following positive increment; this succeeds unless that triple sum is nonpositive. Otherwise combine each negative with its following positive; these pairs are disjoint. Failure implies a nonpositive pair sum and a separate negative increment, with probability at most \(e^{-\mu^2}e^{-\mu^2/2}\) for the specified pair and separate index. Outside these exceptions the partition achieves zero defect, and there is no \(E_i\).
* Three specified distinct negative increments have probability at most \(e^{-3\mu^2/2}\).

For \(d<20\) the finite union bounds therefore give \(\mathbb E[|\Delta_d-B_d|\mathbf1_{I_d}]=O(e^{-3\mu^2/2})\); equality cases with zero sums have probability zero. For \(d\ge20\) use \(|\Delta_d-B_d|\le2d\) and the preceding large-gap bound. Combining (2)–(4) proves
\[
                            p-a(\mu)=\Pr_\mu(E_0)+O(e^{-3\mu^2/2}).               \tag{5}
\]

Let \(U=X_{-1}+X_0,\ V=X_0+X_1\). The event \(E_0\) is \(\{U,V<0\}\) except for an \(O(e^{-3\mu^2/2})\) error: if \(X_{-1}\le0\), also requiring \(V<0\) gives that bound by independence, and likewise for \(X_1\le0\); if \(X_0\ge0\), the two other increments would have to be nonpositive. The pair \((U,V)\) has mean \((2\mu,2\mu)\) and covariance \(\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)\). Integrating its Gaussian density at \(U=-x/\mu,\ V=-y/\mu\) for \(x,y>0\), the exponent is
\[
                   -4\mu^2/3-\tfrac23(x+y)-\tfrac1{3\mu^2}(x^2-xy+y^2).
\]
Dominated convergence thus gives the constant \((2\pi\sqrt3)^{-1}\int_0^\infty\int_0^\infty e^{-2(x+y)/3}\,dx\,dy=3\sqrt3/(8\pi)\), times \(\mu^{-2}e^{-4\mu^2/3}\). This proves the first equivalent in (1). Finally set \(\rho_j=\Phi(-\sqrt j\,\mu)\) in the known record identity \(\lambda=\exp(-\sum_{j\ge1}\rho_j/j)\). Here \(p=1-\rho_1\), \(\rho_1^2=o(\rho_2)\), and \(\sum_{j\ge3}\rho_j/j=o(\rho_2)\), by the Gaussian tail. Hence \(p-\lambda\sim\rho_2/2\sim e^{-\mu^2}/(4\sqrt\pi\,\mu)\), and (5) is negligible at this larger scale, proving the second equivalent.
