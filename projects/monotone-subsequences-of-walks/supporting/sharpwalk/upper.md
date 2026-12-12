# An exact-order upper bound for monotone occupation

We obtain $\mathbb E L_n\ll_X\sqrt n(\log n)^{3/2}$ for every iid centered walk with finite positive variance. The same estimate holds for occupation of nondecreasing unit bins. In particular [P5b](../../p5b-continuous-increments.md) with $M=\lceil C(\log n)^{3/4}\rceil$ gives the upper bound $\sqrt n(\log n)^{3/4}$ up to a constant for all laws there. Combined with [the lower bound](lower.md) this gives exact orders in expectation and tight upper and lower bounds in probability for simple symmetric, finitely supported lattice through zero, Gaussian, Laplace and bounded compactly supported densities. Here the probability assertion means tightness of the ratio and its reciprocal, by independent blocks as in [the earlier proof](../../p5a-centered-walks.md).

To apply [P5b](../../p5b-continuous-increments.md), note that the old $K(\cdot-i)$ is at most twice the new singleton clock on $[i,i+1]$. Thus the conditional hit budget there is bounded by $2CF_H/M$, and we take the constant in $M$ large enough to absorb this factor.

See [extensions.md](extensions.md) for the matching lower bounds for lattice laws through zero and all spread-out laws under finite variance alone, and [the source notes](PRIOR.md) for scope and priority.

The main device is a telescoping correction to the dyadic occupation increments. Inside each time interval we run a target across its entire assigned spatial block at constant speed in an occupation clock. Targets at neighboring resolutions then disagree by an amount controlled by one split imbalance. We count policies describing the large imbalances separately. This avoids paying for small errors at every subsequent resolution.

## Setup

This note uses the localization, exponential martingale bound (4), and clock notation of [clock.md](../walks/clock.md) §§1–2. Here are the precise changes. Rescale as there so $K(x)=\mathbb E|x+X|-|x|$ is positive on $[-2,2]$. For a spatial interval $B=[a,a+b]$ with integer endpoints let $P_B$ be the average of $K(\cdot-i)$ with trapezoidal weights $1/b$ at interior integers and $1/(2b)$ at the two ends. This is the mean of the singleton clocks on its $b$ unit cells. Define $F_H$ using these singleton clocks instead of $K$. All ordered disjoint clock sums on a spatial partition are still bounded by $F_H$ by averaging. This includes repetitions, subdivisions and gaps, with the cells ordered as in [clock.md](../walks/clock.md). The localization and domination of the desired counts are unchanged up to constants. Write $I_B$ for the consecutive times in each node in the maximizing schedule and $D_B=P_B(I_B)/b$. The $I_B$ at any fixed width partition the full horizon, allowing empty intervals.

For a real $x$ use the potential given by linearly interpolating $|S-i|$ between adjacent integers $i$ in the target coordinate. Let $Z_x$ denote its conditional expected change minus its actual change in one step, and let $Z_B$ denote its trapezoidal average on $B$. Subscripts on $Z$ below are targets, with the time index implicit. Thus
$$
 P_A(I)-P_B(I)=\sum_{t\in I}(Z_A-Z_B)+O(b)
$$
whenever the targets are in a common interval $G$ of integer length $b$. Differences are bounded by $C b$ and have conditional variance at most $CbP_G(S_t)$. Indeed for integer targets the actual change of the difference has absolute value twice the length of overlap of the step segment and the segment between targets. For $S_t\in G$ use the second moment and the nearest integer in $G$. For $S_t$ outside $G$ the squared overlap is bounded by $C\sum_{i\in G\cap\mathbb Z}(X-d_i)_+$ for a rightward crossing from the left, where $d_i=i-S_t$ (sum the arithmetic progression up to the overlap). The expectation is bounded by $CbP_G(S_t)$, and reflection handles the other side. Use Jensen for the stated averages. In particular two interpolated targets at separation $\eta\le1$ have conditional variance of the difference bounded by $C\eta^2$ times the sum of the clocks at neighboring integer endpoints, by linearity on each unit cell.

Write $L=\log n$. Exactly as in [clock.md](../walks/clock.md) §2 the polynomial union bound over single intervals and dyadic child-parent comparisons gives total absolute clock change per level divided by $H$ at most
$C(\sqrt{(1+F_H/H)L}+L)$, outside probability $O(n^{-10})$. Hence $F_H/H\ll L^3$. Choose a dyadic $\rho$ satisfying $F_H/H\le\rho<2F_H/H$ and assume $\rho\ge L^{3/2}$, else we are done. Put
$$
 R=\rho^{2/3},\quad K_0=\rho^{1/3},\quad l=\log(2\rho),\quad B_0=\sqrt\rho\,l^4 .
$$
We repeatedly use $B_0 l^C=o(R)$ for every fixed $C$. All structural choices (width, origin, $\rho$, thresholds, integer list lengths) are covered simultaneously. A predictable policy described in $m$ bits costs $U=C(m+L)$ in (4), also for differences of two policies with their combined bit count. This follows by the union bound over binary strings of each length, increasing the absolute constants. We only need polynomially bounded lengths. All probability statements below allow total exceptional probability $O(n^{-8})$ besides the walk range event.

## Uniform estimates and moving targets

We give details of two estimates used to assess variances after the policy has been selected. They make no assumption that the realized intervals are predictable.

At width $b$ write $N=H/b$. For $N\ge L^4$ the following comparison holds. Take a fixed bounded number of ordered lists of disjoint time intervals, at most $Cq$ intervals per spatial block, with $q$ dyadic, $1\le q\le \min(b,2\rho)$, indexing the blocks in order. Compare on each interval two clocks in a common block of length $O(b)$ and of widths at least $c b/q$. The encompassing blocks are from a fixed bounded number of partitions (each list may be separated into a fixed number of sublists), with each clock and encompassing block chosen among $\rho^{O(1)}$ possibilities per label. Then the sum of absolute differences is at most
$$
 CH(\sqrt{q\rho l}+ql).                                             \tag{1}
$$
In the applications encompassing blocks can be dyadic ancestors or unions of a bounded number of neighboring width-$b$ blocks. For the latter one can split according to their length and offset modulo a fixed constant so the distinct blocks are disjoint, allowing repetition. At the ends all encompassing blocks are taken inside the width-$H$ root.

Indeed select complete bins of encompassing clock mass $b/q$ as in [clock.md](../walks/clock.md) §2, recording skips and kept counts and a sign per interval. They have total count $O(Nq\rho)$ by the ordered clock bound, the omitted pieces cost $O(b)$ per interval because both clocks are at most $Cq$ times the encompassing clock, and the total log count is $O(Nq l)$. For different sublists apply the proof separately. The martingale variance sum is $\ll bF_H$ up to constants, and telescoping costs $O(Nqb)$. Apply (4). In particular (1) at $q=1$ also controls suprema over prefixes or subintervals of the realized disjoint intervals. When $N<L^4$ the analogous $q=1$ bound with right side $CH(\sqrt{\rho L}+L)$ follows from the individual interval comparison, with the same proof as for the preliminary estimate.

Here is the moving-target consequence. In each of any chosen subset of width-$b$ blocks compare two nondecreasing interpolated targets in that block during a common interval, the intervals disjoint and ordered. Suppose their maximum separation is $b d_i$, $0\le d_i\le1$, in block $i$. For $N\ge L^4$ the sum of their pointwise conditional variance bounds is at most
$$
 Cb\sum_i d_i P_{B_i}(I_i') + CbH B_0 ,                            \tag{2}
$$
where $I_i'$ are the common intervals. This applies to realized targets by evaluating the one-step variance function at those parameters. No conditioning on these paths is meant.

To see (2), choose $q$ the largest dyadic at most $\min(b,\rho,1/d_i)$, ignoring zero differences. Split the common interval according to the first target's $q$ equal spatial subblocks. Both targets are in the corresponding enlarged subblock (extend by three subblocks on either side, clipping to $B_i$). The variance bound there is $C(b/q)P_{\rm enlarged}$. If $q=b$ we can multiply by $\min(1,(bd_i)^2)$ by the interpolation estimate. Apply (1) for each $q$ to replace these clocks by $P_{B_i}$ with the same coefficient, bounding the error by $CbH(\sqrt{\rho l/q}+l)$ per $q$. The coefficient on the main term is $\le Cb(d_i+1/\rho)$ also when $q=b$. Summing gives (2) by the ordered clock bound. A bounded number of subintervals per block causes only a constant factor.

## Canonical cuts

We need predictable subintervals with a definition independent of which subset of labels is being encoded. For a node $B$ of width $b$ other than the root let $A(B)$ be its parent and use the clock $P_{A(B)}$. For $1\le r\le R$ mark the first boundary after each cumulative mass threshold $j C_*br$ from time zero, including boundary zero. Time intervals here are half-open in observation indices. The cumulative clock at a boundary sums all earlier observations. Choose $C_*$ larger than twice the uniform upper bound for a one-step clock increment plus two. Cuts are therefore strictly separated and observable when reached. Retain the interval $J_B^r$ between the first and last marked boundaries in the closure of $I_B$, taking the empty interval when there are fewer than two marks. Then
$$
 P_{A(B)}(I_B\setminus J_B^r)\le Cbr .                              \tag{3}
$$
On this interval run $x_B^r$ from the left endpoint of $B$ towards the right by using the clock accumulated since its first mark, before the current observation, divided by the number of mark spacings times $C_*br$, clipped to $[0,1]$ as a fraction of the width. The denominator differs from $P_{A(B)}(I_B)$ by $O(br)$ if nonempty. For a given list of counts these targets are predictable.

Define
$$
 C_B=\sum_{J_B^1}(Z_{x_B^1}-Z_B).
$$
For each parent $P$ of width $b$ define the comparison
$$
 T_P^r=\sum_{B:\ A(B)=P}\sum_{J_B^r}(Z_{x_B^r}-Z_P)
              -\sum_{J_P^r}(Z_{x_P^r}-Z_P) .
$$
By telescoping constant targets and (3),
$$
 \sum_{B:\ A(B)=P}\big[P_B(I_B)-P_P(I_B)+C_B\big]-C_P
                  =T_P^1+O(b).                                     \tag{4}
$$
We only need this for $N\ge L^{12}$. Write $\Delta_P=\max_{A(B)=P}|D_B-D_P|$. The realized variance sums of the predictable policies encoding the displayed expressions obey, for any subset $\mathcal S$ of parents and any constant weights per parent bounded by two,
$$
\begin{aligned}
 V(\textstyle\sum_{\mathcal S}w_P T_P^R)
 &\le C bH\left[B_0+N^{-1}\sum_{P\in\mathcal S}(\Delta_P+R)\right],\\
 V(\textstyle\sum_{\mathcal S}w_P (T_P^r-T_P^s))
 &\le C bH(B_0+r),\qquad 1\le s\le r\le R .                         \tag{5}
\end{aligned}
$$
Here and below $V$ is evaluated for the fixed policy codes on the realized path.

For the first line the nonoverlap of the parent cut and union of child cuts costs $O(br)$ in parent mass per parent by (3), since $P_P\le2P_{A(P)}$. On their overlaps measure time in cumulative $P_P$ mass from the start of $I_P$. Let $e_P'$ be the supremum of the absolute difference from the $P_{A(P)}$ clock on any subinterval there, plus the two absolute child-parent mass differences on the child intervals. By (1), $\sum e_P'\ll H B_0$. With $M_P=P_P(I_P)=bD_P$, the parent target fraction differs from elapsed mass divided by $M_P$ by at most $C(br+e_P')/M_P$. Each child's total $P_P$ mass differs from $M_P/2$ by at most $b\Delta_P+e_P'$. Its target fraction in parent units therefore differs from the same reference fraction by at most $C(br+b\Delta_P+e_P')/M_P$. These inequalities follow by multiplying by the nominal denominator first, using that each actual fraction is bounded by one, so small denominators cause no difficulty. Zero mass contributes no variance. Apply (2) separately to the two child overlaps, using $P_P$ and the full parent block. For the second line compare each cut only to the cut of the same node at the other precision. Their nonoverlap costs $O(br)$ in the node's clock, and the same fraction argument with $O(br)$ errors in its parent clock gives (2) with the desired bound since the node's clock is dominated by twice that clock. At each time only a bounded number of terms occur, so the squared triangle inequality suffices.

## Concavity and the cost of describing cuts

Use
$$
 \Psi(x)=x+\rho\log(1+x/\rho),\qquad w(x)=\Psi'(x)=1+(1+x/\rho)^{-1}
$$
and let $e_B=\Psi(y)+w(y)(x-y)-\Psi(x)$ for $x=D_B$, $y=D_{A(B)}$. Write $E_m$ for the mean of $e_B$ over nodes at level $m$ (the root is level zero). We will use
$$
 e_B\ge\frac{(x-y)^2}{2\rho(1+\max(x,y)/\rho)^2},\qquad
 x|w(x)-w(y)|^2\le C e_B .                                         \tag{6}
$$
The first follows by curvature. For the second set $z=(\rho+x)/(\rho+y)$ so $e_B=\rho(z-1-\log z)\ge \rho (z-1)^2/(2\max(1,z))$. Use $w(x)-w(y)=(1-z)\rho/(\rho+x)$ and $\rho+x\ge\rho\max(1,z)$. Since mean densities are bounded by $\rho$, Hölder gives
$$
 \operatorname{mean}_{B\text{ at }m} (|x-y|/R)^{2/3}
       \le C(E_m/K_0)^{1/3}.                                      \tag{7}
$$
For comparison of parents at level $m$ with children at $m+1$ put
$$
 A_m=1+\sum_{j=1}^{m+1} 2^{-(m+1-j)/2} E_j/K_0 .
$$
Here $N=2^m\ge L^{12}$. Round each density down to a multiple of $R$, writing $\bar D_B$ for the result. In particular use the weights $\bar w_P=w(\bar D_P)$.

**Coding bound.** For a specified realized set of $pN\ge1$ parents, the sum of their $\bar w_P T_P^R$ can be encoded by a predictable policy with at most
$$
 C N p(1+\log(1/p))^2(1+\log A_m)                                \tag{8}
$$
bits, including the choice of the set. For all parents together the analogous cost at precision $r$ is
$$
 C N(1+\log A_m+\log(R/r)).                                      \tag{9}
$$

To prove this, process the cuts for the parents and for the children in two scans. In each scan first extend the marked blocks (the selected parents, or all their children) to a partition of the root by dyadic blocks as follows. Split all their strict ancestors and the immediate same-level neighbors of these ancestors. The indicated nodes are closed under taking parents wherever needed, since parents of neighbors are equal or neighboring. Adjacent leaves of the resulting partition have width ratio at most two. Indeed a node at level $j$ being split is at most one position from an ancestor at that level, so the adjacent level-$j$ node across either boundary is at most two positions away and its parent at most one position away at level $j-1$. This excludes a bordering leaf twice the width of the split node or larger. There are at most $C\min(2^j,pN)$ tree nodes at level $j$, so their total number $M$ is at most $CNp(1+\log(1/p))$, and at least $pN$. The choice of set costs $O(Np(1+\log(1/p)))$ bits.

Record the integer $\bar D_B/R$ on the tree by differences from the parent, with zero at the root for large $n$. An integer of magnitude $u$ costs $O(1+\log(1+u))$ bits by a signed binary code recording its length in unary. By (7) the sum of powers $2/3$ of the absolute differences over all nodes recorded is at most
$$
 C\left(M+\sum_{j\le m+1}2^j(E_j/K_0)^{1/3}\right)
 \le C N A_m^{1/3}.
$$
Hence by Jensen this part costs $CM(1+\log(1/p)+\log A_m)$ bits.

For a leaf $B$ of width $s$ scan the marks for its own clock $P_{A(B)}$ with threshold $C_*s r$, starting at the current pointer (initially zero), including a mark at the pointer if present. Specify how many marks precede the start of $I_B$ and how many lie in its closure. Advance the pointer to the last of the $u_B+v_B$ marks, including a skipped one if $v_B=0<u_B$. Leave it unchanged only when both counts vanish. Thus the pointer always ends at or before the right boundary of $I_B$, and the cut is exactly $J_B^r$. The decoder needs only the numbers, since all marks are predictable. Zero counts can be processed immediately. Even a mark shared by two closed intervals causes no ambiguity, as the pointer is included anew on the next leaf.

Let $u_B,v_B$ be these two counts. We claim
$$
 \sum_{\text{leaves}}\left(u_B+|v_B-\lfloor\bar D_B/(C_*r)\rfloor|\right)
      \le C\big[M(1+R/r)+NR/r\big].                               \tag{10}
$$
For $v_B$ the per-leaf error is bounded by
$$
 C(1+R/r)+C|P_{A(B)}(I_B)-P_B(I_B)|/(sr).
$$
For skips, the interval from the incoming pointer to the last skipped mark, when any, is contained in the time from the previous pointer output to the previous leaf's right boundary. The latter has previous clock mass $O(sr)$ since no further mark lay there and adjacent widths are comparable. These skipped intervals are disjoint and ordered. Thus $u_B$ is bounded by a constant plus $C/(sr)$ times the absolute difference of successive leaf clocks over the skipped interval. The first leaf has no skips. For either error group leaves by width $s$. Apply (1) at $q=1$ using the finitely many relative sizes and offsets, encompassing the two parent clocks in an interval of length $O(s)$. Levels with $H/s<L^4$ use the coarse comparison after (1). The total error after dividing by $sr$ sums to at most
$$
 C r^{-1}(N B_0 + L^4(\sqrt{\rho L}+L))\le C N R/r .
$$
This proves (10). Encoding the two integer lists by the same binary code and Jensen gives (8) at $r=R$ and (9) for the full selection. Filler leaves allow sparse selections without paying for the absolute masses of large unrecorded gaps. Their cuts never contribute to the output.

## Bounding a comparison

For the initial comparison $T_P^R$ split parents into groups indexed by dyadic $\lambda\ge1$, according to $\lambda\le 1+\Delta_P/R<2\lambda$. Let $p=p_\lambda$ be the fraction in a nonempty group. By (7),
$$
 p_\lambda\le C A_m^{1/3}\lambda^{-2/3}.                            \tag{11}
$$
There can be as many as $O(L)$ groups. To control additive errors cheaply, first exclude all parents with $\Delta_P>\rho^{10}$. Their fraction is $O(\rho^{-9})$ by the mean bound on densities. Handle this entire set at once by (8) and the trivial variance bound $CbF_H$, which follows by using the parent clock on all terms. By the martingale inequality their weighted sum divided by $H$ is
$$
 O\big(1+\sqrt{\rho L/N}+\sqrt{\rho\cdot \rho^{-9} l^2(1+\log A_m)}+
                   \rho^{-9}l^2(1+\log A_m)\big)=O(1).
$$
Here $A_m\ll1+\rho/K_0$ since $\Psi$ has derivative in $[1,2]$ and the mean of the densities is at most $\rho$. The remaining $O(l)$ groups satisfy (11), also after truncation. For each, the normalized cost by the martingale inequality, (5), (8) is at most
$$
 C\left(\sqrt{(B_0+\lambda p R+1)(U/N)}+U/N\right),
 \quad U/N\ll p(1+\log(1/p))^2(1+\log A_m)+L/N.
$$
The $L/N$ part can always use the trivial variance $CbF_H$. The additive terms and the $B_0+1$ part summed over groups are $o(K_0)$ since $\sqrt{B_0}l^C=o(K_0)$ for fixed $C$. The main terms are bounded in sum by
$$
 C K_0(1+\log A_m)^{1/2}
 \sum_{\lambda}\sqrt{\lambda}\,p_\lambda(1+\log(1/p_\lambda))
 \le C K_0 A_m^{1/2}.                                               \tag{12}
$$
Indeed $p(1+\log(1/p))\ll p^{7/8}$ and (11) gives a convergent dyadic sum with exponent $1/2-7/12<0$.

Refine $r=R$ by successive halvings until reaching 1, clipping the last step. Use (9) on all parents together and compare consecutive policies with the same weights. By the second line of (5), the normalized sum of costs is bounded by
$$
 C\sum_{j=0}^{O(l)}
 \left[\sqrt{(B_0+R2^{-j}+1)(1+j+\log A_m)}+1+j+\log A_m\right]
 \le C K_0 A_m^{1/2}.                                               \tag{13}
$$
In the last inequality use geometric summation on the $R2^{-j}$ terms and absorb all fixed powers of $l$ multiplying $\sqrt{B_0}+1$. This proves the desired bound for $\sum_P\bar w_P T_P^1/H$.

## Weights and telescoping

We describe explicitly the cheaper estimates for weights to ensure no predictability assertion about the optimizing schedule is needed. All canonical cuts at one level of $N$ labels, for $r=1$, can be specified in $O(Nl)$ bits when $N\ge L^{12}$. Indeed in the dense scan the total number of recorded marks (skipped and kept) is $O(N+F_H/b)$ by the ordered clock bound on pointer advances. Any bounded constant coefficient per label can be recorded to within $\rho^{-3}$ in $O(l)$ bits per label. For a sum of $T_P^1$ or $C_P$ with coefficients of magnitude at most $u$, the crude variance bound is $C u^2 bF_H$ and the increment bound $C u b$. In particular the sum of absolute values divided by $H$ is $\ll\sqrt{\rho l}+l$, by including signs. The absolute-value estimate handles all coefficient rounding errors.

Consequently replacing $\bar w_P$ by $w(D_P)$ in the comparison costs at most $C(R/\rho)(\sqrt{\rho l}+l)=o(K_0)$ after normalization. For the additional sum
$$
 H^{-1}\sum_{B\text{ at }m+1}[w(D_B)-w(D_{A(B)})]C_B
$$
use the coefficient code above and the sharper variance bound $CbH(E_{m+1}+\rho^{-5})$ by (6) and $J_B^1\subset I_B$. The normalized cost is at most
$$
 C(\sqrt{(1+E_{m+1})l}+l)\le E_{m+1}/2+C'l .
$$

Write
$$
 U_m=H^{-1}\sum_{P\text{ at }m} (|P|\Psi(D_P)+w(D_P)C_P).
$$
The two child intervals partition their parent's interval. Using (4) of this note and the defining equality for the loss $e_B$, the preceding estimates give
$$
 U_{m+1}-U_m+E_{m+1}/2\le C K_0 A_m^{1/2}                            \tag{14}
$$
at all fine parent levels. Start at the first $m_0$ with $2^{m_0}\ge L^{12}$. The preliminary individual interval comparison summed over the preceding $O(\log L)$ levels and the root bound give
$$
 U_{m_0}\ll 1+(\sqrt{\rho L}+L)\log L+\sqrt{\rho l}+l=o(\rho).
$$
Here $\Psi(x)\le2x$, and the final two terms control the absolute corrections at the starting level. The same absolute correction bound at the singleton level and $\Psi(x)\ge x$ give $U_{\log_2 H}\ge \rho/2-o(\rho)$. The early losses in $A_m$ contribute in total at most $O(\rho/K_0)$ by summing the geometric weights over $j\le m_0$ and $m\ge m_0$ and using $E_j\ll\rho$. Thus, writing $E=\sum_{m\ge m_0}^{\log_2 H-1} E_{m+1}$, summation of (14) and Cauchy–Schwarz give
$$
 \rho+E\ll K_0\sqrt{L(L+E/K_0+\rho/K_0)}+o(\rho).
$$
It follows that $\rho+E\ll K_0 L$, hence $\rho\ll L^{3/2}$.

As in [clock.md](../walks/clock.md), $\mathbb E H\ll\sqrt n$ by the maximal inequality and the excluded range event has probability $O(n^{-3})$. Using the trivial bound $O(n)$ there and on all martingale exceptions proves the asserted expectation estimate.
