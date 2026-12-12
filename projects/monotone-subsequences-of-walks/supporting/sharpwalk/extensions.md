# Exact orders with only the second moment

For iid centered nondegenerate increments of finite variance, the expected longest weakly increasing subsequence among the first $n$ positions satisfies
$$
 \mathbb E L_n\asymp_X
 \begin{cases}
  \sqrt n(\log n)^{3/2}, &\text{if the law is supported in }h\mathbb Z\text{ for some }h>0,\\
  \sqrt n(\log n)^{3/4}, &\text{if some convolution power has a nonzero absolutely continuous component.}
 \end{cases}
$$
In each case the normalized length and its reciprocal are tight. These two classes do not exhaust all laws. We use [upper.md](upper.md), [lower.md](lower.md) and the earlier walk results they cite. We prove positive-probability lower bounds at the stated scales. The tightness assertions then follow by Markov’s inequality and taking a fixed number of independent subblocks, with that number chosen according to the desired error probability.

## Ages of observations

Use [spread.md](../walks/spread.md) to reduce to a law $p\nu+(1-p)\mu$ where $\nu$ has bounded compactly supported density. Write $q=1-p$ and use the simultaneous upper bound $F_H\le CH M^2$ from upper.md, $M=(\log n)^{3/4}$. Set $J$ the first positive integer with $M^2 q^J\le1$. Omit the first $J$ observations. For each $1\le k\le J$, consider observations at which the most recent $\nu$ label was exactly $k-1$ steps earlier. Split into residue classes modulo $k$. A trial at time $t$ now predicts both the specified pattern of $k$ new labels and a hit at $t+k$. Conditional subprobabilities for the increment have density $p q^{k-1}\nu*\mu^{*(k-1)}$ with sum of local essential suprema $O(pq^{k-1})$. With $M_k=\lceil C M q^{(k-1)/2}\rceil$ bins per unit, the conditional hit budget is therefore $O(H M^2 q^{k-1}/M_k)$ by [P5b](../../p5b-continuous-increments.md) and the factor two in upper.md. Thus the same schedule bound gives $O(HM_k)$ selections per class simultaneously, taking $C$ large. For observations with no good label in the last $J$ steps use the $J$ residue classes with just one bin per unit. Their increment subprobability has mass $q^J$, giving budget $O(HM^2q^J)=O(H)$ by the local mass argument of [spread.md](../walks/spread.md). The total is
$$
 O\left(HJ+H\sum_{k\le J}kM_k\right)=O(HM).
$$
All residue class union bounds are harmless, since schedule failure probabilities are exponentially small in $H$. This proves the claimed upper bound.

## Greedy terminal phase

Use [heavy.md](../walks/heavy.md) with $K=\log w$, $l=\log K$, $M=K^{3/2}$ and the [new lower bound](lower.md). In that construction keep the high density terminal nodes as in [heavy.md](../walks/heavy.md) §1. If a retained node froze above width $\sqrt w$, continue it by the deterministic half splits there until reaching width $\le\sqrt w$. Discard densities leaving the indicated interval as there. This costs $o(Mw)$ in expectation. Thus the retained terminal nodes have widths
$$
 \sqrt w/K^2\le a\le\sqrt w,\qquad c M a\le m'\le4Ma,
$$
with fresh forests. In each allocate exactly $b=\lfloor cM/4\rfloor$ active roots per generation in order, or stop if there are too few. The maximal inequality in [continuous.md](../walks/continuous.md) §1 ensures full allocation except with probability $O(1/M)$. As before the expected score is $\gtrsim Mw$, capped at $4Mw$.

## Counting visits near a backward extreme

Keep $K=\log w$, $M=K^{3/2}$ and the simple symmetric skeleton of length $N=\lceil Cw^2\rceil$. For $1\le e\le d$ let $R_j(d,e)$ count the indices $0\le u<j$ in [heavy.md](../walks/heavy.md) (2). Thus the range from $u$ to $j$ is at most $d$, and $S_u$ is within $e$ of at least one of the extrema on that stretch. We claim with probability $1-o(1)$ that for every $j\le N$ and every dyadic integer pair $1\le e\le d$,
$$
                  R_j(d,e)\le C_1(de+K e^2).                       \tag{1}
$$
For $d\ge N$ this is deterministic, so only $O(K^2)$ pairs need checking.

For each fixed $j$, the walk $Y_i=S_{j-i}-S_j$, $0\le i\le j$, is ordinary simple symmetric and can be extended independently. Count visits within $e$ of the running minimum. Cut the path at the first hits of $-he$, $h=0,1,\ldots,\lfloor d/e\rfloor+1$. The last hit forces range strictly above $d$. During the epoch from the hit of $-he$ up to but excluding the hit of $-(h+1)e$, all counted positions belong to
$$
                 (-(h+1)e,\,-he+e].
$$
After translation these visits are bounded by the total visits to $\{1,\ldots,2e\}$ before hitting zero for a walk started at $e$. The counts of those total visits are independent between epochs by the strong Markov property.

Uniformly over any positive initial point $x$, the expected visits to a site $i\ge1$ before hitting zero are $2\min(x,i)$. Indeed the chance of hitting $i$ first for $x<i$ is $x/i$ and after each visit the chance of absorption before returning is $1/(2i)$. Thus the total visits $V$ to $[1,2e]$ have expectation at most $6e^2$ from every initial point. Markov's inequality and restarting immediately after successive groups of $\lceil12e^2\rceil$ visits give $\mathbb E\exp(c V/e^2)\le C$ uniformly. The sum over the at most $2d/e$ epochs exceeds $A(de+Ke^2)$ with probability at most
$$
                   C^{2d/e}\exp[-c A(d/e+K)] .
$$
Reflection covers running maxima. Taking $A$ sufficiently large and summing over the $N+1$ endpoints and the dyadic pairs proves (1).

Discard the first and last $\lceil 2K^2\rceil+2$ levels of each greedy terminal node, which costs $o(Mw)$ since its width is at least $\sqrt w/K^2$. Discard all output on failure of (1), at expected cost $o(Mw)$ by the deterministic cap. These modifications depend only on skeleton signs and auxiliary randomness. For $d\le K^2$ we will need an additional estimate. For these dyadic $d$ the sum of $R_j(d,e)$ over remaining selected indices has expectation $O(Mwde)$, uniformly in $e\le d$. We prove this next.

## Reversing the greedy history

Condition on a fresh terminal forest's input. It can be represented by an ordinary walk starting at its base and stopped upon completing $m'$ positive excursions from that base. Ignore negative excursions between these roots. In the infinite ordinary walk first take the first $b$ positive excursions from level zero, then run to first passage one level higher, take $b$ positive excursions there, and so forth, ignoring negative excursions while waiting for positive ones. Up to exhaustion of the input forest these are precisely the greedy selections. In fact completed allocated excursions are skipped entirely when seeking the next level. The next up-steps from that level in the original traversal are exactly the remaining descendants in preorder. Pieces of the history staying strictly inside the terminal spatial levels are the same in this representation, regardless of extensions above its top and negative excursions at its base. Thus for an upper bound on the nonnegative count at any fixed candidate (level and ordinal from 1 to $b$) one may ignore exhaustion and use this infinite construction. The excluded boundary levels ensure the backward path up to range $d$ stays interior.

Read the past backwards from just before that candidate up-step, until its range exceeds $d$ or the construction starts. By the strong Markov property it consists of independent reversed pieces. At each earlier level there is a reversed string of $b$ positive excursions interleaved with geometric numbers of negative excursions, and a reversed first passage from that level to the next. The order backwards is first passage then string. At the candidate level there is a partial string ending in the original direction just before a specified positive excursion.

A full reversed string starts with one forced positive excursion and continues as ordinary excursions until the next attempted positive excursion after $b$ positive excursions have been completed, stopping before that attempt. Indeed each positive excursion is followed by an independent geometric number of negatives in this direction, and individual excursions have the same law under reversal. The partial reversed string has an extra initial geometric run of negatives and has the analogous description without the forced start. At the terminal decision at the base of either string an attempted positive step is replaced by the start of the next reversed first passage or by stopping. This decision costs at most two in expected absolute drift summed over all such opportunities, since the total conditional probability of ending the string sums in expectation to at most one. More formally, simulate a fair attempted step at every unforced base decision. If it would end the string, use a zero step instead and change phases. Zero steps can be inserted for this analysis, and each actual full string has at most one forced start. The expected accumulated absolute conditional drift from strings is thus $O(1)$ per string reached.

A reversed first passage is even simpler. It begins with a forced down-step followed by a geometric number of negative excursions from its new height, stopped before an attempted up-step. The same drift bound applies. At most $d+2$ levels can be reached before the range exceeds $d$, so the total expected absolute conditional drift is $O(d)$.

For clarity, let $Y$ be this reversed path starting at zero, including any inserted zero steps. Put $D_t=\max_{s\le t}Y_s-Y_t$. For each integer $i=1,\ldots,\lfloor e\rfloor$, the conditional expected increment of $|D_t-i|$ is at least
$$
 \mathbf1_{D_t=i}\Pr_t(|\Delta Y_t|=1)
 -|\mathbb E_t\Delta Y_t|-\mathbb E_t\Delta(\max_{s\le t}Y_s).
$$
This follows first for $D_t-\Delta Y_t$ by the unit-step formula, then by the Lipschitz bound. Sum to the stopping time, truncating first at a deterministic time. The absolute-value endpoint cost and the increase of the running maximum are $O(d)$ each. Thus the expected number of actual steps from $D=i$ is $O(d)$. At $D=0$, a positive step raises the maximum and the expected count of negative steps is at most that of positive steps plus the drift budget. This also gives $O(d)$. Apply the same proof to $-Y$. The expected number of positions within $e$ of a running extreme is therefore $O(de)$, adding the possible last position. These positions correspond precisely to the suffix tests in [heavy.md](../walks/heavy.md) (2) up to harmless endpoint conventions. Summing over the $\le bw$ candidates proves the expected bound claimed above.

## Integrating the new estimate

For every fixed dyadic pair,
$$
 \mathbb E\sum_{\rm retained\ } R_j(d,e)
 \ \ll\ Mw\,de\,[1+K\mathbf1_{\{d>K^2,\ d/e<K\}}].                \tag{2}
$$
Indeed when $d\le K^2$ the expected bound is precisely the greedy history estimate just proved. At larger $d$ use (1), with $Ke^2\le de$ if $d/e\ge K$.

For an exit pair $(a,b)$ of the embedding in [heavy.md](../walks/heavy.md) §3, round $2+(a+b)/r$ and $2+\min(a,b)/r$ upwards to dyadic $d,e$ respectively. Here $r\ge1$ denotes the Brownian crossing size. Crucially, if $d>K^2$ and $d/e<K$ then $e>K$, so
$$
                  \min(a,b)\ge r(K/2-2)\ge K/4
$$
for large $w$. Thus the bracket in (2) is at most $1+4\min(a,b)$. This weight is integrable against the measure needed for the forbidden launches:
$$
\begin{aligned}
 \int (1+a)(1+b)(1+\min(a,b))\,d\pi
 &=\frac{\int (1+a)(1+b)(1+\min(a,b))(a+b)
                   \,\mu_+(da)\mu_-(db)}{\mathbb E(X_1)_+}\\
 &\le \frac{2\int (1+a)^2\,\mu_+(da)\int (1+b)^2\,\mu_-(db)}
                {\mathbb E(X_1)_+}<\infty .
\end{aligned}
$$
The inequality uses $(a+b)(1+\min(a,b))\le2(1+a)(1+b)$. All these measures are for the embedded nonzero increment law, after the reductions in [heavy.md](../walks/heavy.md).

Write $B_j=\sum_{u<j}p_u$ for the forbidden-launch budget of [heavy.md](../walks/heavy.md) §3. By (2), Tonelli and $de\min(1+a,r)\min(1+b,r)\ll(1+a)(1+b)$, the total expected forbidden-launch budget over the selected indices is $O_X(Mw)$ under just finite variance. Consequently discarding indices with $B_j$ above a sufficiently large fixed constant still leaves expected count $\gtrsim Mw$.

For a bounded density take $r=\sqrt M$ as in [heavy.md](../walks/heavy.md). For a lattice take a **fixed** sufficiently large integer $r$ in its §6, after deleting zero increments. In both cases each $p_u\le 1/2$ by the integrable tail in [heavy.md](../walks/heavy.md) (4), uniformly in the sign string. Thus conditional on the skeleton signs each remaining crossing has a fixed positive probability of avoiding all dangerous launches. The target argument in §§4 and 6 there now gives a fixed positive chance of supplying the required observation, also for the lattice since the fixed word cost is constant. Take $w$ a power of two within a factor two below $\eta\sqrt n/(\log n)^{3/4}$ for bounded densities and $\eta\sqrt n/r$ for the lattice. Time truncation works as there or by Markov's inequality and the deterministic cap for small fixed $\eta$. This proves both positive-probability lower bounds.

The reduction from spread-out increments to bounded density uses only finite variance by [spread.md](../walks/spread.md). Its strong law for the number of available observations loses an arbitrarily small probability, as required.

For a separate sufficient condition covering singular laws and certain shifted lattices see the [Fourier argument](fourier.md).
