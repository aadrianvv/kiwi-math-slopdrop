# Extensions to unbounded support

The upper bound $\mathbb E L_n\ll\sqrt n(\log n)^{3/4}$ holds for **all** centered spread-out increment laws with finite positive variance. The matching lower bound holds if
$$
 \mathbb E X^2\log\log(10+|X|)<\infty .                             \tag{1}
$$
Under (1) the exact order $\sqrt n(\log n)^{3/2}$ also holds for all centered nondegenerate lattice laws supported in a multiple of $\mathbb Z$ under weak increase. The lower bounds hold with a fixed positive probability.

## Ages of observations

Use [spread.md](../walks/spread.md) to reduce to a law $p\nu+(1-p)\mu$ where $\nu$ has bounded compactly supported density. Write $q=1-p$ and use the simultaneous upper bound $F_H\le CH M^2$ from upper.md, $M=(\log n)^{3/4}$. Set $J$ the first positive integer with $M^2 q^J\le1$. Omit the first $J$ observations. For each $1\le k\le J$, consider observations at which the most recent $\nu$ label was exactly $k-1$ steps earlier. Split into residue classes modulo $k$. A trial at time $t$ now predicts both the specified pattern of $k$ new labels and a hit at $t+k$. Conditional subprobabilities for the increment have density $p q^{k-1}\nu*\mu^{*(k-1)}$ with sum of local essential suprema $O(pq^{k-1})$. With $M_k=\lceil C M q^{(k-1)/2}\rceil$ bins per unit, the conditional hit budget is therefore $O(H M^2 q^{k-1}/M_k)$ by [fine.md](../walks/fine.md) and the factor two in upper.md. Thus the same schedule bound gives $O(HM_k)$ selections per class simultaneously, taking $C$ large. For observations with no good label in the last $J$ steps use the $J$ residue classes with just one bin per unit. Their increment subprobability has mass $q^J$, giving budget $O(HM^2q^J)=O(H)$ by the local mass argument of spread.md. The total is
$$
 O\left(HJ+H\sum_{k\le J}kM_k\right)=O(HM).
$$
All residue class union bounds are harmless, since schedule failure probabilities are exponentially small in $H$. This proves the claimed upper bound.

## Greedy terminal phase

Use [heavy.md](../walks/heavy.md) with $K=\log w$, $l=\log K$, $M=K^{3/2}$ and the [new lower bound](lower.md). In that construction keep the high density terminal nodes as in heavy.md §1. If a retained node froze above width $\sqrt w$, continue it by the deterministic half splits there until reaching width $\le\sqrt w$. Discard densities leaving the indicated interval as there. This costs $o(Mw)$ in expectation. Thus the retained terminal nodes have widths
$$
 \sqrt w/K^2\le a\le\sqrt w,\qquad c M a\le m'\le4Ma,
$$
with fresh forests. In each allocate exactly $b=\lfloor cM/4\rfloor$ active roots per generation in order, or stop if there are too few. The maximal inequality in [continuous.md](../walks/continuous.md) §1 ensures full allocation except with probability $O(1/M)$. As before the expected score is $\gtrsim Mw$, capped at $4Mw$.

We refine the backward path estimate in heavy.md (2). For $d\ge\sqrt w/K^6$ use its grid proof verbatim, losing $o(Mw)$ selections and getting $Cdel$ for all dyadic $e\le d$. Indeed the required stopping thresholds $dK^6$ are at least $\sqrt w$ so no fresh nodes below the greedy transition are needed. Discard also the bottom and top $\lceil 2\sqrt w/K^6\rceil+2$ levels of each greedy terminal node, losing $o(Mw)$. For smaller dyadic $d$ the sum of the counts in heavy.md (2) over all remaining selected indices has **expectation** $O(Mwde)$, without $l$. We prove this next.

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
This follows first for $D_t-\Delta Y_t$ by the unit-step formula, then by the Lipschitz bound. Sum to the stopping time, truncating first at a deterministic time. The absolute-value endpoint cost and the increase of the running maximum are $O(d)$ each. Thus the expected number of actual steps from $D=i$ is $O(d)$. At $D=0$, a positive step raises the maximum and the expected count of negative steps is at most that of positive steps plus the drift budget. This also gives $O(d)$. Apply the same proof to $-Y$. The expected number of positions within $e$ of a running extreme is therefore $O(de)$, adding the possible last position. These positions correspond precisely to the suffix tests in heavy.md (2) up to harmless endpoint conventions. Summing over the $\le bw$ candidates proves the expected bound claimed above.

## Long gaps and finishing the transfer

Use the notation of heavy.md §3. For each retained $j$ the total forbidden-launch budget is $B_j=\sum_{u<j}p_u$. For any exit pair $(a',b')$ use the next larger dyadic $d,e$ for $2+(a'+b')/r,\,2+\min(a',b')/r$, respectively. Combine the two preceding count estimates with Tonelli and the inequality
$$
 de\min(1+a',r)\min(1+b',r)\le C(1+a')(1+b').
$$
The result is
$$
 \mathbb E\sum_{\rm retained} B_j
 \le C Mw\int (1+a')(1+b')
 \left[1+l\mathbf1_{\max(a',b')\ge c\sqrt w/K^6}\right]\,d\pi
 \le C' Mw .
$$
Indeed $r\ge1$ and the large-$d$ event implies the displayed tail cutoff for all large $w$. On that tail $l\ll\log\log(10+\max(a',b'))$, and integrability follows by expanding the pair measure in heavy.md §3 and using (1) on both sides. Consequently discarding indices with $B_j$ above a sufficiently large fixed constant still leaves expected count $\gtrsim Mw$.

For a bounded density take $r=\sqrt M$ as in heavy.md. For a lattice take a **fixed** sufficiently large integer $r$ in its §6, after deleting zero increments. In both cases each $p_u\le 1/2$ by the integrable tail in heavy.md (4), uniformly in the sign string. Thus conditional on the skeleton signs each remaining crossing has a fixed positive probability of avoiding all dangerous launches. The target argument in §§4 and 6 there now gives a fixed positive chance of supplying the required observation, also for the lattice since the fixed word cost is constant. Take $w$ a power of two within a factor two below $\eta\sqrt n/(\log n)^{3/4}$ for bounded densities and $\eta\sqrt n/r$ for the lattice. Time truncation works as there or by Markov's inequality and the deterministic cap for small fixed $\eta$. This proves both positive-probability lower bounds.

Finally the reduction to bounded density in spread.md preserves (1). Indeed for any $k$ terms the function $f(x)=x^2\log\log(10+x)$ on $x\ge0$ satisfies $f(|\sum X_i|)\le C k^3\sum f(|X_i|)$ by the maximum bound, and both component laws have finite moment. Geometric waiting times therefore give finite moment of the block sum too. Fixed convolution powers are immediate. The strong law for the number of available observations loses an arbitrarily small probability, as required.

## What the proof gives without the extra moment

One can localize the extra moment assumption to a moving annulus. If $d\ge w^2$ the count in heavy.md (2) is deterministically $O(w^2)=O(de)$ from the skeleton horizon. For smaller $d$ the pair sizes are $O(rw^2)$ and $r\le K$ for all large $w$. Thus only the restriction
$$
      w^{1/3}\le\max(a',b')\le w^3
$$
needs the factor $l$ in the forbidden-launch calculation. Let $\xi$ be the finite measure with density $(1+a')(1+b')$ relative to $\pi$. The lower bound therefore holds along any sequence where $l$ times the $\xi$-mass of this annulus stays bounded. In particular for $n_j=\lceil\exp(2^j)\rceil$ the annuli have bounded overlap, since $\log w\sim 2^{j-1}$ in both transfers. Their masses $u_j$ satisfy $\sum u_j<\infty$, so $\sum_{j: j u_j>1}1/j<\infty$. The exact-order estimates follow outside this exceptional set, in particular on an infinite subsequence under just finite variance. For spread-out laws this argument uses the $\pi$ for the bounded-density renewal increments. Fixed changes of the sample size by a constant factor leave the overlap estimate unchanged. The proof does not give a uniform bound for all sample sizes without tail control.
