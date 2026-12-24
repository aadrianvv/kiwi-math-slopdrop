# Online ultrametric embeddings at the packing exponent

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r433.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

## Problem and theorem

In the deterministic online model, a new point of an ultrametric is given by its distances to the previously exposed points. Its image must be chosen immediately and all past images are irrevocable. The adversary may be adaptive. Distortion is the product of the maximal expansion and maximal contraction on pairs. Fix a Euclidean dimension $d\ge1$.

[Licht, Newman and Rabinovich, *Deterministic Online Embedding of Metric Spaces into Low Dimensional Spaces*, ESA 2026, Theorem 5, introduction and Appendix D](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.39/LIPIcs.ESA.2026.39.html) ([July preprint](https://arxiv.org/abs/2607.10624)) prove an $O(d\,q^{2/d})$ bound for ultrametrics when the number $q$ of points, or an upper bound, is given in advance. They raise both improving distortion and removing this requirement. Here we treat the first question with a promised bound, without using their cluster embedding. This is a worst-case bound, not an approximation to the instance-specific optimum, and not a statement about online embeddings of general metrics or even general tree metrics.

**Theorem.** Given a bound $Q\ge2$ on the total number of points, a deterministic online algorithm attains distortion
$$
Q^{1/d}\exp\!\left(O_d\!\left(\sqrt{\log Q\,\log\log(3Q)}\right)\right).
$$
It uses no bound on the spread of the distances. This gives the sharp exponent for fixed $d$: already the equilateral $Q$-point space needs distortion at least $(Q^{1/d}-1)/2$ by packing balls of radius $1/2$ after normalizing to be noncontracting.

The algorithm allows a delay of several digit positions between a split in the ultrametric hierarchy and mandatory separation in the output. An old digit can be shared by several groups. When a digit is full at one scale it can still be used at other scales. The crucial counting argument classifies occupied digits by their **deepest** saturated scale.

## 1. A delayed-prefix rule

Fix an integer $L\ge1$, an integer $s\ge2$ with $s^L\ge Q$, and a real scale ratio $G>1$. At each level $i\in\mathbb Z$, the source classes are the equivalence classes for
$$
\rho(x,y)\le G^{-i}
$$
where $\rho$ is the input ultrametric. These are nested partitions; adding points cannot change membership comparisons between old points.

The output for a point will be a string of digits indexed by $\mathbb Z$, zero sufficiently far to the left. A cell at depth $j$ specifies the string through and including position $j$. Each next digit specifies a child cell. At each cell we have a fixed set of more than $Ls$ available digit values, in a fixed order.

We give the rule in a slightly more general form for later use. There can be a set of old **seed** points with already assigned strings. Their digits need not belong to the available alphabet; we require that at each cell, none of its children reached by an available digit contains a seed. With no seeds this is automatic. The seed strings must satisfy the invariant below to start, and the total point count, seeds included, stays at most $Q$.

**Invariant.** At each occupied cell $C$ at depth $j$, put $h=j+1-L$. For $0\le t\le L-1$ require
$$
Z_t(C):=\#\{\text{source classes at level }h+t
                       \text{ represented in }C\}\le s^t. \tag{1}
$$
In particular the source class at level $h$ is unique. Also write $Z_L(C)$ for the number at level $j+1$, which is at most $s^L$ by the point bound. Call an index $0\le t\le L-1$ saturated in $C$ if $Z_t(C)=s^t$; index zero is always saturated in an occupied cell.

**Assignment.** With no seeds, give the first point the all-zero string. In this unseeded version take zero to be an available digit. For any subsequent arrival $x$, choose an old point $a$ at minimum distance from $x$, breaking ties by arrival order. Determine $m$ by
$$
G^{-m-1}<\rho(x,a)\le G^{-m}.
$$
Copy the string of $a$ through position $m$. No count in (1) changes along this prefix, since all the source levels tested there are at most $m$.

From the current cell $C$ at depth $j\ge m$, choose the next digit among the available values. An occupied child $D$ is admissible if adding $x$ to it would respect (1) **in that child**. If at least one occupied child is admissible, choose one with the deepest source match to $x$, namely maximizing the largest $t\in[0,L-1]$ for which a resident shares the level $h+1+t$ class of $x$. There is such a match at $t=0$ by admissibility. Break ties by digit order. If none is admissible, take the first empty child among available digits. Continue in the chosen child.

Only newly chosen digits have to be available, not digits copied through $m$. On reaching an empty child use a fixed available digit at every remaining position (a constant tail in the applications). In fact an empty child is reached by position $m+L$: there a resident would have to share the source class at level $m+1$, impossible by choice of $a$. No future information is used. We next show that there is always room.

**Counting lemma.** At any current cell $C$, there are at most $Ls$ occupied children with available digits.

Classify each such child $D$ by its largest saturated index $t$. Within a fixed group $t$, the sets of level $h+1+t$ source classes represented in the different children are disjoint. Indeed suppose that one such class occurs in two children. Consider its first arrival in the later of those two children. No available child contained a seed initially, so this arrival is an algorithm-assigned point $x$; the all-zero initial point, if used, cannot be the later arrival.

If $x$ had copied the step from $C$ to this child, it would have had an old anchor there sharing its source class to at least level $j+1\ge h+1+t$. Hence this was a chosen step. The earlier child already matched at level $h+1+t$. It was admissible: adding $x$ there would increase none of its counts through $t$, and no larger index could have been saturated then, by monotonicity and its current largest saturated index. Thus the selected child had to match at least this deeply as well, contradicting first arrival of the class in that child.

Each group-$t$ child represents exactly $s^t$ of these disjoint classes and the parent holds at most $Z_{t+1}(C)\le s^{t+1}$ of them. Thus there are at most $s$ children in each group, proving the lemma.

The lemma uses only past assignments and the invariant before the current insertion. In particular it applies at every step of a new descent, by looking at the configuration just before that point arrived. At each position at least one available digit is empty, so the prescribed rule never gets stuck. Admissibility and the prefix check preserve (1).

For two points $x,y$ in the resulting set let $i$ be their last common source level, i.e.
$$
G^{-i-1}<\rho(x,y)\le G^{-i}.
$$
Assume the seeds satisfy the forward prefix property: at every level $i$ points in a common source class have equal target prefixes through $i$. This property is preserved, since any earlier $y$ in a common class with $x$ at level $i$ has $i\le m$ and is in the same class as $a$ there. In the other direction, (1) with $t=0$ forbids $x,y$ from still sharing a target cell at depth $i+L$. The position $e$ of their first different digits therefore satisfies
$$
i+1\le e\le i+L. \tag{2}
$$

## 2. Euclidean realization for known horizon

Use no seeds and take
$$
s=\lceil Q^{1/L}\rceil,\qquad
p=\lceil(Ls+1)^{1/d}\rceil,\qquad G=2p .
$$
Use all digits in $\{0,\dots,p-1\}^d$. For a string $(z_j)$ give its point the image
$$
F(x)=\sum_{j\in\mathbb Z}z_j G^{-j}.
$$
This sum is finite if the all-zero tail is used after the first empty child. The construction is well-defined also on unbounded scales: each arrival copies just the relevant part of a finitely represented string and makes at most $L$ new choices before entering an empty cell.

At the first difference $e$, some coordinate differs by at least $G^{-e}$ in the leading term, and the difference of later terms in that coordinate has absolute value at most $G^{-e}(p-1)/(G-1)<G^{-e}/2$. Conversely equal prefixes through $i$ bound the Euclidean difference by $\sqrt d\,G^{-i}(p-1)/(G-1)$. By (2),
$$
\frac12 G^{-L}\rho(x,y)\le \|F(x)-F(y)\|_2
                    \le \frac12\sqrt d\,G\,\rho(x,y).
$$
The distortion is at most $\sqrt d\,G^{L+1}$. A noncontracting normalization, if wanted, is obtained by a fixed dilation chosen before any arrival.

Since $\log G\le (\log Q)/(dL)+O_d(\log(2L))$, taking
$$
L=\left\lceil\sqrt{\log Q/\log\log(3Q)}\right\rceil
$$
proves the theorem. No assertion of an optimal subpower factor is intended.
