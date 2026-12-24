# A finite version of the planar projection argument

Use the notation and projection count of [the planar proof](../../p9d-planar-sets.md). We give an explicit recursive threshold $N(C,h)$ ensuring an empty $(h+1)$-gon whenever $|A|\le Cn$ and $n\ge N(C,h)$. Take integers $C\ge1$, $h\ge2$. The recursion is very large. It uses no compactness or infinite Ramsey theorem.

Put $M(r)=12C\,2^r$. Root at $v_0$ and write $D_s=A_{0,s}$. A good index $s$ has $|D_s|\le M(s)$ and $B_{0,s}(r)\le M(r)$ for $1\le r<s$. Call an increasing list of good indices **consistent** if, for each listed $s$, every pair of distinct points of $D_s$ has the same nonzero orientation sign against every later listed center. There is no condition on $D_s$ when $s$ is last.

## How long a list suffices

The following instruction reads a prefix of a list of increasing indices, all at least two.

* $F(0,r)$ reads one index.
* $F(t,r)$ for $t>0$ reads $M(r)$ successive groups. Each group consists of two indices $s,b$ followed by $F(t-1,b)$.

Our stopping rule is to finish $F(h,1)$ and read one additional index $z$. This stops on every infinite increasing list by induction on $t$.

Suppose a consistent list has reached the stopping rule. Use the horizontal order given by projection from $v_z$ on all the earlier caps, as in the planar proof. There are no ties there. The vertices are in increasing order and every point of $D_s$ lies between $v_0$ and $v_{s-1}$. On each earlier cap separately run the greedy chain from $v_0$, taking the immediate successor first and thereafter the first later point making a strictly positive turn, until this fails.

Consider a call $F(t,r)$ where every cap in the call has the same initial greedy chain and its next step exists and is at most $v_r$ in the horizontal order. This holds initially for the chain $v_0$ since $v_1$ is available. If $t>0$, the next greedy point can only move earlier as the caps grow, since the current chain is fixed. There are at most $M(r)$ possible points by the final center's strip count. Hence one of the $M(r)$ disjoint groups has constant next point, since at most $M(r)-1$ changes occur. In this group the extended common chain lies already in $D_s$. Its last pair $p<q$ has positive orientation against $v_b$ by consistency with the final center. Also $q<v_b$, and $v_b$ belongs to every cap in the subcall $F(t-1,b)$. This establishes the induction hypothesis there with the extended chain. Descending to $t=0$ yields a cap with a greedy chain of at least $h+1$ points. As in the planar proof, skipped points lie strictly below the new edge and the cap contains every original point in the polygon. This proves emptiness.

## Computing a sufficient range of indices

The following recursion outputs a finitely supported rational probability distribution on offsets. An input consists of a finite nonempty family $H$ of unfinished histories (prefixes of the stopping rule), a lower bound $L\ge2$ greater than every index in those histories, and a rational $0<\delta\le1$. For any one history in $H$, whenever good indices have mass at least $\delta$, we will be able to append indices from the support to finish the rule, with consistency among the **appended** indices. Constraints from earlier history are handled by the calling procedure.

Use $T=\lceil4/\delta\rceil$ successive blocks of mass $1/T$ each, all on disjoint increasing ranges starting at or above $L$. The first block is a single atom at $L$. To build each further block, let $U$ be the largest offset used so far and set
$$
 J=\left\lceil 40 M(U)^2/\delta\right\rceil.
$$
Form $H'$ of all unfinished histories obtained by appending one index from the already built blocks to any history of $H$. Split this block into $J$ successive equal-mass subblocks. Each subblock is a rescaled copy of the output for $H'$, lower bound one more than the largest offset already used, and threshold $\delta/2$. If $H'$ is empty use a single new atom for each subblock.

This recursion terminates. An infinite chain of nested calls would give nonempty finite families of unfinished histories at successive lengths, each history extending one in the preceding family. By successively choosing a history with arbitrarily long descendants one gets an infinite list never satisfying the stopping rule, a contradiction. Each call makes only finitely many child calls, so nontermination would indeed yield such a chain.

To verify the output, take a good index $s$ from the earliest block containing one. If it finishes the history we are done. Otherwise later blocks have combined good mass at least $\delta-1/T\ge3\delta/4$. Thus one later block has conditional good fraction at least $3\delta/4$. Its parameter $U$ is at least $s$.

For each pair in $D_s$, the line through it meets the boundary of the convex polygon in at most two points or one edge. Along the later vertices the sign of orientation can therefore have at most two zeros and at most two switches between nonzero signs after zeros are ignored. At most four subblocks for each pair contain a zero or fail to have constant sign on their support. Discard these exceptional subblocks for all pairs. Their total conditional mass is at most $4M(U)^2/J\le\delta/10$. Some remaining subblock has conditional good fraction at least $\delta/2$. Its recursive guarantee applies to the current history extended by $s$, and all indices it supplies are consistent with $s$ by the choice of subblock. This proves the claimed property by induction over the computation.

## Passing from the projection count to the weighted guarantee

There is one adjustment to the construction of the distribution. Replace **every singleton atom allocation in the algorithm itself** at a fresh lower bound $a$ by the uniform distribution on the integer window $[a,2a-1]$, and update the largest offset used to $2a-1$ before constructing the next part. Include every offset of each such window in the support used to form $H'$. The termination and correctness arguments are unchanged because they used only that each allocation has finite ordered support and the indicated total mass.

Start the adjusted algorithm with the family containing only the empty history, $L=2$, and $\delta=1/2$. Let $R$ be its largest offset. Take $N(C,h)=3R$. For $n\ge3R$ the projection count in the planar proof gives
$$
 \sum_{k=2}^{2a-1}\mathbb E_i W_{i,k}\le3C(2a-1)
$$
for each allocated window. Thus the expected fraction of bad offsets in that window over a uniform root is at most $3C(2a-1)/(12Ca)<1/2$. The final distribution is a convex combination of these uniform window distributions. Consequently there is one root where good offsets have mass at least $1/2$. Applying the recursive guarantee finishes the proof.

In particular, for a discrete planar set of Helly number at most $h$, any polygon with $m$ vertices and $j$ other points satisfies $m<N(C,h)$ or $m<j/(C-1)$ for every integer $C\ge2$. The cases of a point and a segment have at most two vertices. The polytopal formula therefore gives the effective bound
$$
 c(S,k)\le\inf_{C\in\mathbb Z,\ C\ge2}\max\{N(C,h),\ k/(C-1)\}.
$$
