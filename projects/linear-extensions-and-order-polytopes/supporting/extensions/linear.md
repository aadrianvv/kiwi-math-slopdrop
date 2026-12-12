# A uniform classification for all linearly many comparisons

Use the notation and results of [the affine case](../../p6c-fishburn-trotter.md). For each fixed $C>0$ the following list contains every maximizer whenever $n$ is sufficiently large in terms of $C$ and $0\le m\le Cn$. For each positive integer $r\le\lceil C\rceil+1$ put $N=n-r$.

* For $(r-1)N<m\le rN$, include the nested height-two orders from the affine proof, up to duality. Use either degrees as equal as possible or $r-1$ degrees $N$ and the remaining degree $m-(r-1)N$.
* For $m=rN+c$, $0\le c<N$, include the complete joins described there. In detail the lower centers, leaves and upper centers form an ordinal sum. One of the two orders induced on the centers and on the leaves is an antichain, and the other has a star of $c$ comparisons and otherwise isolated points. Comparisons between lower and upper centers are included when checking this condition.
* For zero comparisons include the antichain.

Compare the exact counts in this list, keeping all ties. The counts are $n!W(d)$ in the first case and $r!N!/(c+1)$ in the second. This gives a bounded number of candidates even when the ratio $m/n$ varies arbitrarily. In particular it allows convergence to an irrational slope where the leading constants tie.

There is an explicit switch just above a complete join. For $r$ fixed and $m=rN+c$ with $c\to\infty$, $c=o(n)$, the maximum equals
$$
 r!N!\max\left\{\frac1{c+1},\ \frac1{c+r+1}+\frac rN\right\}.
$$
The first entry is the complete join with a star on the leaves, with either orientation of that star. The second entry has $r+1$ bottom points, the first $r$ of degree $N-1$ and the last of degree $c+r$, with nested neighborhoods. Take duals as well. The first entry wins for $(c+1)(c+r+1)<N$, the second for the reverse inequality, and both at equality.

For $r=1$ the switch occurs within the range of Fishburn's sequel for large $n$. We use the [same source comparison](sparse-prior.md) as in the affine case. The new uniform assertion concerns all fixed linear bounds $C$.

## Proof by subsequences

If the classification fails infinitely often, take such a sequence and pass to a subsequence on which $m/n\to a\in[0,C]$. When $a=0$ the star theorem applies immediately. Otherwise put $r=\lceil a\rceil$. First suppose $m\le rN$ throughout. All arguments of the affine case up to the formula for $W$ still apply when $m<rN$, since we used only the probability lower bound of order $n^{-r}$ and the positive lower bound on $m/n-(r-1)$. When $m=rN$ the complete-join result applies.

We give two details for degrees when $m<rN$. First, if the optimal degrees differ by $o(n)$ from $M=m/r$, then they must be balanced up to rounding. Put $v_i=M-d_i$ and $H=\max_i |v_i|$. The expansion in the affine proof now has error $O_r((H+1)^2/M^2)$. When $H$ is bounded use its balancing argument. If $H\to\infty$, the term $t=2$ in the first-order sum is
$$
 \mathbf E\min_{i\le 2}v_{\sigma(i)}
 =-\tfrac12\mathbf E|v_{\sigma(1)}-v_{\sigma(2)}|
 \le -c_r H,
$$
since $\sum_i v_i=0$. All other expected minima are nonpositive. This loses to a rounded balanced list by order $H/M$, dominating the error. The case $r=1$ needs no comparison. This handles $a=r$ from below.

Second, for $r-1<a<r$ and $r\ge2$, normalize deficits by their total and regard the scaled objective $N^rW/r!$ as a function on the fixed ordered simplex of nonnegative coordinates of sum one. It converges uniformly to a strictly convex function. Indeed all normalized denominators stay bounded below, and the summand with indices in reverse order is strictly convex, since its logarithm is a sum of strictly convex functions, one for each coordinate. The vertex comparison in the affine proof shows that only the concentrated and balanced vertices can maximize the limit, whether or not they tie. Both are approximated by feasible integer lists, so any sequence of exact winners has a further subsequence tending to one of them. At the balanced vertex apply the first detail. At the concentrated vertex, the vertex itself is integral in the original coordinates and any other nearby point is strictly worse for large $n$. To see this, write the point on a segment from the vertex to the opposite face. By strict convexity, the limiting values at all midpoints of these segments are strictly below the vertex value, uniformly by compactness. By uniform convergence and convexity the first half of each segment, apart from the vertex, still loses to it. This proves the assertion even in the tie case.

It remains to consider $a=r$ and $m=rN+c$, $c>0$, $c=o(n)$. For bounded $c$ pass to a constant subsequence and use the affine case. Henceforth $c\to\infty$.

## Localizing a growing surplus

The complete join with a leaf star has probability comparable to $n^{-r}/c$, hence much larger than $n^{-r-1}$. The argument extracting $r$ centers still works, using $2r+3$ disjoint stars of order $\sqrt n$ in the contradiction instead of $2r+1$.

Write $h$ for the number of comparable leaf pairs. We claim $h=O(c)$. Use the random split in the affine proof. The first side with the centers costs $O(n^{-r})$ and the other side has at least $h/8$ induced comparisons. For any collection of oriented inequalities on $t$ distinct unordered pairs on independent uniform labels, the probability of satisfying all is at most $1/(t+1)$. One can also apply the star theorem after adjoining isolated points to the induced leaf order. For a direct proof of the inequality, discard isolates and condition on the index $i$ of the largest absolute deviation from $1/2$ and the size of that deviation. At most one sign is allowed at $i$, and the other labels are independent uniforms on a common interval. Induction therefore bounds the probability by
$$
 \frac1{2v}\sum_i\frac1{t+1-d_i}\le\frac1{t+1},
$$
where $v$ is the number of active vertices and $d_i$ their degrees. Indeed $\sum_i d_i/(t+1-d_i)\le v$ by charging each ordered incidence $i\to j$ at most $1/d_j$, since $d_i+d_j\le t+1$. The two sides of the split are independent, establishing $h=O(c)$.

Now $h=o(n)$, so transitivity again puts all leaf neighbors of each center on just one side of it. Write $l$ for the bounded number of center comparisons. There are $h+l-c=O(c)$ omitted center–leaf comparisons. The exceptional leaves, those involved in any omission or leaf comparison, number $u=O(c)$. In a random linear extension of the leaves their slot set is uniform. If $T$ counts the exceptional prefix and suffix together, then
$$
 \Pr(T\ge t)\le(t+1)(u/N)^t\quad(1\le t\le u).
$$
Indeed prescribe the lengths of an exceptional prefix and suffix summing to $t$. Given fixed linear extensions within the two blocks, there is always one interleaving with the lower centers first and the upper centers last, since every lower center is below every upper center through an ordinary leaf. The number of interleavings is at most $(T+2)^r$, as each center must be in an end gap on its corresponding side of the ordinary leaves. When $T=0$ there is exactly one. Thus
$$
 e(P)=(1+O_r(c/n))e(P_C)e(P_L)
 \le (1+o(1))\frac{r!N!}{(l+1)(h+1)} .
$$
Since $h\ge c-l$, comparison with the complete join forces $l=0$. All centers are on the same side, say below their leaf neighbors. The leaves must induce a star of $h$ comparisons with otherwise isolated points. Indeed $h\ge c\to\infty$ and $h<N$, and [Fishburn and Trotter, Theorem 3 and the formula on p. 32](https://trotter.math.gatech.edu/papers/76.pdf#page=8) bound the extension count of any nonstar by $N!(h+2)/(2h(h+1))$, a factor tending to $1/2$ of the star bound.

## Counting the remaining interleavings

Let $x$ be the star root. Let $d$ centers miss $x$ and let $D$ be the number of other center–leaf omissions, so $h=c+d+D$. If the root is above the other star vertices then $d=0$ by transitivity, since there are fewer than $h$ omissions and hence each center sees at least one of the $h$ vertices below $x$.

For a uniform random order of the centers and independent uniform extension of the leaves, count first those interleavings where only $x$ may precede any center. If $x$ is above the star vertices there is only one such interleaving. If $x$ is below them, its probability of being first among all leaves is $(h+1)/N$. In this case it may precede any trailing run of centers missing $x$. The expected number of possibilities beyond the default is the expected length of that terminal run, $d/(r-d+1)$, by the gaps description used in the affine proof. Thus in either case the expected number of these interleavings is
$$
 1+\frac{h+1}{N}\frac{d}{r-d+1}.
$$

All other interleavings have expectation $O_r(D/N)$, uniformly even when $h\to\infty$. Let $B$ be the set of nonroot leaves involved in omissions, so $|B|\le D$. Let $t$ be the number of leaves before the last center. In an extra interleaving the first $t$ leaves must lie in $B\cup\{x\}$, with at least one in $B$. For $t=1$ the probability is at most $2D/N$ when $D\ge1$. For $t\ge2$ it is at most $t(D/N)^{t-1}$. Indeed a uniform leaf extension is obtained from a uniform permutation by swapping $x$ into the earliest or latest of the star's occupied slots, as appropriate. Each admissible output has exactly $h+1$ preimages. For $t=1$ the first entry can only change to a nonroot leaf if it was previously $x$. For $t\ge2$, at least $t-1$ of the original first $t$ entries must be in $B$. Indeed if the swap crosses the end of the prefix then $x$ is either the entering or departing entry. The bound follows by choosing the possible exception and sampling without replacement. For each $t$ there are at most $(t+1)^r$ interleavings, so summation gives the estimate since $D=o(n)$. If $D=0$ there are none.

Multiplying by the within-block counts now yields
$$
 \frac{e(P)}{r!N!}
 =\frac1{c+d+D+1}+\frac{d}{(r-d+1)N}
   +O_r\left(\frac{D}{N(h+1)}\right).
$$
For each $0\le d\le r$ the configuration with a bottom root, $D=0$ and $h=c+d$ exists. All centers precede all nonroot leaves, just $r-d$ centers precede $x$, and $x$ precedes $c+d$ nonroot leaves. This order is transitive. If $D>0$, its gain in the first term over the displayed value is $D/((c+d+1)(h+1))$, strictly larger than the error for large $n$. Thus $D=0$ is necessary. Finally
$$
 \frac1{c+d+1}+\frac{d}{(r-d+1)N}
$$
is strictly convex in $d\in[0,r]$, so only the two endpoints can win. They give exactly the asserted patterns and switch. This completes the proof.

For the location and uniqueness of the other switch, at the irrational limiting slope, see [the exact count comparison](switch.md).
