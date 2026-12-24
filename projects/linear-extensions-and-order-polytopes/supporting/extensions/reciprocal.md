# The leading constant at reciprocal densities

In the [poset notation](../../p6a-extremal-rates.md), fix $p=1/k$, $k\ge2$ an integer, and write $p_n=p+(1-p)/n$. Set
$$
 A_k(n)=(2\pi n)^{(k-1)/2} k^{-k/2} k^{-n}\exp((k-1)/2).
$$
Then
$$
 \frac{f^+(n,1-p)}{n!}\sim A_k(n),\qquad f^-(n,p)\sim A_k(n)^{-1}.
$$
The corresponding maximum of $|K(G)|$ over $p_G=1-2|E(G)|/n^2\le p_n$ is also asymptotic to $A_k(n)$.

The minimum entropy $H(q)$ from [the rate proof](../../p6a-extremal-rates.md) changes branch at $p$. On a small closed neighborhood of $p$ use the comparison function
$$
 h(q)=\begin{cases}
 \log k-\frac k2(q-p),&q<p,\\
 H(q),&q\ge p .
 \end{cases}
$$
This is continuously differentiable because the right derivative tends to $-k/2$ by the formula for $H'$ in [the polynomial bounds, §3](../../p6b-relative-asymptotics.md). Also $h\le H$ since $H(q)\ge-\log q\ge\log k-k(q-p)$ on the left. Define
$$
 B_*(n,q)=(2\pi n)^{(k-1)/2} k^{-k/2}\exp(-nh(q)).
$$

We claim $|K(G)|\le(1+o(1))B_*(n,p_G)$ whenever $p_G\to p$. Repeat the record argument of §3 with $B_*$. In detail, the exponential upper bound gives $\log(|K(G)|/B_*)\le o(n)$ uniformly on this neighborhood by $h\le H$ and compactness. Thus in case of an unbounded ratio the same penalty localizes maximizers at $p$. In case of finite limiting supremum above one, take a sequence realizing it. Either way the ratios after one or two deletions are at most $1+o(1)$ times the original ratio. Since $h(p)=H(p)$ the original volumes have the optimal exponential rate and [stability](stability.md) gives $k$ parts of limiting mass $1/k$.

The lower bound for each deletion factor at limiting closed nondegree proportion $z$ is now
$$
 D(z)=\exp(-h(p)-2h'(p)(z-p))=\frac1k\exp(kz-1)\ge z,
$$
with equality only at $z=1/k$. The fiber bound from §§1 and 3 of the polynomial argument gives $D(z)\le |J|/k\le z$ where $J$ is the set of parts with negligible adjacency to the deleted vertex. Thus every vertex has exactly one such part and misses $o(n)$ neighbors elsewhere, uniformly. After reassignment any internal edge would give a two-deletion upper factor at most $1/(2k^2)+o(1)$ against a lower limit $1/k^2$. Therefore the parts are independent. Their proportions $x_i$ satisfy $\sum x_i^2\le p_G$, so their entropy is at least $H(p_G)\ge h(p_G)$. Applying the factorial estimate in §2 and Stirling's formula contradicts the choice of sequence, proving the claim.

Since $h$ is decreasing and $B_*(n,p_n)\sim A_k(n)$, this gives the upper volume bound. Parameters bounded away below $p$ are exponentially inferior by the fixed-density rate bound. The poset inequalities now follow as in §4 by polarity.

For attainment start with $k$ balanced integer sizes. Pick a largest and a smallest part, breaking ties with distinct choices. Transfer one point at a time from the latter to the former up to the last step with $\sum x_i^2\le p_n$. Initially the collision is $p+O(n^{-2})$, and after $j$ steps the sum of squared sizes has increased by $2j^2+O(j)$. Thus the last feasible $j$ is $O(\sqrt n)$ and the slack in collision is $O(n^{-3/2})$. Expanding about the uniform distribution gives
$$
 -\sum_i x_i\log x_i
   =\log k-\frac k2\sum_i(x_i-1/k)^2+O_k(n^{-3/2})
   =\log k-\frac{k-1}{2n}+O_k(n^{-3/2}).
$$
Stirling now gives $\prod_i(nx_i)!/n!\sim A_k(n)$. Successive antichain layers and disjoint chains of these sizes give both required constructions.
