# The quantitative lattice Helly number for every $2\le k\le d+1$

**Proposed theorem.** For integers $k\ge2$ and $d\ge k-1$,
$$
 c(\mathbb Z^d,k)=g(\mathbb Z^d,k)=2^{d+1}+\binom{k}{3}-k.
$$
Here $c(\mathbb Z^d,k)$ is the least number of sets always sufficient to retain exactly $k$ common lattice points from a finite family of convex sets having exactly that many. The number $g(\mathbb Z^d,k)$ is the most vertices of a lattice polytope with exactly $k$ other lattice points.

[Horace Dong, Paper 28, Remark 1](https://github.com/Horace-Maxwell/ai4math-results/blob/v1.28.0/papers/quantitative-helly-five/note.tex) gives the general upper bound for $g$. [Averkov et al., Theorem 5](https://arxiv.org/abs/1602.07839) give the small cases through four, and Dong and [Wave 2.6](../../partials/wave-2-6-helly-five-all-dimensions/PROOF.md) give the five-point theorem. The proposed advance is attainment of the general upper bound throughout this range for $k\ge6$. It includes the high-dimensional part of the [six-point note](p9c-six-points.md), with no finite tables. The key is to put all negative entries before all positive entries, or all after, in each large support. This makes one linear functional separate every proper extension of a given sign pattern.

## The upper bound

We recall Dong's counting argument. Let $S$ contain all lattice points of the polytope, with $X\subset S$ the $k$ nonvertices. For each parity $r\in\mathbb F_2^d$ let $s_r$ count the points of $S$ with that parity. Three different points of one parity give three different pairwise midpoints in $X$. The midpoints determine the triple by adding two and subtracting the third in all three ways. Hence
$$
 |S|\le 2^{d+1}+\sum_r\binom{s_r}{3}\le 2^{d+1}+\binom{k}{3}
$$
by $m\le2+\binom m3$ for all nonnegative integers $m$. Subtract $k$.

## Construction at $d=k-1$

Use the affine lattice $\sum_{i=1}^k x_i=1$ in $\mathbb Z^k$, which becomes $\mathbb Z^{k-1}$ on dropping the last coordinate. Choose the following points.

* For each $i$ take $Y_i=2e_{i+1}-e_i$, reading $i+1$ cyclically.
* On every triple take all three vectors $e_i+e_j-e_l$ with the negative index $l$ in the triple.
* On every odd subset $S\subseteq[k]$ of size $2t+1\ge5$, take two sign vectors. They vanish outside $S$ and have $t$ negative ones and $t+1$ positive ones on $S$. One has the negatives on the $t$ smallest indices of $S$ and the other on the $t$ largest, using the usual linear order.

Call the hull $P$. We show that its lattice points are exactly the chosen vertices and the $k$ unit vectors.

The maximum of coordinate $i+1$ is two, uniquely attained by $Y_i$. Thus all $Y_i$ are extreme. Every other lattice point $x$ has entries in $\{-1,0,1\}$, since no coordinate drops below $-1$. Write $N$ and $J$ for its sets of negative and positive coordinates, so $|J|=|N|+1$. If $N$ is empty then $x$ is a unit vector. Each unit vector is a midpoint of two triple vectors when $k\ge3$, by exchanging the two other indices. When $k=2$ both unit vectors are interior to the segment joining the two $Y_i$.

Suppose $N$ is nonempty and express $x$ as a convex combination of the chosen points with positive coefficients. Every summand is $-1$ throughout $N$ by minimality. If $|N|\ge2$, no $Y_i$ can occur. Then each summand is also $+1$ throughout $J$, by maximality. If $N=\{l\}$, consider the sum of the two coordinates in $J$. Every summand has sum at most two there, so all attain two. Apart from the possible $Y_l$ this again forces both positive signs. The point $Y_l$ can occur only when $l+1\in J$, in which case it vanishes outside $N\cup J$.

Consequently any summand with nonzero entries outside $N\cup J$ is a proper extension of the specified signs. It has at least five entries in its support and equally many extra positive and extra negative entries. If such a summand exists, either every index of $N$ precedes every index of $J$ or the reverse holds. Since both sets are nonempty, this order is the same for every proper extension. In the first case
$$
 \sum_{i\notin N\cup J} i\,v_i>0
$$
for every proper extension $v$, because even its extra negatives precede all its extra positives. In the reverse case all these values are strictly negative. All other summands and $x$ give zero, a contradiction.

Thus every summand agrees with $x$, apart from the one possible $Y_l$. This last point cannot have positive weight either, as it differs from $x$. We have shown that $x$ is a chosen point and admits only the trivial representation. In particular every chosen sign vector is extreme.

The number of odd subsets of $[k]$ is $2^{k-1}$. The vertex count is therefore
$$
 k+3\binom{k}{3}+2\left(2^{k-1}-k-\binom{k}{3}\right)
 =2^k+\binom{k}{3}-k.
$$

## Raising the dimension

Use the opposite-orthant lift from Wave 2.6. For each of the two orders on the indices, increasing and decreasing, form a hull $Q_+$ or $Q_-$ by taking the unit vectors and, on every odd subset of size at least three, the single sign vector whose negatives come first in that order. On triples these are two different choices among the three available. Each hull uses $2^{k-1}$ points. They share no vertex of $P$.

Every selected vertex of $P$ stays extreme in its smaller hull. To expose $e_i$ in that hull, assign weights $3^{k-1},3^{k-2},\ldots,1$ in the chosen order, then raise the weight at $i$ to $3^k$. For a signed vector positive at $i$, the earliest remaining supported index has negative sign, with weight exceeding the sum of all later weights except that at $i$. Thus its value is strictly less than $3^k$. The same holds for any chosen vector nonpositive at $i$. As the lattice points of $P$ are known and omitted vertices of $P$ cannot enter, each smaller hull has precisely its $2^{k-1}$ chosen lattice points, all vertices.

For $s=d-(k-1)>0$ form the convex hull of
$$
 P\times\{0\},\qquad Q_+\times[0,1]^s,\qquad Q_-\times[-1,0]^s .
$$
Projection to the old coordinates lies in $P$, so the zero layer is exactly $P$. Every nonzero lattice layer uses only one of the two products, since a coordinate equal to $1$ or $-1$ forces the whole decomposition into that product. Each such layer is exposed in the new coordinates. For a positive layer use weights one on the ones and $-1/(2s)$ on the zeros, reversing signs for a negative layer. All its lattice points are consequently extreme. An original vertex at zero height stays extreme, since any decomposition must project to that same vertex of $P$, and nonzero heights over it can have only one sign. Thus the original $k$ nonvertices remain the only ones. We have added $2\cdot2^{k-1}(2^s-1)$ vertices, attaining the bound.

## Transfer to the Helly number and scope

By [Averkov et al., Theorem 2](https://arxiv.org/abs/1602.07839),
$$
 c(\mathbb Z^d,k)=\max\{g(\mathbb Z^d,k),c(\mathbb Z^d,k-1)-1\}.
$$
Their one-point value is $2^{d+1}-2$ for $d\ge2$ and the same expression equals two for $d=1$. At fixed $d$ the claimed values are nondecreasing from $k=2$ through $d+1$. Induction now gives $c=g$ throughout this range.

This research draft has no formal verification or external review. It does not settle the general equality question for $k>d+1$. The search reported in the six-point note does not establish priority for this extension.
