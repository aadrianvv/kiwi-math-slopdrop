# The linear regime of the Fishburn–Trotter problem

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r019.md)
>
> **Lean (✅):** [Affine theorem and all maximizing patterns](../../formalization/KiwiLean/P6c.lean), using only standard axioms. [Replay](../../formalization/replays/check-p6c.sh). This does not cover the separate [uniform companion](supporting/extensions/linear.md).

[Fishburn and Trotter (1992), §5, p.40](https://trotter.math.gatech.edu/papers/76.pdf#page=16) ask whether the optimal patterns for the largest number of linear extensions with exactly $m=an+b$ comparable pairs are similar for all large $n$, and how to describe them. Their Theorem 1 shows that every maximizer is a semiorder. We give explicit eventual patterns. We do not give an effective onset. [Fishburn (1999)](https://doi.org/10.1023/A:1006466932096) covers $m\le 2n-3$ according to its zbMATH review, [Zbl 0968.06001](https://zbmath.org/0968.06001) (“the authors specify $M_n(k)$ for all $k\le 2n-3$”); the full paper was not available to us. In the notation below this includes every $0<a<2$ eventually, and $a=2$ with $b\le-3$. The extension concerns $a>2$ and $a=2$ with $b\ge-2$. We include the earlier range to give one classification.

**Proposed theorem.** Fix $a>0,b$ with $m=an+b$ integral for infinitely many positive integers $n$, hence $a,b$ are rational. Write $r=\lceil a\rceil$. For all sufficiently large admissible $n$, the maximum divided by $n!$ is of order $n^{-r}$. The following rules describe all maximizers up to isomorphism.

* If $a=r$ and $c=b+r^2\ge0$, the exact maximum is $r!(n-r)!/(c+1)$. The orders are ordinal sums of lower centers, the $n-r$ leaves, and upper centers. On the $r$ centers together and on the leaves the two induced orders are an antichain and a star of $c$ comparisons with all other points isolated, in either order. The empty star denotes no comparisons. A star on the centers is possible only when $c\le r-1$; for $c\ge r$ the star lies on the leaves.
* If $r-1<a<r$, or $a=r$ and $b+r^2<0$, up to duality the winning orders have $r$ incomparable bottom points with nested sets of successors in the remaining $n-r$ independent points, and no other relations. When $a=r$ the degrees are as equal as possible, giving a unique order up to duality and isomorphism. For $r-1<a<r$ put $D=r-a$. Compare
$$
 F_1=1+\frac{D}{r(1-D)},\qquad F_r=(1-D/r)^{-r}.
$$
If $F_1>F_r$, take $r-1$ degrees equal to $N=n-r$ and the remaining degree equal to $m-(r-1)N$. If $F_1<F_r$, make the $r$ degrees as equal as possible. These alternatives give distinct rules for $r\ge2$ and there is no tie. For $r=1$ the degree is simply $m$. In each case the order is unique up to duality and isomorphism.

Here $m$ is exact, with no rounding. All nonintegral parameters are restricted to admissible orders. If one instead uses $m=\lfloor an+b\rfloor$ with rational $a,b$, the result applies separately on each residue class modulo the denominator of $a$, by adjusting $b$.

The case $a=0$ and constant nonnegative integer $b$ already follows from the sparse star theorem of Fishburn and Trotter.

## Prior work and what is new

The problem, the semiorder reduction (Theorem 1, credited there to Trotter) and the star theorem for $m<n$ (Theorem 2) are in [Fishburn and Trotter (1992)](https://doi.org/10.1016/0012-365X(92)90036-F), which also settles $m=n$ and $m=n+1$ for large $n$; the rules below agree with those cases ($(n-1,1)$, and $(n-1,2)$, $(n-1,1,1)$ in their standard format). [Fishburn (1999)](https://doi.org/10.1023/A:1006466932096) determines all maximizers for $m\le 2n-3$ according to its zbMATH review, so for $0<a<2$, and for $a=2$ with $b\le-3$, the theorem here is an eventual re-derivation of known results; this includes the $F_1$ versus $F_r$ switch for $r=2$, which must appear in that paper if its classification is complete (we could not compare). What this writeup adds is the eventual classification for $a>2$ and for $a=2$, $b\ge-2$, with the exact maximum $r!(n-r)!/(c+1)$ in the complete-join case and the vertex comparison of the nested integral $W$ for $r-1<a<r$. No later work on this question was found (searches of December 2026 in the [review report](../../review/reports/r019.md)).

## Extracting the large degrees

Use independent uniform labels on $[0,1]$. The probability of respecting every comparison is the number of linear extensions divided by $n!$. Write $N=n-r$.

There is always a construction of probability $\gg_{a,b} n^{-r}$. If $m\le rN$, choose any $m$ comparisons from $r$ points into the remaining $N$, with no other comparisons. Having those $r$ points appear first suffices. For $m>rN$ we necessarily have $a=r$ eventually and $m-rN=b+r^2$ is constant. Use all $rN$ edges and insert a star with that many extra edges among the $N$ points. This costs a fixed additional factor.

Start from any maximizing sequence. In the comparability graph there must be at least $r$ vertices of degree $\Omega(n)$. Otherwise pass to a subsequence where the $r$th largest degree is $o(n)$. Delete the first $r-1$ vertices. At least $(a-r+1)n+O(1)$ edges remain and the maximum degree is $o(n)$. If $2r+1$ vertices have remaining degree at least $\sqrt n$, greedily give each a disjoint set of $\lfloor\sqrt n/(4r+4)\rfloor$ neighbors, avoiding these centers. Each such star costs a factor at most $1/(1+\lfloor\sqrt n/(4r+4)\rfloor)$, since the rank of the center among its points is prescribed. The stars are independent, contradicting the lower bound. Otherwise remove the at most $2r$ vertices above this degree threshold. This removes $o(n)$ edges. A greedy matching now has size $\Omega(\sqrt n)$ and its orientations alone cost an exponentially small factor in $\sqrt n$, again impossible.

Take the top $r$ vertices as centers and call the other $N$ points leaves. The number of comparable leaf pairs is bounded. Indeed if it diverges along a subsequence, split the leaves by independent fair coins. With probability tending to one the first side contains linearly many neighbors of each center, by concentration. The expected number of leaf edges on the second side is one quarter of their total, so a split exists with the first property and at least one eighth of those edges on the second side. On the first side choose disjoint stars for all centers with linearly many leaves each, costing $O(n^{-r})$ jointly. On the second side the probability tends to zero. To see the last statement directly, if there are $h$ edges then either the maximum degree is at least $\sqrt h$ and we use a star, or a greedy matching has size at least $\sqrt h/2$.

Consequently each center has leaf neighbors on just one side of it in the order. Otherwise transitivity gives at least its leaf degree minus one comparable leaf pairs. Moreover linearly many leaves are adjacent to *every* center, since the sum of the $r$ leaf degrees is $an+O(1)$ and $a>r-1$.

## Enough edges to join the two blocks completely

Suppose $a=r$ and $c=b+r^2\ge0$, so $m=rN+c$. There is an example with $r!N!/(c+1)$ extensions by the construction above. Here is the full description. Split the $r$ centers into lower and upper groups, either possibly empty. Form the ordinal sum of the lower group, the leaves, and the upper group. Require that the induced order on the $r$ centers and the induced order on the $N$ leaves have respectively $h$ and $l$ comparisons, $h+l=c$, one of $h,l$ zero, and each nonempty induced comparison graph a star with other points isolated. In particular comparisons between lower and upper centers count among the $h$ comparisons. All such orders achieve the stated value, since each star of $t$ comparisons costs a factor $1/(t+1)$.

Conversely, let $h,l$ denote the actual numbers of comparisons within the centers and leaves in an optimizer. Both are bounded by the previous section. We have $h+l\ge c$, with $h+l-c$ missing center–leaf comparisons. Write $u$ for the number of lower centers. Each lower center is below each upper center by transitivity through a common leaf. Write $P_C,P_L$ for the induced orders on the two blocks.

All but $O(1)$ leaves are comparable to every center and have no leaf comparison. In a uniform random extension of $P_L$, the exceptional leaves occupy uniformly random slots as a set, since all other leaves are isolated there. With probability $1-O(1/n)$ the first and last leaves are both nonexceptional. In that case, for any fixed extension of $P_C$, exactly one interleaving is allowed, placing all lower centers first and all upper centers last. In all cases there are boundedly many interleavings, since lower centers must precede the first nonexceptional leaf and upper centers must follow the last such leaf. Consequently
$$
 e(P)=(1+O(1/n))e(P_C)e(P_L)
     \le(1+O(1/n))\frac{r!N!}{(h+1)(l+1)}.
$$
The inequality uses [Fishburn–Trotter, Theorem 2](https://trotter.math.gatech.edu/papers/76.pdf) for a fixed number of comparisons smaller than the ground size. If needed, adjoin isolated points to meet that hypothesis, which preserves the proportion of permutations that are extensions. Equality in the block inequality requires a star when the number of comparisons is positive.

Since $(h+1)(l+1)\ge c+1$, the integer denominator and the construction force $h+l=c$ and $hl=0$ for large orders. Thus every center–leaf comparison holds and the count factors exactly. Equality in each block is necessary, proving the description.

## Fewer edges than a complete join

Let $d_i$ be the leaf degrees, $1\le i\le r$. For each center let $x_i$ be its label if below its leaf neighbors, and one minus its label otherwise. Without center–center and leaf–leaf constraints a leaf adjacent to centers $I$ has available interval length at most $1-\max_{i\in I}x_i$ (an empty maximum means zero). The exact length is the positive part of one minus the sum of the two separate maxima over centers of each orientation.

Replacing all orientations by bottom centers relaxes the integrand. For fixed $x$, sort the centers in descending order of $x_i$. The number of leaves constrained by one of the first $t$ centers is the size of their neighborhood union, at least the largest of their degrees. Thus the product of lengths is maximized pointwise by nesting the neighborhoods at the prescribed degrees. Indeed the sorted list of imposed lower bounds is then coordinatewise minimal. Denote the resulting integral by $W(d)$.

If the original poset has any comparable centers or leaves, there is a uniform loss of order $n^{-r}$ from $W(d)$. To see this restrict all $x_i$ to $[1/n,2/n]$, where the relaxed product is at least $(1-2/n)^N$. If both orientations occur, the linearly many common leaves each lose at least $1/n$ of interval length compared to the same-orientation bound. Their product loses a fixed positive fraction. If orientations agree and two centers are comparable, half this small box violates the center comparison. Finally if two leaves are comparable, conditional on the center constraints each of those two labels has an independent uniform interval containing $[2/n,1-2/n]$ before testing leaf comparisons. The probability of violating the comparison is bounded below positively. In all cases integration gives the claimed loss.

The degree sum falls short of $m$ by only a bounded amount. Since $m<rN$ for large orders, increase degrees by this total to get $d'$ of sum $m$ and entries at most $N$. Then $W(d')=W(d)+O(n^{-r-1})$. To verify this expansion, integration in each ordered sector gives
$$
 W(d)=\sum_{\sigma\in S_r}\prod_{t=1}^r
       \frac{1}{t+\max_{i\le t}d_{\sigma(i)}}.
$$
Indeed set $y_i=1-x_{\sigma(i)}$ so $0\le y_1\le\cdots\le y_r\le1$. The exponent of $y_t$ is the increment in the union size of the first $t$ neighborhoods. Successive integration yields the formula. Each degree is linear in order of magnitude and a bounded change of the degrees alters every denominator by a bounded amount. Hence the loss contradicts optimality. There are no center or leaf comparisons internally. Mixed orientations would force a center comparison through a common leaf. Nonnested neighborhoods would give strict loss on a positive-measure sector ordering two incomparable neighborhoods first, so nesting too is necessary.

## Choosing the degrees

It remains to maximize $W$ for $N\ge d_1\ge\cdots\ge d_r\ge0$, $\sum d_i=m$. The claim is immediate for $r=1$, so assume $r\ge2$.

First consider lists with $d_i=m/r+O(1)$. Write $v_i=m/r-d_i$ and $M=m/r$. For a uniform random permutation $\sigma$, expansion of the formula gives
$$
 \frac{M^r W(d)}{r!}
 =1+\frac{1}{M}\left(\sum_{t=1}^r\mathbf E\min_{i\le t}v_{\sigma(i)}
             -\frac{r(r+1)}2\right)+O(M^{-2}).
$$
Balancing two entries of $v$ differing by at least two by a unit transfer cannot decrease any expected minimum. Indeed the minimum of any fixed subset of coordinates is concave, and the balanced vector is a convex combination of the initial vector and its transposition. For $t=2$ the improvement is strict by considering the subset comprising the two changed coordinates. Hence the balanced degrees uniquely maximize the first-order coefficient up to permutation. There are finitely many possible bounded deviation lists, since the $v_i$ are multiples of $1/r$. Thus among these lists balancing wins for sufficiently large $n$. This proves the case $a=r$, $b+r^2<0$, since then $\sum_i(N-d_i)$ is constant.

Now suppose $r-1<a<r$. On the ordered simplex each maximum in the formula for $W$ is a fixed coordinate. Each summand is convex as the exponential of a convex function. Put $D_n=r-m/N=D+O(1/n)\in(0,1)$ for large $n$. The ordered nonnegative deficits $N-d_i$ sum to $ND_n<N$, so the real simplex has just $r$ vertices, indexed by $s=1,\ldots,r$. At vertex $s$ the last $s$ deficits are all $ND_n/s$ and the others vanish. Indeed subtraction of consecutive entries converts these constraints into a single weighted sum of nonnegative increments.

At vertex $s$ the scaled value $N^rW/r!$ tends to
$$
 F_s=\mathbf E(1-D/s)^{-T},
$$
where $T$ counts the initial run of indices among the last $s$ in a uniform random permutation. The formula follows directly by taking limits in the ordered integrals. At $s=1,r$ it gives precisely the two values in the statement. For $2\le s<r$, we have $\mathbf E T=s/(r-s+1)$ by distributing the selected indices among the gaps of the unselected ones. By the chord bound for the convex exponential on $0\le T\le s$,
$$
 F_s\le 1+\frac{(1-D/s)^{-s}-1}{r-s+1}
 \le 1+\frac{(1-D/2)^{-2}-1}{2}
 < e^D\le F_r .
$$
Here $(1-D/s)^{-s}$ decreases in $s$, and the series of $(1-D/2)^{-2}-1$ has linear term $D$ and remaining terms summing to at most $2D^2$ for $0\le D\le1$. Thus the middle bound is at most $1+D/2+D^2<e^D$ for $0<D<1$.

The two endpoint values cannot tie. Setting $x=D/r$, equality would give the rational root $0<x<1/r$ of
$$
 (1-(r-1)x)(1-x)^r-(1-rx)=0.
$$
Its reduced denominator would divide the leading coefficient of absolute value $r-1$, which is impossible.

In fact the rule has a single transition for each $r\ge2$. The ratio
$$
 \frac{F_r-1}{F_1-1}=(1-D)\sum_{j=1}^r(1-D/r)^{-j}
$$
decreases strictly from $r$ to zero. Each summand including the prefactor has negative derivative since $j(1-D)<r-D$.

If $F_1>F_r$, the first vertex is eventually strictly best, and it has integer degrees. Convexity yields uniqueness. If $F_r>F_1$, the last vertex is eventually strictly best with a positive gap in scaled value to all others. Integer balancing realizes its scaled value within $O(1/n)$ because every degree changes by at most one. By convexity any maximizing integer point must therefore have total barycentric weight $O(1/n)$ on all other vertices, so its degrees differ by $O(1)$ from the last vertex. The local balancing result above finishes the proof. $\square$

## Scope and finite checks

See the [source comparison](supporting/extensions/sparse-prior.md). The [finite check](supporting/extensions/sparse_check.py) enumerates the standard semiorder vectors of Fishburn and Trotter, p. 27, through $n=12$, counting extensions by deleting minimal elements. It also checks the displayed nested integral for all such two-layer vectors with at most four nonempty successor sets and the classical star values for $m<n$. These checks illustrate why the assertion is eventual. At $n=12$, $m=3n-6=30$, the maximum is $1\,048\,320$ whereas the eventual construction gives $544\,320$. No finite threshold is inferred from this computation.

*Replay (verification campaign).* The check is sanity-only: the proof does not use it. From the repository root, `python3 projects/linear-extensions-and-order-polytopes/supporting/extensions/sparse_check.py` (Python 3 standard library, about 1 s) ends with the line `12 208012 1048320 544320`; it raises if Python runs with `-O`.

The [uniform classification](supporting/extensions/linear.md) extends the result to all $0\le m\le Cn$ simultaneously, for fixed $C$. It includes the additional switch when $m-r(n-r)$ grows on the square-root scale.
