# Positive weighted intersections

This supplement uses the notation, estimates and finite check of the [product proof](../../results/posets-and-topology/r011-ahlswede-cai-zhang-constant-union-conjecture/PROOF.md). Here the weights are on the elements of the intersection. Section 6 of [Ahlswede, Cai and Zhang](https://noah.nrw/ubbihs/download/pdf/5110281) considers product measures on the families. This is a separate extension. See [sources](../../results/posets-and-topology/r011-ahlswede-cai-zhang-constant-union-conjecture/PRIOR.md).

Let $w_i>0$ be arbitrary real weights, $w(S)=\sum_{i\in S}w_i$, and let $T>0$ be an attainable sum. Put
$$
 t=\min\{|S|:S\subseteq[n],\ w(S)=T\}.
$$
If $w(A\cap B)=T$ on $\mathcal A\times\mathcal B$, then
$$
 |\mathcal A||\mathcal B|\le\max_{t\le j\le n} 2^{n-j}\binom jt .
$$
This universal bound in terms of $n,t$ is sharp, by taking identical weights. In particular if $w_i\le1$ it implies the same bound with $t$ replaced by $\lceil T\rceil$, since the displayed maximum is nonincreasing in $t$. A formulation using only the actual cross intersection sizes would be stronger. We use the minimum over **all** sets of weight $T$.

## Reduction and small families

First prove the bound $2^n c_t$ by induction on $n$. Deletion works as before. A projected family after discarding all members using one coordinate on one side still has common weight $T$ on cross intersections, and the minimum cardinality to realize that weight cannot decrease. Hence we may assume strict majority on both sides and maximality under the weighted equality. In particular both families are full binary slices of their affine hulls. Use the positive definite inner product $\langle x,y\rangle_w=\sum_i w_ix_iy_i$ throughout the linear algebra. The affine dimension bounds, disjoint pivot choice, and support bounds (3) are unchanged. For example, two-element supports still force identical columns in the opposite family, and two such supports from opposite families cannot share a coordinate. A single shared coordinate contradicts weighted orthogonality. Two shared coordinates are impossible since a two-coordinate direction has opposite signs while its coordinates must coincide by the other support.

On any $m$ bits a fixed-weight event is an antichain. If all its members have size at least $h$, its probability under independent fair bits is at most
$$
 \max_{j\ge h}2^{-m}\binom mj\le c_h
$$
by LYM. This settles a singleton family. Two members are again impossible by strict majority.

For three members use the common and three missed groups of sizes $o,u,v,w$ as in the main proof, ordered $u\ge v\ge w$. Write $O,U,V,W$ for the **weights** selected on them by independent fair bits. As before all three missed groups are nonempty. Compatibility requires
$$
 U=V=W,\qquad O+2W=T.
$$
It suffices to bound its probability by $c_t/3$. For $t\le2$, conditioning on the common and last groups gives at most $(1/2)^2\Pr(O+2W=T)\le1/8$.

For $w\ge3$ the atoms of $U,V$ are at most $3/8$. If $o+w\ge t/2$ then $\Pr(O+2W=T)\le c_{\lceil t/4\rceil}\le2c_t$ as before. Otherwise any compatible choice requires more than $t/2$ selected points in the $U$ group, since $O+W+U=T$. Thus the three factors, bounding $O+2W=T$ and then the $V,U$ events, are at most $3/8,3/8,\sqrt2\,c_t$. Either bound suffices.

Now $w\in\{1,2\}$ and $t\ge3$. Fix the last group's exact selected subset, of size $j$. For $j=0$ the conditional probability of compatibility is at most $2^{-2w}c_t$. For $j>0$, write $d,e,f$ for the least cardinalities attaining $T-2W,W,W$ in the common, first and second groups respectively, taking the conditional probability to be zero if any target is impossible. Then $e,f\ge1$ and $d+\min(e,f)\ge t-j$, since the minimizing choices combine with the last group's points to give weight $T$. Thus this conditional probability is at most
$$
 c_d c_e c_f\le M_{t-j},\qquad M_h=\max\{c_{h-1}/4,c_h^2\}\quad(h\ge1).
$$
Indeed, for $m=\min(e,f)$ between $1$ and $h$, the sequence $c_{h-m}c_m^2$ is log-convex by the successive ratios of $c_i$, so its maximum is at an endpoint. Larger $m$ give no more than $c_h^2$.

For $w=1$ the result follows from $c_t/8+M_{t-1}/2\le c_t/3$ for $t\ge4$. For $t=3$ if $\min(e,f)=1$ use $c_{t-2}/4$ in place of $M_{t-1}$, and otherwise $u,v\ge2$ improve the $j=0$ contribution to at most $c_t/32$, which suffices. For $w=2$ and $t\ge4$ use
$$
 c_t/64+M_{t-1}/2+M_{t-2}/4\le c_t/3.
$$
Both comparisons start at four and then persist because each ratio $c_{t-i}/c_t$ is nonincreasing and so is $c_{t-i}$. At $w=2,t=3$, if $o>0$, use $(1/2)^2\Pr(O+2W=T)\le3/32$. If $o=0$ the last group must select either both points or a singleton to attain $T/2$, and the two possibilities exclude one another by positivity. These cases give at most $1/16$ or $(1/2)c_2^2$, respectively.

## Entropy and supports

For the larger families all exposure and affine-density calculations are unchanged. In (4) and (5) use $t\le\mathbb E|A\cap B|=\sum p_iq_i$. We show that (6) also holds.

For a three-coordinate support with $e_j<1$, the direction has three nonzero entries $\pm1$. Its weighted relation on the opposite columns must have both signs. Up to renaming, $w_1B_1+w_2B_2=w_3B_3$ holds identically. Strict majority gives a simultaneous one in the first two columns, so $w_1+w_2=w_3$ and all three opposite columns coincide. Every opposite direction touching this triple therefore uses all three positions with equal entries. In particular triples with $e_j<1$ are disjoint across the families.

Starting from independent uniform members, whenever such a bit is free conditional on the exposed pattern, set it to the choice selecting **one** of its three points instead of two. This preserves membership by the product structure of completions. All changes have disjoint supports. For each triple, if the opposite member uses the triple the expected reduction in ordinary intersection size conditional on freedom is $1/2$, and otherwise zero. By independence and strict majority the unconditional reduction is at least $(1-e_j)/4$. Every new cross pair still has at least $t$ common points. Thus
$$
 t\le\sum p_iq_i-\tfrac14\sum_{j:\,|S_j|=3}(1-e_j),
$$
where $S_j$ denotes a support and the probabilities refer to the original sample. In the proof of (6), the forcing charge is at most $2E-\frac12\sum_{|S_j|=3} e_j$. Together with the displayed deduction this absorbs the overlap loss $H_3/4$, giving exactly (6).

## The finite range without a ground-size bound

The large-$t$ argument never requires a bound on $n$. For $9\le t\le255$ we can use the existing check unchanged. Suppose a numerical tuple survives all inequalities and $n>4t-4$. As $r\le s$, the Wallis estimates in the main proof imply $s<t$. Indeed, if $s\ge t$ then
$$
 \alpha\beta\le(5/8)\sqrt{8/(\pi(t+1))}<2c_t.
$$
Also $k\le(\log_2 t)/2$ follows from $2^k c_t\le25/64<1/2$ by (1) and $c_t\ge1/(2\sqrt t)$. The same density bound already excludes $t\le8$ in this large-family case since $2c_8=6435/16384>25/64$. Reduce $n$ by an even number to $n'\in\{4t-5,4t-4\}$ and decrease $a,b$ by half that number each, leaving $k,r,s$ unchanged. This is purely a reduction of the tuple in the inequalities. Conditions (3) are unchanged because $2a-r\le n$ and $2b-s\le n$ are translation invariant under this operation. Hence
$$
 \min(a',b')\ge(n'-s)/2-k\ge(3t-4-\log_2 t)/2>t.
$$
The density caps do not decrease, and (6) is unchanged. Inequality (4) holds from its first term alone. For (5), using $\max(F',G')\le n'/2$ and $F'+G'=n'-k-r-s$, we have
$$
 n'-\max(F',G')-\tfrac12\min(F',G')\ge n'/4+(k+r+s)/2>t.
$$
Consequently the finite check would have found the reduced tuple, a contradiction.

## Small ground sets

For $n<2t-1$ apply induction on $n$. Restricting both families to members containing $i$ and removing $i$ leaves weight $T-w_i$ whose minimum realization size is at least $t-1$ whenever the restriction is nonempty. Its product is at most $\binom{n-1}{t-1}$ by induction and monotonicity of the optimum. Summing over $i$ counts every cross pair at least $t$ times, as needed. $\square$

## Equality

Except when $n=t$, the [ordinary classification](../../results/posets-and-topology/r011-ahlswede-cai-zhang-constant-union-conjecture/equality.md) holds with the additional condition that every active point has weight $T/t$. Here a point is active if it occurs somewhere on each side.

First take $n\ge2t-1$ and induct on $n$. In the strict-majority case the large-family estimates remain strict as in the main classification. The singleton LYM estimate at equality requires the full $t$th level, since for $j>t$ the normalized binomial coefficient is bounded by $c_j<c_t$. This forces $n=2t-1$ by strict majority and all active weights equal to $T/t$. In the triple estimates only $t=2$ admits equality. It needs $\Pr(O+2W=T)=1/2$, and the opposite family must contain every compatible set. If $o+w\ge3$ this probability is smaller. On two bits equality requires both singleton patterns and both must extend with conditional probability $1/4$, contradicting strict majority. Thus $o=0,w=1$. The last point is always used. The required positive atoms of $U,V$ each have probability $1/2$, which again forces both groups to have size one by strict majority. This is the singleton example with sides exchanged.

In a deletion attaining equality the projected minimum realization size is still $t$, since $c_{t+1}<c_t$. Inactive coordinates are free on the other side by maximality and can be restored directly. With every coordinate active, use the notation $i,\mathcal A_0,\mathcal A_1,\mathcal B',X$ of the ordinary classification. By induction the projected active blocks have weights $u=T/t$ throughout, and all free bits $X$ belong to $\mathcal B'$. Choose $a\in\mathcal A_1$ and a projected opposite member whose lost bit equals one. Clearing its free bits cannot decrease the intersection weight below $T-w_i$, so it still has lost bit one. Its intersection with $a$ consists of $d$ old active points, where $du=T-w_i<T$. Adjoining $i$ realizes weight $T$, so $d+1\ge t$. Consequently $d=t-1$ and $w_i=u$. Each $x\in X$ is used by some $a\in\mathcal A_1$ by activity. Toggling it freely on the opposite side changes the projected intersection weight by $w_x$, hence $w_x=w_i$. Thus all active weights agree and the ordinary classification applies.

When $n<2t-1$, equality in the averaging argument forces every cross pair to meet in exactly $t$ points. Apply the ordinary classification directly. Its full-level construction forces equal weights if $n>t$. At $n=t$ the unique extremizer consists of two singleton families containing the full set, and no equality of weights is required. This is the sole exception to the additional condition above.

## Finite check

The [small-instance check](weighted_check.py) enumerates all nondecreasing lists of weights in $\{1,2,3,4,5\}$ on at most six points and every positive attainable target. For each target it intersects compatibility neighborhoods to generate all possible maximal second families, then takes every compatible member on the first side. These cases suffice for the product bound and equality, since extending either nonempty side strictly increases the product. It checks the bound, the cardinality of every intersection at equality and the condition on active weights. The unweighted equality list is checked separately. This test is supplementary to the general proof.
