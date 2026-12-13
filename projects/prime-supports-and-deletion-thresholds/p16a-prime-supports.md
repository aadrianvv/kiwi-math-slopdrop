# The polynomial scale of the Erdős–Straus prime-support problem

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r015.md)

In [Erdős, *Some applications of graph theory to number theory* (1970)](https://users.renyi.hu/~p_erdos/1970-20.pdf), pp. 138–144, let $f(k,n)$ be the least $r$ such that every set of $k$ distinct positive integers at most $n$ contains more than $r$ integers supported on a common set of $r$ primes. We will obtain an upper bound with an exact number of primes independent of the family. A small witness need not obviously extend to a prescribed larger size.

Erdős treats $k=\pi(n)+1$ with Straus, as well as $k\sim cn$. On p. 144 just after (31) he asks about $\pi(n)+1<k=o(n)$. This is [Erdős problem 983, general part](https://www.erdosproblems.com/983). Priority for some companion estimates at and below the cube-root scale [remains unresolved](supporting/support/PRIORITY.md#possible-overlap-on-small-excess).

Put $t=k-\pi(n)$. For $t=n^{\theta+o(1)}$, $0\le\theta\le1$, define
$$
 D(\theta)=\sup_{r\ge3,\ r\in\mathbb Z}
       \frac{1-1/r-\theta}{r-2}.
$$
We prove
$$
 f(k,n)=n^{B(\theta)+o(1)},\qquad k=o(n),
$$
where
$$
 B(\theta)=
 \begin{cases}
 1/2&0\le\theta\le1/3,\\
 \max\{(5-9\theta)/4,D(\theta)\}&1/3<\theta<1/2,\\
 D(\theta)&1/2\le\theta\le1.
 \end{cases}
$$
Here $D=2/3-\theta$ up to $\theta=7/12$. The two terms in the middle cross at $7/15$. All boundary values follow by continuity and monotonicity in $k$, so in upper and lower bounds we can assume $t=\lfloor n^\theta\rfloor$ away from boundaries. The $\theta=1$ lower bound is trivial by taking a family without 1. For $1\le t=o(n^{1/3}/\log n)$, the [sharp leading term](supporting/support/sharp.md) is $f(\pi(n)+t,n)\sim2\pi(\sqrt n)$.

**Precise statement.** Here $f(k,n)$ is taken in Erdős's convention (1970, p. 138), which is also that of the Formal Conjectures statement: the least $r$ such that every $A\subseteq\{1,\dots,n\}$ with $|A|=k$ has a set of exactly $r$ primes supporting more than $r$ elements of $A$. The theorem asserts: for every sequence $k=k(n)$ with $\pi(n)<k=o(n)$ and $\log t/\log n\to\theta\in[0,1]$, where $t=k-\pi(n)$, we have $\log f(k,n)/\log n\to B(\theta)$. The upper bounds below produce exactly $r$ primes, and each lower-bound family admits no set of at most $s$ primes supporting more of its elements than primes. Hence the same statement holds for the minimum-support reading $\max_A\min\{|S|:|A[S]|>|S|\}$ used in the forum discussion of problem 983.

The following supplements go beyond polynomial exponents. Put $L=\log n$, $J=\log L$, $U=\log(n/t)$ and $W=\sqrt{LJ}$.

* A [uniform estimate](supporting/support/moderate.md) gives $\log f=L B(\log t/L)+O(J)$. The [transition analysis](supporting/support/critical.md) sharpens this to
$$
 \log f\sim\max\{L B(\log t/L),\log(U+J)\}
 \qquad(\pi(n)<k=o(n)).
$$
* For $U=O(J)$ and $t=o(n)$, the [quantile theorem](supporting/support/quantile.md) locates $f$ within $O(\log J)$ of the $t$th largest value of $\omega$ on $[n]$. In particular when $U/J\to c\ge0$, we have $f\sim aJ$ with $a\ge1$ and $a\log a-a+1=c$.
* For $J=o(U)$ and $\limsup U/W\le (2\sqrt2+\sqrt6)/4$, the [dense equivalent](supporting/support/dense.md) and [transition refinement](supporting/support/transition.md) give
$$
 f\sim\max\left\{\frac{U}{\log(U/J)},\frac{4U}{\log U}\right\}.
$$
The second term comes from pairs of products with a common large prime and disjoint small supports. The general asymptotic equivalent for $f$ itself in part (ii) remains open. See [sources and priority](supporting/support/PRIORITY.md).

A [uniform approximation](supporting/support/global.md) now gives an explicit estimate within a factor $O(\log f)$ throughout part (ii). The [critical range](supporting/support/alteration.md) includes the rest of the leading constant for $U/W\to c$ with fixed $0<c<\sqrt 2$, and the [supercritical proof](supporting/support/tilted.md) uses tilted sampling of prime factors. See the [additional source notes](supporting/support/transition-prior.md).

## Lean verification of the exponent and uniform estimates

[The Lean theorem](../../formalization/KiwiLean/P16a.lean) proves the displayed
polynomial law for all $0\le\theta\le1$, including the transition points.
The proof of `exponent` only requires $k<n$ eventually. The definition of
[the least witness size](../../formalization/KiwiLean/P16a/Support.lean)
puts the choice of $r$ before the family. The [replay script](../../formalization/replays/check-p16a.sh)
checks this result and the [uniform estimate](../../formalization/KiwiLean/P16a/Uniform.lean)
$|\log f-LB(T/L)|\le 200000J$ for every admissible $t$ and all sufficiently
large $n$. This gives the equivalent $U^2/(4L)$ for $\log f$ when
$W=o(U)$ and $U=o(L)$. The [full logarithmic equivalent](../../formalization/KiwiLean/P16a/LogEquivalent.lean)
allows arbitrary $\pi(n)<k=o(n)$, even if $U/W$ has no limit.

For the transition upper bound, the [reservoir argument](../../formalization/KiwiLean/P16a/ReservoirCover.lean)
conditions on selecting all primes of one prescribed set. This increases the
expected size by at most the size of that set. Markov's inequality then
leaves a positive fraction of its inclusion probability in reservoirs of
bounded size. The [lower construction](../../formalization/KiwiLean/P16a/CriticalPool.lean)
takes one prime from each of several disjoint intervals with evenly spaced
logarithmic cutoffs. The spacings cancel in the logarithm of the product,
and the primes are automatically distinct.

The [quantile theorem](../../formalization/KiwiLean/P16a/Quantile.lean)
gives $r-1\le f\le r+1+\lceil\log_2(4r)\rceil$ and the
[explicit equivalent](../../formalization/KiwiLean/P16a/QuantileEquivalent.lean)
gives $f\sim aJ$. In the formal proof, tuples of selected large primes
determine an integer together with its cofactor even when the cofactor
shares primes with the tuple. With at most one large prime, we count
pairs of small prime supports. Both arguments allow arbitrary multiplicities,
so we only discard integers with too many distinct small prime factors
after truncating the upper tail of $\omega$.

For $J=o(U)$ and $U=o(W)$ the [dense equivalent](../../formalization/KiwiLean/P16a/DenseEquivalent.lean)
uses a moment bound on the number of distinct primes below $\exp(CU)$.
This avoids bounding the size of the cofactor in the one-large-prime case.
With at least two large primes, a [rectangle](../../formalization/KiwiLean/P16a/DenseRectangle.lean)
with one sufficiently large fixed side suffices.

The [transition equivalent](../../formalization/KiwiLean/P16a/Transition.lean)
covers every fixed $0<c<\sqrt2$. For the upper bound we group integers
by the exact number of prime factors and
[keep whole prime powers](../../formalization/KiwiLean/P16a/TransitionBlocks.lean)
when forming the two blocks. This avoids a separate estimate for the radical.
For the second lower bound, a set of $s$ primes has at most $2^s$ subsets.
This count suffices in the [deletion argument](../../formalization/KiwiLean/P16a/AlterationRandom.lean)
for a fixed transition constant.

The [global lower bound](../../formalization/KiwiLean/P16a/GlobalLower.lean)
proves $Q\ll f$ uniformly for $1\le t\le n/2$, using the $Q$ defined in
[the global approximation](supporting/support/global.md). The shift from
$t$ to $t\log n$ in the exponent accounts for the prime count at the
cutoffs in the chain and pool constructions.

The [upper bound for $U\le W$](../../formalization/KiwiLean/P16a/GlobalSubcritical.lean)
also holds uniformly. The [tilted proof](../../formalization/KiwiLean/P16a/TiltedUpper.lean)
uses a single distribution for each number $r$ of unreserved primes.
The inclusion weight at $p$ decays exponentially in $|\log p-L/r|/(16r)$.
It suffices to cover half the labels, since pairing two colors then
recovers a graph with enough edges. This avoids paying a logarithmic
factor to cover the last labels.

The [crossover proof](../../formalization/KiwiLean/P16a/GlobalUpper.lean)
uses a [forest exploration](../../formalization/KiwiLean/P16a/Forest.lean)
to save a logarithm when the target excess is large. In a multigraph with
$v$ vertices and $v+u$ edges, we can obtain any excess $1\le s\le u/4$
using at most $1000s(1+v/u)\log(2+u/s)$ edges. We start with enough
edges to obtain the desired excess or reach at least $4sv/u$ vertices.
In the second case we grow a forest from all reached vertices at once.
When enough extra edges appear, we keep just the paths to their endpoints.
This gives a depth bound involving $u/s$ even when $v$ is much larger.

Together these estimates prove $Q\ll f\ll Q\min\{\log Q,\log(2+z)\}$
with absolute constants. The [final corollary](../../formalization/KiwiLean/P16a/LogFactor.lean)
gives $f\ll Q\log f$ directly. An asymptotic equivalent for $f$ throughout
the full range remains open.

At small excess, [the Lean proof](../../formalization/KiwiLean/P16a/SharpEquivalent.lean)
includes the error estimate for each nonnegative integer $A$. It uses
[finite permutation bounds](../../formalization/KiwiLean/P16a/SharpPermutation.lean)
with $1024t\le N$ and $N-64t$ as the expansion threshold. To
[pair the large primes](../../formalization/KiwiLean/P16a/SharpPair.lean)
it compares differences of Chebyshev's $\theta$ at the endpoints, using
the error estimate from `MediumPNT` in the PrimeNumberTheoremAnd library.

In the uniform upper bound, [the color count](../../formalization/KiwiLean/P16a/UniformDirectCount.lean)
weights tuples of bucket indices by a product of reciprocal weights.
The cost of a nonzero index is absorbed separately at that position.
Only the two leading entries need to be fixed by pigeonholing.

The [middle range](../../formalization/KiwiLean/P16a/Middle.lean) uses one
graph for integers with either one or two large prime factors. A single
large prime gives a loop. Select a minimal positive-excess edge set and
delete just one of its edges before the next selection. Any subcollection
of the selected edge sets has excess at least its cardinality. To see this,
add the chosen sets back in reverse order. Each overlaps the later union
in a proper subset, whose excess is nonpositive by minimality.
[This argument](../../formalization/KiwiLean/P16a/Collection.lean) allows
the selected edge sets to overlap. Each contains at most two loops, so
[thinning the loop supports](../../formalization/KiwiLean/P16a/Loops.lean)
pays for the small primes on those loops. The other small primes all lie
in a single pool that is charged once.

## Two graph facts

An edge family has *excess* equal to its size minus its number of vertices. Graphs may have loops and repeated edges. A bicycle here means a connected subgraph of positive excess.

On $v$ vertices with $e\ge v+u$, $u>0$, there is a bicycle of at most
$$
 C(1+v/u)\log(2v)
$$
edges. Prune leaves and isolated vertices and discard cycle components. This leaves minimum degree two, with average degree at least $2+2u/v$. Start with a uniform directed edge and at each step choose uniformly among continuations other than the reverse. The uniform directed edge law is stationary. For $l$ steps after the initial edge the conditional path entropy given that initial edge is at least $l\log(1+2u/v)$, by convexity of $d\log(d-1)$ and degree bias. Hence some initial edge has at least $(1+2u/v)^l$ possible paths. If every radius-$l+1$ ball were a tree or unicyclic, the number would be at most $3v$ for a fixed initial edge. Indeed for any endpoint there is at most one simple tree route, and if a unique cycle is used its direction and total length determine the traversal, including full turns. Choose $l$ just large enough to contradict this. A breadth-first tree and two extra edges yield the claimed bicycle using the root paths to their endpoints.

Consequently, in graphs with $e\ge2v$ and size polynomial in $n$, any desired number $s$ of units of excess with $s\log n=o(e)$ can be found using $O(s\log n)$ edges. Repeatedly remove only edges of a short bicycle. Excesses of edge-disjoint subgraphs add as lower bounds even if vertices coincide.

## A thinning lemma for prime supports

Consider $\gg n^\theta$ labelled sets of primes (repetitions allowed) with product at most $n^2$, each prime at most $n^{\theta-\eta}$, for fixed $\eta>0$. For each set sort $a_i=\log_n p_i$ in decreasing order, padding by zeros. Suppose for some $0<b<\theta$, with uniform strict slack,
$$
 (a_1+a_2)/2 + \sum_{i\ge3}(a_i-b)_+ <\theta.                 \tag{1}
$$
We can find $O(n^b\log n)$ labels with excess over the size of the union of their supports at least $n^b$, provided the slack still holds after replacing $a_i$ by $\max(a_i,b)$ for the first two positions.

Include every prime up to $n^b$ in a reservoir, together with two dummy symbols. Sort the remaining positions into exponent bins of sufficiently small constant width and pigeonhole a common profile with $\gg n^\theta$ labels. Write $A_1,A_2$ for the first two upper bin endpoints, using $b$ for missing positions, and $F$ for $\sum_{i\ge3}(A_i-b)$ over the remaining positions above the cutoff. We still have
$$
 \theta-F>(A_1+A_2)/2,\qquad \theta>A_1\ge A_2\ge b.
$$
Treat the first two primes as endpoints (use dummies if absent). In every later position $i$, independently include each prime in its bin with probability $n^{b-A_i}$, where $A_i$ is the upper endpoint. A label survives when all later primes were chosen at their respective positions, with common probability $p=n^{-F}$. The reservoir including all chosen subsets has size $O(n^b)$ outside a probability $\exp(-\Omega(n^b))$, by Chernoff. At a first endpoint with $d\ge2$ incident labels let $Z$ count survivors. Harris's inequality for the decreasing events of nonsurvival gives
$$
 \mathbf E(Z-1)_+\ge dp-1+(1-p)^d\gg dp\min(1,dp).
$$
The final bound follows by summing $p[1-(1-p)^j]$ for $0\le j<d$. At least half the labels have degree $d\gg n^{\theta-A_1}$. Pair survivors disjointly at each first endpoint. Since $\lfloor Z/2\rfloor\ge(Z-1)_+/2$, the expected pair count is
$$
 \gg n^{\theta-F}\min(1,n^{\theta-F-A_1})\gg n^{A_2+\epsilon}
$$
for some $\epsilon>0$. We may truncate to polynomially many labels in advance, so such a count is attainable with the reservoir size bound. Each pair is now a graph edge between the two second endpoints, on $O(n^{A_2})$ vertices. Apply the graph fact for $s=\lceil n^b\rceil+|\text{reservoir}|$. Lifting each edge costs at most one additional first endpoint and gains one label. This proves the lemma.

## Upper bounds

For $\theta<1/3$, the classical bound $2\pi(\sqrt n)+1$ of Erdős–Straus suffices. Suppose first $1/3<\theta<1/2$. Fix sufficiently small $\epsilon>0$ and then $0<\eta\ll\epsilon$. Call primes above $n^{\theta-\eta}$ large, those above $\sqrt n$ huge. An integer contains at most two distinct large primes. If $\gg t$ integers have none, apply the lemma with $b=D(\theta)+\epsilon$. Indeed, for $r\ge3$ positions above $b$, the left side in (1) is at most
$$
 (1-1/r)\sum_{i=1}^r a_i-(r-2)b\le1-1/r-(r-2)b,
$$
since the largest two dominate the average. For fewer positions the maximum exponent bound supplies slack, also with padding.

For the other case, form a graph on all large primes. Two large primes give an ordinary edge, one gives a terminal (a half-edge on its unique vertex). The sum of ordinary edges and terminals minus vertices is at least $t/2$, taking fewer than $t/2$ integers with no large prime. The remaining primes on ordinary edges are all at most $n^q$, $q=1-2\theta+2\eta$. Every huge vertex has no huge neighbor.

First consider the total positive excess of the ordinary graph, summed componentwise. If at least $t/4$, repeatedly extract short bicycles until obtaining more than $n^q$ units. In applying the graph fact to positive-excess components one can bound the number of vertices by $O(\sqrt n+u)$ after pruning leaves, where $u$ is the remaining total positive excess. Indeed all remaining huge vertices have degree at least two and form an independent set, hence are at most half the edge count. Each extracted bicycle therefore costs $O(n^{1/2-\theta}\log n)$ edges if $u\gg t$. Retain the vertices and remove just one cycle edge of each bicycle. Then in reverse order each bicycle adds excess at least one if its intersection with the current union is a pseudoforest. Choose each bicycle minimal by inclusion so that every proper subgraph is a pseudoforest. Its deleted edge guarantees proper intersection. Deleting a single edge lowers total positive excess by at most one. Since $q<\theta$, this works. The resulting union pays for all $n^q$ smaller primes with total cost $n^{q+1/2-\theta+o(1)}$.

Otherwise each tree component with $h$ terminals contributes $h-1$, each non-tree component contributes $h$ in addition to its ordinary excess. We obtain $\gg t$ edge-disjoint objects, each either a path joining two terminals or a terminal joined to a cycle by a path, including the terminal edges. Pair terminals on a spanning tree from leaves upwards, passing at most one unpaired terminal up each edge. In a non-tree component having just one terminal use a path to a cycle. This obtains at least a third of the required contribution. Keep $\asymp t$ such objects. Their total lengths are $O(\sqrt n+t)$. The union is a forest plus at most one extra edge per component, and has at most twice the number of objects in leaves. Hence the number of huge vertices of degree at least two is at most half the number of ordinary edges, and other huge vertices number $O(t)$ including isolated terminal sites. This proves the claimed total length. Keep a positive proportion of lengths $O(n^{1/2-\theta})$.

Each object has exactly one more integer than large vertices and, apart from primes up to $n^q$, charges only a union of two terminal supports, each of product at most $n^{1-\theta+\eta}$. Apply the lemma to these unions with
$$
 b=(3-5\theta)/4+\epsilon.
$$
Here $q<b$. For $r\ge4$ positions above $b$ the left side in (1) is at most
$$
 2(1-\theta+\eta)(1-1/r)-(r-2)b.
$$
At $r=4$ this is strictly less than $\theta$, and it decreases thereafter since $b>2(1-\theta+\eta)/20$. For $r=3$ some two exponents have sum at most $1-\theta+\eta$, hence $a_2+a_3\le1-\theta+\eta$. Thus
$$
 (a_1+a_2)/2+a_3-b\le(\theta-\eta)/2+3(1-\theta+\eta)/4-b<\theta.
$$
Lifting the objects costs $O(n^{b+1/2-\theta}\log n)$ integers. The surplus remains $\gg n^b$ after paying for primes up to $n^q$. In the previous bicycle case take $2\lceil n^q\rceil$ units instead of merely more than $n^q$, retaining polynomial surplus as well.

For $1/2<\theta<1$ there are at least $t$ integers in excess of the number of distinct primes above $\sqrt n$ used. Keep integers without such a prime as individual labels. For each such prime pair its incident integers disjointly and keep each pair as a label supported on the remaining primes. This produces at least $t/2$ labels. Each product of supporting primes is at most $n$, and lifting a pair gains one integer at a cost of at most one additional prime. With $0<\eta<\theta-1/2$, the direct application of the lemma with $b=D(\theta)+\epsilon$ therefore works as before.

### Obtaining one prescribed number of primes

For the classical upper bound let $s=\pi(\sqrt n)$. Include these $s$ primes and $s+1$ more, giving priority to primes occurring at least twice, followed by those occurring once. If $s+1$ repeated primes above $\sqrt n$ were used this supports at least $2s+2$ integers, and otherwise every omitted prime costs at most one integer.

In the improved range fix $r=\lceil n^{B(\theta)+2\epsilon}\rceil$ with $B+2\epsilon<1/2$. The constructions supply a subfamily of $o(r)$ integers with surplus at least $2n^\delta$ for sufficiently small fixed $\delta>0$. Include all primes up to $n^\delta$. If at least $r$ primes above $n^{1-\delta}$ occur in the original set, we can pad to exactly $r$ primes, gaining at least one new supported integer per additional prime.

Otherwise the number of distinct primes above $\sqrt n$ occurring is $o(n/\log n)$. Hence the pairing argument of the preceding paragraph gives $\gg n/\log n$ disjoint labels. Apply that argument repeatedly with a fixed auxiliary exponent $\theta'$ sufficiently close to one and fixed $0<b'<B(\theta)/3$ satisfying $b'>D(\theta')$. Each step selects disjoint unused integers, at most $O(n^{b'}\log n)$, with surplus at least $n^{b'}$. Stop upon passing $r$ integers. This takes at least $r/O(n^{b'}\log n)$ steps, so the accumulated surplus dominates the overshoot, and the supporting primes can be padded arbitrarily to $r$. This proves the common-size upper bound.

## Lower bounds

For fixed $r\ge3$, take a pool of $N\asymp n^{1/r}/\log n$ primes below $n^{1/r}$, and on this pool choose $m=N+t$ distinct uniform random $r$-subsets. Use their products as integers and include all primes outside the pool. For $\theta>1/3$ we have $m\asymp n^\theta$. The probability of some $s$ pool vertices supporting at least $s+1$ products is at most
$$
 {N\choose s}{m\choose s+1}(s/N)^{r(s+1)}
 \le \left( C_r m s^{r-2}/N^{r-1} \right)^{s+1}.
$$
This uses sampling without replacement. Summing to $s\le n^{(1-1/r-\theta)/(r-2)-\epsilon}$ gives $o(1)$. The outside primes cannot improve the excess. This yields $D(\theta)$.

For the remaining lower bound let $1/3\le\theta<1/2$. Set $P=C n^\theta\log n$ with a large constant $C$. Use $N\asymp(n/P)^{1/2}/\log n$ pool primes below $(n/P)^{1/2}$, and choose $m=N+t$ random 4-subsets as above. We have $m\asymp n^\theta$. With positive probability no $s\le c(N^3/m)^{1/2}$ vertices support $s+1$ chosen sets, by summing the same geometric bound with small $c>0$.

Replace each chosen quadruple by a chain of integers. Split it into two pairs. The first integer is the product of the first pair and a new prime in $(P/2,P]$, the last is defined likewise from the second pair and another such prime. Join these two new primes by a path of prime products using $\asymp \sqrt n/(m\log n)$ internal vertices per chain drawn from primes in $(\sqrt n/2,\sqrt n]$. All added primes are private and distinct, possible by the prime number theorem. Every integer is at most $n$. Each chain contributes one more integer than private primes. Including every prime up to $n$ outside the pool and the private sets gives the required cardinality.

In a subfamily of positive excess minimal by inclusion, each used prime occurs at least twice, since otherwise deleting an incident integer preserves positive excess. Thus every chain used is used in full, and the number of complete chains exceeds the number of their pool vertices. The number of supporting primes required is consequently
$$
 \gg (N^3/m)^{1/2}\frac{\sqrt n}{m\log n}
 = n^{(5-9\theta)/4+o(1)}.
$$
For $\theta<1/3$ there is a constant-factor version. Instead take $P=c_1 n^{1/3}$, $N=c_2 n^{1/3}/\log n$ rounded down with $c_1$ sufficiently large and $c_2$ sufficiently small. Take $t=N$ and argue as above, now with $m=2N$, so the number of chains required is $\gg m$. This gives $f(k,n)\asymp\sqrt n/\log n$ for the entire range $1\le t\le c_2 n^{1/3}/\log n$.

Separately, [the near-full threshold](p16b-deletion-thresholds.md) gives the asymptotic deletion cost for each fixed allowed support size and a divergence criterion for $k=n-o(n)$.

At $A=\pi(n^{1/3})$ and $S=\pi(\sqrt n)$ the [threshold result](supporting/support/threshold.md) gives $f=o(S)$ precisely when $z=t/A\to\infty$. The [crossover argument](supporting/support/crossover.md) gives $f=S z^{-9/4+o(1)}$ for diverging $z\le n^{2/15}$.

The upper and lower bounds there differ by at most a constant times $\log z$. For $v=\log_n(t\log n)$ in $[7/15,1-\epsilon]$, the [remaining polynomial scales](supporting/support/later-scales.md) satisfy $n^{D(v)}/\log n\ll_\epsilon f\ll_\epsilon n^{D(v)}$.

## Prior work and what is new

*Source and known endpoints.* The definition, the case $k=\pi(n)+1$ (joint with Straus, (10)), the case $k\sim cn$ ((11), proved via (23) and (31)) and the invitation to study $\pi(x)+1<k=o(x)$ (p. 144, after (31)) are in [Erdős 1970](https://users.renyi.hu/~p_erdos/1970-20.pdf). The upper bound $2\pi(\sqrt n)+1$ and monotonicity in $k$ are also Erdős–Straus; together they give the upper half of the case $\theta\le1/3$. The alternating ordering of primes used in [the sharp supplement](supporting/support/sharp.md) is theirs (pp. 139–140).

*Ingredients.* The short-bicycle bound is a version of the irregular Moore bound of N. Alon, S. Hoory and N. Linial, *The Moore bound for irregular graphs*, Graphs Combin. 18 (2002), 53–57. The thinning lemma uses Harris's correlation inequality for decreasing events (T. E. Harris, 1960). The random $r$-subset lower bound is the standard first-moment count for small Hall obstructions in random uniform hypergraphs; compare the batch-code papers of [Balachandran and Bhattacharya](https://arxiv.org/abs/1206.1996) and [Bujtás and Tuza](https://arxiv.org/abs/1309.6506). Paths of semiprimes closed by singleton primes also appear in the forum exposition of part (i) (Sothanaphan, [post of 19 May 2026](https://www.erdosproblems.com/forum/thread/983)).

*Earlier estimates in the same range.* Woett's forum post of 8 October 2025 in [the problem thread](https://www.erdosproblems.com/forum/thread/983) asserts $f(k,n)=(4+o(1))\sqrt n/\log n$ for all $\pi(n)<k<(3/2+o(1))n/\log n$. That would give $B(\theta)=1/2$ for every $\theta<1$ and contradicts the upper bound proved here for $\theta>1/3$. Its modified family contains, for two consecutive edges $pq,qs$ of the Erdős–Straus polygon, the five integers $pq,qs,2p,2q,2s$ on the four primes $2,p,q,s$, so its lower bound fails. The note linked in Liam Price's forum post of 30 April 2026 (GPT-5.5 Pro, *A Sharp Hall Obstruction*) gives, as described in [the source notes](supporting/support/PRIORITY.md), lower bounds of order $\sqrt n/(t\log n)$, i.e. exponent $1/2-\theta$, which is weaker than $B(\theta)$ for $\theta>0$.

*Possible parallel work.* Search excerpts describe a working draft by M. Guillabert and C. Camelo dated 5 December 2026 (GitHub repository `max-otc/crx-erdos-983`, unreachable in December 2026). According to these excerpts it claims $f(\pi(n)+s,n)\sim2\pi(\sqrt n)$ if and only if $s=o(\pi(n^{1/3}))$, together with constant-factor bounds at $s=\pi(n^{1/3})$. That would cover the [small-excess equivalent](supporting/support/sharp.md) and part of the [threshold](supporting/support/threshold.md). The excerpts do not mention the polynomial exponent for $\theta>1/3$.

*What is new here.* The exponent $B(\theta)$ for $1/3<\theta\le1$ (both the $(5-9\theta)/4$ chain branch and the $D(\theta)$ hypergraph branch, with matching upper bounds from the thinning lemma), and the order $f\asymp\sqrt n/\log n$ throughout $1\le t\le c\,n^{1/3}/\log n$. No earlier determination of these was found.

## Reproducibility

The proof uses no computation, and none is bundled.
