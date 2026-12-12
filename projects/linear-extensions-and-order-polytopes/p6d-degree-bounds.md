# Sharp upper and lower bounds for linear extensions from degrees

[McDiarmid, Penman and Iliopoulos, §7, p. 18](https://arxiv.org/pdf/1603.02901#page=18) ask for extremal numbers of linear extensions under a constraint on the number of comparable pairs. We propose proofs of Conjectures 12(b), 13(a) and 13(b). The balanced construction in §3 has comparability density $1-1/k$, while Conjecture 12(a) uses $1/k$. We prove its formula at the construction's density, and show that the printed statement is false for every $k>2$.

The [entropy argument](p6a-extremal-rates.md) determines the two limiting rates at every fixed interior density. This file gives a separate finite proof, with a different function $h$. The optional [exact check](supporting/extensions/check.py) tests (1) and both equality descriptions through seven elements. See the [historical statements](supporting/extensions/PRIOR.md).

Let $P$ be a poset on $n$ elements. Write $e(P)$ for its number of linear extensions and $m(P)$ for its number of comparable unordered pairs. Let $q_i$ be one plus the number of elements comparable to $i$, and $r_i=n+1-q_i$ one plus the number incomparable to it. Put $h(a)=\log(a!)/a$ for positive integers $a$.

**Degree bounds.** We have
$$
 n!\exp\Big(-\sum_i h(q_i)\Big)\ \le\ e(P)\ \le\ \exp\Big(\sum_i h(r_i)\Big).               \tag{1}
$$
Disjoint unions of chains attain the lower bound. Ordered layers of antichains attain the upper bound.

## Lower bound

For $a\ge2$ write $g(a)=h(a)-h(a-1)$. Two facts we need are that $g(a)$ is strictly decreasing and $g(a)-1/a$ is increasing. Indeed
$$
 g(a)=\frac{\sum_{j=1}^{a-1} j\log(1+1/j)}{a(a-1)} .
$$
The summands increase from $\log2$ toward $1$. Thus $a g(a)$ is increasing below one, giving the second fact. For the first, the new summand at $a$ is less than one while twice the average of the preceding ones is at least $2\log2>1$. Cross multiplying gives $g(a+1)<g(a)$.

Induct on $n$, starting at the empty poset. Write $I$ for the minimal elements. An extension starts at some $i\in I$. Deleting $i$ reduces $q_j$ by one for exactly the strict successors $j>_P i$. The induction hypothesis and summation over first elements reduce the lower bound to
$$
 \sum_{i\in I}\exp\Big(h(q_i)+\sum_{j>_P i}g(q_j)\Big)\ge n.                               \tag{2}
$$
For each nonminimal $j$ put
$$
 Q_j=\sum_{i\in I:\ i<_P j} q_i .
$$
Crucially $Q_j\ge q_j$. The principal upper sets of these minimal elements together cover $j$ and everything comparable to $j$. For any predecessor of $j$, start at a minimal element below or equal to that predecessor. For $j$ itself and its successors, any minimal element below $j$ works.

If $i\in I$ and $j>_P i$, then $Q_j\ge q_i\ge2$, and the two monotonicity facts give
$$
 g(q_j)-g(q_i)\ge g(Q_j)-g(q_i)\ge 1/Q_j-1/q_i .
$$
Since $h(a)+(a-1)g(a)=\log a$ for $a\ge2$ and $i$ has exactly $q_i-1$ successors, its summand in (2) is at least
$$
 q_i\left(1+\sum_{j>_P i}(g(q_j)-g(q_i))\right)
 \ge 1+\sum_{j>_P i}\frac{q_i}{Q_j},
$$
using $e^x\ge1+x$. For isolated $i$ the same conclusion is immediate. The fractions for each nonminimal $j$ sum to one, proving (2).

## Upper bound

The allowed rank interval of element $i$ in any extension has size $r_i$. Its first possible rank is one plus the number of predecessors, and its last is $n$ minus the number of successors. Every extension is a distinct permutation choosing one allowed rank per row. Brégman's permanent inequality gives the upper bound in (1).

For completeness, in a zero-one matrix with row sums $s_i\ge1$ and positive permanent, choose an allowed permutation uniformly. Expose its columns row by row in an independent random order. The entropy chain rule bounds the log permanent by the sum of expected logs of the numbers of allowed columns remaining when each row is exposed. For each fixed permutation this number for row $i$ is uniform on $1,\ldots,s_i$, by its relative position among the rows occupying its allowed columns. This gives the bound $\exp(\sum h(s_i))$. It also bounds the permanent for a matrix with entries in $[0,1]$ if $s_i$ are the ceilings of the row sums. With other rows fixed, replacing a row by ones in the $s_i$ largest cofactor positions and zeros elsewhere cannot decrease the permanent by linearity and nonnegativity. Do this for all rows first.

## The exact extremizers in Conjectures 12(b) and 13(b)

For $1\le k\le n$, split $n$ into positive integers $n_1,\ldots,n_k$ differing by at most one. Let $A$ be $k$ successive antichain layers of those sizes with all comparisons across layers, and $C$ be the disjoint union of chains of those sizes. Then
$$
 \begin{array}{ll}
 m(P)\ge m(A) &\Longrightarrow e(P)\le e(A)=\prod_{j=1}^k n_j!,\\
 m(P)\le m(C) &\Longrightarrow e(P)\ge e(C)=n!/\prod_{j=1}^k n_j!.
 \end{array}                                                                  \tag{3}
$$
Indeed $\sum_i r_i=n^2-2m(P)$ and $\sum_i q_i=n+2m(P)$. In the respective cases these sums are at most $\sum_j n_j^2$. The piecewise linear interpolation of $h$ is increasing and concave by the properties of $g$. Among $n$ positive integer arguments of sum at most $\sum_j n_j^2$, the maximum sum of $h$ is attained by taking each $n_j$ exactly $n_j$ times, since those arguments differ by at most one. Substitute in (1).

## Equality

The examples in (3) are unique up to relabeling and permuting the order of the balanced layers or chains. Indeed the balancing step requires all the integer arguments of $h$ to differ by at most one by strict concavity and to have full allowed sum by strict increase. It remains to characterize equality in (1).

In the lower bound, equality requires $Q_j=q_i=q_j$ for every minimal element $i$ and strict successor $j$. Otherwise strict decrease of $g$ or strict increase of $g(a)-1/a$ makes (2) strict. Thus every nonminimal element lies above exactly one minimal element. Different principal upper sets of minima have no comparisons between them, and within each, the equality of all $q$'s to its size forces a chain.

In the upper bound, equality in the entropy proof implies that the row intervals are identical or disjoint. To see this, fix any allowed permutation $\pi$. If row $i$ admits column $\pi(j)$ then row $j$ must admit column $\pi(i)$. Otherwise expose all other rows as in $\pi$, then $i$, then $j$. This event has positive probability and the entropy bound at $i$ is strict since one of its two remaining choices cannot be completed. Thus the relation $i\sim j$ meaning that row $i$ admits $\pi(j)$ is symmetric. It is also transitive. If $i\sim j\sim k$ for distinct rows, interchange the images of $i,j$, which gives another allowed permutation. Row $j$ still admits $\pi(k)$, so symmetry for that new permutation forces row $k$ to admit $\pi(i)$. This proves the assertion. All allowed permutations must be extensions by equality in the first counting step, so each equivalence class is an antichain. Distinct classes occupy disjoint rank intervals and are totally ordered relative to one another, since incomparable elements can occur in either order in extensions. Hence the poset consists of successive antichain layers.

## The limiting assertions

In the notation of the paper write $f^+(n,\delta)$ for the maximum of $e(P)$ with $m(P)\ge\delta\binom n2$ and $f^-(n,\delta)$ for the minimum with $m(P)\le\delta\binom n2$. For fixed $0<\delta<1$, applying concavity in (1) and Stirling's formula gives
$$
 \limsup_n (f^+(n,\delta)/n!)^{1/n}\le1-\delta,
 \qquad \liminf_n f^-(n,\delta)^{1/n}\ge 1/\delta.
$$
The balanced examples have $m(C)\le\binom n2/k$ and $m(A)\ge(1-1/k)\binom n2$ since any vertex of $C$ has at most $\lceil n/k\rceil-1\le(n-1)/k$ neighbors. Thus for each fixed $k\ge2$,
$$
 \lim_n(f^+(n,1-1/k)/n!)^{1/n}=1/k,\qquad
 \lim_n f^-(n,1/k)^{1/n}=k,                                                \tag{4}
$$
using the values in (3). The second is Conjecture 13(a), and the first is Conjecture 12(a) with the density from §3, equation (8), of the same paper.

We finish by showing **strict** inequality for the upper limit whenever $0<\delta<1/2$. This includes every printed parameter $\delta=1/k$ with $k>2$. Put $p=1-\delta>1/2$. If equality held along a subsequence of posets, then all but $o(n)$ of their $r_i/n$ would be arbitrarily close to $p$. Indeed $\sum_i r_i/n^2\le p+O(1/n)$ and Stirling gives
$$
 h(a)\le \log(a+C\log(n+1))-1\qquad(1\le a\le n)
$$
for an absolute $C$. Thus (1) forces the average log of $(r_i+C\log(n+1))/n$ to tend to $\log p$. The average squared difference from $p$ tends to zero by the quadratic deficit from the tangent line to the logarithm on $(0,2]$.

Fix $0<\gamma<2p-1$. A central band of $\lfloor\gamma n\rfloor$ consecutive columns is wholly contained in every rank interval of size $(p+o(1))n$. Start with the matrix of allowed ranks and multiply those columns by $1-\epsilon$, with $0<\epsilon<1$ fixed and small. The ceiling row sums in all but $o(n)$ rows are now $(p-\epsilon\gamma+o(1))n$. Use the weighted permanent bound proved above, bounding the other row sums by $n$, and undo the column scaling. It gives
$$
 \limsup \frac1n\log(e(P)/n!)\le
 \log(p-\epsilon\gamma)-\gamma\log(1-\epsilon)
$$
along this subsequence. At zero the right hand side is $\log p$ and its derivative is $\gamma(1-1/p)<0$, a contradiction. This proves strictness. $\square$

## Supplement. Strictness outside reciprocal densities

For each fixed $0<\delta<1$ we have
$$
 \begin{split}
 \limsup_n (f^+(n,\delta)/n!)^{1/n}&<1-\delta &&\text{if }1/(1-\delta)\notin\mathbb Z,\\
 \liminf_n f^-(n,\delta)^{1/n}&>1/\delta &&\text{if }1/\delta\notin\mathbb Z.
 \end{split}
$$

For the first statement put $p=1-\delta$ as before. If equality were approached, then all but $o(n)$ rows have interval lengths $(p+o(1))n$. Choose
$$
 F(x)=\cos(2\pi x/p+\theta)
$$
with phase such that $\int_0^1 F>0$. This is possible since $1/p$ is nonintegral. Every interval of length $p$ has integral zero. Multiply column $j$ by $(1+\epsilon F(j/n))/(1+\epsilon)$ with small fixed $\epsilon>0$. Uniform Riemann sum approximation shows that all but $o(n)$ row sums are $(p+o(1))n/(1+\epsilon)$. Apply the weighted permanent bound as before. Undoing the column factors gives
$$
 \limsup \frac1n\log(e(P)/n!)\le
 \log p-\int_0^1\log(1+\epsilon F(x))\,dx
$$
along this subsequence. The integral is positive for sufficiently small $\epsilon$, a contradiction.

For the second, suppose some posets satisfy $m(P)\le\delta\binom n2$ and $e(P)^{1/n}\to1/\delta$. By the same strict concavity argument applied to the lower bound in (1), $q_i/n$ converges in probability to $\delta$ for a uniform vertex $i$. Delete $o(n)$ exceptional elements so that in the remaining induced poset $P'$ every $q_i=(\delta+o(1))n$ uniformly. We have $e(P)\ge e(P')$ since any extension of an induced subposet extends to the original poset. For example, each new element can be inserted just after its last predecessor among the elements already placed, or first if it has no such predecessor.

Write $B(R)=|R|!\exp(-\sum_{i\in R}h(q_i(R)))$ for the lower bound in (1). Thus $B(P')=\delta^{-n}\exp(o(n))$. We show that the induction in (2) gains a constant factor at each of its first $\lfloor\eta n\rfloor$ steps for a sufficiently small fixed $\eta>0$. After any sequence of at most this many minimal-element deletions, the current poset $R$ has size $N\ge(1-\eta-o(1))n$, and all current $q_i$ lie between $(\delta-\eta-o(1))n$ and $(\delta+o(1))n$. Hence there are at least $K=\lceil1/\delta\rceil$ minimal elements, since their upper sets cover $R$ and $(K-1)\delta<1$.

Each exponential summand on the left of (2) for $R$ is at least
$$
 (\delta-\eta-o(1))n\exp(-\eta/\delta-o(1)).
$$
Indeed $h(q_i)=\log q_i-1+o(1)$ and $a g(a)\to1$. There are $q_i-1$ successors of the minimal element $i$, and each contributes at least $(1-o(1))/(\delta n)$ to the exponent. As $K\delta>1$, choose $\eta$ small so that the sum is at least $(1+c)N$ for some fixed $c>0$ at every such step. Equivalently $\sum_{i\in\min R} B(R\setminus\{i\})\ge(1+c)B(R)$. Iterating the recursion for extensions down to depth $\lfloor\eta n\rfloor$ and using (1) at the leaves gives
$$
 e(P)\ge e(P')\ge (1+c)^{\lfloor\eta n\rfloor}B(P'),
$$
contradicting the assumed limit. $\square$
