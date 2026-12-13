# Star discrepancy of linear digital nets and sequences

We address [Larcher (2014), Open Problem 17](https://arxiv.org/abs/1407.2380), which asks for the exponent two in the discrepancy of every two-dimensional binary digital sequence, or the full bound at least for a class of such sequences. We address the **class alternative** by obtaining the full bound for digital $(t,d)$-sequences of fixed $t$ over a fixed finite field, allowing every fixed digital shift. For arbitrary linear generating matrices a power of $\log\log N$ is still lost. The proof uses linearity over the field. It makes no claim for unrestricted point sets or for digit maps depending on previous outputs. See the [comparison with earlier classes](supporting/netlower/sources.md).

**Theorem.** Fix a prime power $q$ and $s\ge3$. Let $P$ consist of $q^m$ digital points in $[0,1)^s$, counted with multiplicity, from arbitrary generating matrices over $\mathbb F_q$. Let $t$ be the least quality parameter of the first $m$ digits. Then
$$
 q^m D^*(P)\gg_{q,s}
 \max\left(q^t,\left(\frac{m}{(1+t)^2}\right)^{s-1}\right).
 \tag{1}
$$
In particular this is $\gg_{q,s}(m/(1+\log m)^2)^{s-1}$ uniformly over all matrices. Consequently every digital sequence in fixed dimension $d\ge2$ satisfies
$$
 ND_N^*\gg_{q,d}\left(\frac{\log N}{(\log\log N)^2}\right)^d
$$
for infinitely many $N$. With a bounded quality parameter the lower bound is $\gg_{q,d,t}(\log N)^d$, matching the classical upper bound. These results allow arbitrary fixed digital shifts.

Compare [Levin I](https://arxiv.org/abs/1505.06610), [Levin II](https://arxiv.org/abs/1505.04975) and [Pillichshammer (2019), §3.2](https://arxiv.org/abs/1904.10346) on separation and admissibility hypotheses. We also decompose boxes ending at a sample string by first differing digits. Our proof finds blocks where almost all positions can be independently prescribed, eliminates the remaining positions by conditional expectation, and detects a signed contribution by differencing across a critical volume. We need no separation hypothesis.

The [Lean formalization](../../formalization/KiwiLean/P15c.lean) proves the net and sequence bounds. In §4 it uses a finite Fourier projection. For $S_i(z)=\sum_{j=0}^{i-1}z^j$ and $|z|=1$, the identity $S_n=S_{n+i}-z^nS_i$ gives
$$
 h\max_{n\le h}|S_n|^2\le4\sum_{i<2h}|S_i|^2.
$$
Average over all $N$th roots of unity with $N$ large enough to separate the relevant sums. Orthogonality bounds the second moment of the maximum by $O(h)$. Bounding the other $s-2$ factors by $h$ gives the required $O(h^{s-1})$. See the [kernel estimate](../../formalization/KiwiLean/P15c/FourierKernel.lean) and [projection](../../formalization/KiwiLean/P15c/Fourier.lean).

## Setup

Index the points by $n\in\mathbb F_q^m$. Their first $m$ digits in coordinate $j$ are obtained by evaluating linear forms $c_{j,r}$ at $n$ and then using fixed bijections of $\mathbb F_q$ with $0,\ldots,q-1$, possibly different at each position. The parameter $t$ is the least integer in $[0,m]$ such that all forms from coordinate prefixes of lengths $a_1,\ldots,a_s$ with $|a|=\sum_j a_j\le m-t$ are linearly independent.

Write $D=q^m D^*(P)$. We work throughout with points truncated at $m$ digits and boxes whose endpoints are multiples of $q^{-m}$. Their unnormalized signed discrepancies (count minus $q^m$ times volume) are at most $O_s(D+1)$ in modulus. Indeed, inclusion-exclusion bounds the discrepancy on the original points by $2^sD$. A coordinate can change membership on truncation only if its full value equals a grid endpoint, even if a digit expansion ends in an infinite maximal tail. Any coordinate hyperplane contains at most $2D$ sample points by taking limits of thin slabs. We can absorb the one since $D\ge1/2$ by a one-coordinate jump.

For $t\ge1$ a dependent prefix family of total length $m-t+1$ gives an empty grid box with expected count $q^{t-1}$. Thus $D\gg_{q,s}q^t$. It suffices to prove the other bound for $t\le s\log_q m$ and $m$ sufficiently large.

## 1. Choosing blocks

Put $h=t+1$, $K=\lceil C_s h\rceil$ and $L=\lfloor m/(100 s^2 K)\rfloor$, with $C_s$ a sufficiently large constant. We choose a block $I_j$ of $L$ consecutive digit positions in each coordinate, with integer centers summing to $m+1$, so the $sL$ forms in these blocks have rank at least $sL-L/K$.

Indeed, start the first $s-1$ centers at $\lfloor m/s\rfloor$ and let the last make their sum $m+1$. For $i=1,\ldots,K$ move the first $s-2$ centers by $2iL$ and the $(s-1)$st by $-2(s-2)iL$, leaving the last center fixed. At center $c$ use positions $c-\lfloor L/2\rfloor,\ldots,c-\lfloor L/2\rfloor+L-1$. These stay within $1,\ldots,m$. In each of the first $s-1$ coordinates the different choices are disjoint, and the sum of their maximum positions over the first $s-1$ coordinates is at most
$$
 (s-1)m/s+2(s-2)KL+(s-1)L\le m-t
$$
for large $m$. Hence the spans $U_i$ of the first $s-1$ blocks for choice $i$ form a direct sum, with each of dimension $(s-1)L$. The last block spans a fixed space $W$ of dimension $L$. Since the $U_i\cap W$ also form a direct sum, some $i$ has $\dim(U_i\cap W)\le L/K$. Use its blocks.

## 2. Conditioning away the dependencies

Let $R$ be the space of linear relations among these $sL$ forms, of dimension at most $L/K$. Mark some positions by the following rule. Initially all are unmarked. In each of $s+1$ rounds take the coordinate functionals on $R$ at the still unmarked positions, select a basis of their span from among them, and mark the selected positions. In total at most $(s+1)L/K$ positions are marked.

Any relation nonzero at a finally unmarked position must be nonzero at some position selected **in every round**, so has at least $s+1$ marked positions in its support. In particular all unmarked forms are independent. Moreover, for uniform $n_0\in\mathbb F_q^m$, the joint distribution of any at most $s$ marked digits is independent of the entire unmarked digit vector. Indeed the spans of the corresponding marked and unmarked forms intersect trivially by the relation property. Independence follows from linearity and remains true under all the digit bijections.

## 3. First differences and a multilinear form

For $r\in\prod_j I_j$ let $C(r)$ count the inputs $v$ for which $c_{j,l}(v)=0$ for $l<r_j$ and $c_{j,r_j}(v)\ne0$ in every coordinate. Define
$$
 A(r)=C(r)-q^m(q-1)^s q^{-|r|}.
$$
This is the discrepancy for differing from any fixed net point for the first time at the prescribed position in each coordinate, since the input differences range over the whole space and digit bijections preserve equality.

For a reference input $n_0$ take in each coordinate the half-open interval from the truncation of $x_j(n_0)$ just before $I_j$ to the truncation at its end. Its points first differ from $x_j(n_0)$ at a position in $I_j$, with a smaller digit there. Thus the resulting box discrepancy is a sum over $r$ of functions of just the $s$ reference digits at $(j,r_j)$. To see this even for arbitrary digit bijections, write $n=n_0+v$. Earlier digit equality requires only vanishing of the earlier forms on $v$, and the digit comparison at $r_j$ uses only that reference digit and $c_{j,r_j}(v)$. The expected count for this summand is $q^{m-|r|}$ times the product of those reference digits.

Let $G_j$ be the unmarked positions in $I_j$. For arbitrary $S_j\subseteq G_j$ prescribe digit $q-1$ on $S_j$ and zero on $G_j\setminus S_j$. Take the conditional expectation of the box discrepancy given these prescriptions, which are always feasible. A tuple using only unmarked positions contributes $A(r)$ if all $r_j\in S_j$ and zero otherwise. Any tuple involving a marked position in coordinate $j$ contributes a function independent of the choice of $S_j$, by §2. Take the mixed difference in all $s$ arguments between $S_j$ and the empty set. All such latter terms disappear. Each conditional mean is bounded by $O_s(D)$, so
$$
 \left|\sum_{r\in\prod S_j} A(r)\right|\ll_s D. \tag{2}
$$
For functions $z_j:G_j\to\mathbb C$ of modulus at most one this implies
$$
 \left|\sum_{r\in\prod G_j} A(r)\prod_j z_j(r_j)\right|\ll_s D. \tag{3}
$$
Indeed, express the positive and negative real and imaginary parts as integrals of indicators.

## 4. A fixed-sign contribution

For prefix lengths $a=(a_1,\ldots,a_s)$ write
$$
 F(a)=\#\{v:c_{j,l}(v)=0\text{ for all }j,\ 1\le l\le a_j\}
       -q^{m-|a|}.
$$
This vanishes when $|a|\le m-t$, and is at least $1-1/q$ when $|a|=m+1$ since $v=0$ qualifies. Let $J_j$ consist of the positions $a_j$ in the middle half of $I_j$ for which $a_j-h+1,\ldots,a_j$ are all unmarked. There are $\gg_s L^{s-1}$ tuples in $\prod_j J_j$ with $|a|=m+1$. Indeed before exclusions we may place the first $s-1$ positions within $L/(10s)$ of their centers and determine the last. Each marked digit removes at most $hL^{s-2}$ tuples, hence all exclusions cost at most $(s+1)h L^{s-1}/K$, sufficiently small by choice of $C_s$. Here $L\gg h$ for all sufficiently large $m$ under our assumption on $t$.

For each such $a$ inclusion-exclusion gives
$$
 \sum_{u\in\{0,\ldots,h-1\}^s} A(a-u)
 =\sum_{E\subseteq\{1,\ldots,s\}}(-1)^{|E|}
 F(a-h\mathbf1+h\mathbf1_E)=(-1)^s F(a).
$$
Indeed the left side counts, with its expected count subtracted, inputs vanishing in all the shorter prefixes but failing each longer prefix. Every corner except $a$ has total at most $m-t$.

Sum over these $a$. The absolute value of the result is at least $c_s L^{s-1}$ by the common sign. To bound it above apply (3) with rescaled functions
$$
 z_j(r,\theta)=\sum_{u=0}^{h-1}\mathbf1_{J_j}(r+u)\exp(2\pi i\theta(r+u))
$$
and integrate the product against $\exp(-2\pi i\theta(m+1))\,d\theta$ on $[0,1]$ to impose the sum constraint. Each $J_j$ is the middle interval with a union of intervals of length $h$ removed, one per marked digit. Thus in any interval of length $h$ it is an interval or empty, since no entire gap can separate two surviving positions there. The geometric sum yields $|z_j|\ll\min(h,1/\|\theta\|)$, where $\|\theta\|$ denotes distance to the nearest integer. Hence
$$
 L^{s-1}\ll_s D\int_0^1\min(h,1/\|\theta\|)^s\,d\theta\ll_s D h^{s-1}.
$$
Since $L\asymp_s m/h$, this proves (1).

## 5. Sequences

For $0\le n<q^m$ adjoin $n/q^m$ to the first $m$ digits of each of the $d$ sequence coordinates. This is a digital net with $s=d+1$, using the high input digit forms for the last coordinate. In the $(t,d)$-sequence case its parameter is at most $t$, by applying the sequence condition on the smaller leading matrices after deleting those high input digits. A grid star box in this net selects an initial segment of the sequence, with the expected count changing by at most one on rounding its last endpoint to the grid. The spatial truncation comparison of the setup holds for each prefix, with its own discrepancy bound. For truncated points the supremum over arbitrary endpoints is also bounded by the supremum over grid endpoints plus $s$ in unnormalized units, by rounding upward. We obtain
$$
 \max_{N\le q^m} ND_N^*\gg_{q,d}(m/(1+\log m)^2)^d
$$
and $\gg_{q,d,t}m^d$ in the fixed-parameter case. This gives the asserted infinitely many prefixes.

See [sources and scope](supporting/netlower/sources.md). The digit maps here are fixed separately at each position. The argument for conditioning on reference digits depends on linear forms and does not cover splits chosen adaptively from previous digits.
