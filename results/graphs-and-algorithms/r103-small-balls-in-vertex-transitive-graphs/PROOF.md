# Vertex-transitive graphs with small balls and no large anticomplete pair

[Marcin Pilipczuk’s question at Barbados 2018](https://web.math.princeton.edu/~pds/barbados18/openproblems2018.html) asks for $\epsilon$-nice graphs with $\epsilon$-small balls for arbitrarily small $\epsilon$, preferably explicit and vertex-transitive. Here $\epsilon$-nice excludes an induced perfect graph of order at least $n^\epsilon$ and two disjoint anticomplete sets each of size at least $\epsilon n$. Small balls require $|B(v,1/\epsilon)|\le\epsilon n$ for every vertex. The question also suggests a profile using iterated logarithms.

**Theorem.** Write $L_r=\log_2^{(r)} n$ and let $n=2^m$. For any positive integer horizon $h=h(m)$ with $L_h\to\infty$, there are Cayley graphs on $\mathbb F_2^m$ such that

* every induced perfect subgraph has order $n^{o(1)}$,
* disjoint anticomplete sets have smaller size $o(n)$,
* uniformly for $1\le r\le h$ and every vertex $v$,
$$
                     |B(v,r)|=(1+o(1))n/L_r.
$$

Adjacency is computable deterministically in time polynomial in $m$ given $m,h$ and the two vertex labels. We first prove the profile up to absolute constant factors on a smaller base graph, then sharpen it in the final section. Taking a computable $h\to\infty$ sufficiently slowly gives one sequence satisfying the question for every fixed $\epsilon>0$ eventually. For instance, take the largest $h$ with $\ell_h\ge h$ where $\ell_1=m$ and $\ell_{i+1}=\lfloor\log_2\ell_i\rfloor$.

The horizon restriction is sharp. If $L_h\ge1$ stays bounded along a subsequence and the profile has uniform positive constants, the condition on anticomplete pairs fails even without transitivity. Indeed, $h$ tends to infinity on this subsequence. Choose a large fixed $k$ so that $L_{h-k+1}$ exceeds twice the profile upper constant, by iterating the exponential from $1$. Meanwhile $L_{h-k}$ stays bounded above by another constant. Thus a ball of radius $h-k$ and the complement of the concentric ball of radius $h-k+1$ form an anticomplete pair of linear sizes.

## Choosing the metric

Use $h$ blocks of independent bits, of dimensions $D_i$ to be chosen. Two distinct strings are adjacent if their Hamming distance in every block $i$ is at most
$$
                       b_i=\left\lfloor D_i/(2i+1)\right\rfloor .
$$
This defines a Cayley graph. A ball of radius $r$ permits up to $rb_i$ coordinate changes in every block, because all blocks can be changed in parallel. Its fraction of the vertices is therefore
$$
 2^{-\sum_i F_i(r,D_i)},\qquad
 F_i(r,D)=-\log_2\Pr\left(\mathrm{Bin}(D,1/2)\le r\lfloor D/(2i+1)\rfloor\right).
$$

For absolute constants $c,C>0$ and $D\ge10^4 i^2$ we have
$$
 \begin{split}
 F_i(i,D)&\ge cD/i^2,\\
 F_i(r,D)&\le C(i-r+1)^2D/i^2 \quad(1\le r\le i),\\
 F_i(r,D)&\le C\exp(-cD/i^2)\quad(r>i).
 \end{split}                                                     \tag{1}
$$
The first and third follow from the binomial Hoeffding bounds. At $r=i$ the threshold fraction is at most $1/2-1/(6i)$, and at $i+1$ at least $1/2+1/(8i)$, including rounding.

For the second bound, $r<i/2$ follows by counting the zero vector. Otherwise let $u=r\lfloor D/(2i+1)\rfloor/D$ and $p=u-D^{-1/2}$. Then $1/10\le p<1/2$ and $1/2-p=O((i-r+1)/i)$. Under $D$ independent Bernoulli trials of parameter $p$, the event of a sum $s$ within $\sqrt D$ of its mean has probability at least $3/4$ and lies below or at the threshold. On this event the log likelihood ratio of parameter $p$ to parameter $1/2$ is
$$
 D[p\log(2p)+(1-p)\log(2(1-p))]+(s-Dp)\log(p/(1-p))
 =O(D(1/2-p)^2+\sqrt D(1/2-p))
$$
by Taylor's theorem on $[1/10,1/2]$. This proves (1).

## Tuning the radii

Use the integers $\ell_i$ in the theorem. Uniformly through $h+1$ we have $0\le L_i-\ell_i\le2$ for large $m$ by induction, since the base-two logarithm has derivative below $1/2$ on the relevant range. In particular $\ell_{h+1}\to\infty$. Also $\ell_i\ge2^{\ell_{i+1}}$, so these quantities decrease at least geometrically for large $m$.

Choose $D_i$ in descending order of $i$, as the first integer $D\ge10^4i^2$ with
$$
                  F_i(i,D)+\sum_{j>i} F_j(i,D_j)\ge\ell_{i+1}.       \tag{2}
$$
The first part of (1) ensures $D_i\le C_1 i^2\ell_{i+1}$. Thus for $i<h$ the preexisting sum in (2) is at most
$$
 C C_1\sum_{j>i}(j-i+1)^2\ell_{j+1}
    =O(\ell_{i+2})=o(\ell_{i+1})
$$
uniformly, and for $i=h$ it vanishes. The starting dimension is insufficient by (1) for large $m$. The second part of (1) then gives the matching lower bound $D_i\ge c_1 i^2\ell_{i+1}$. Increasing $D$ by one raises $F_i(i,D)$ by at most one, since adding a zero bit preserves admissibility. Hence the left side in (2) is less than $\ell_{i+1}+1$ at the chosen dimension.

For radius $r=i$ the previously uncounted blocks $j<i$ contribute at most $C\sum_{j<i}\exp(-cc_1\ell_{j+1})=o(1)$ by geometric decrease. This proves the claimed profile for the block graph, as $2^{\ell_{i+1}}=\Theta(L_i)$. Its total dimension is
$$
                 D_* = \sum_i D_i=O(\ell_2)=O(\log m).
$$
All tests in (2) compare products of dyadic rational binomial sums against a power of two, so no numerical precision assumption is needed.

## Anticomplete pairs

On the strings use the metric $d(x,y)=\max_i d_H(x_i,y_i)/b_i$. For a nonempty set $A$, the distance $f(x)=d(x,A)$ changes by at most $1/b_i$ on altering a bit in block $i$. The sum of squared bounded differences is
$$
 Q=\sum_i D_i/b_i^2=O\left(\sum_i 1/\ell_{i+1}\right)=o(1).
$$
For disjoint anticomplete sets $A,B$, we have $f=0$ on $A$ and $f>1$ on $B$. According as the mean of $f$ is at least $1/2$ or less, the lower or upper tail in McDiarmid's inequality bounds the fraction of $A$ or of $B$ by $\exp(-1/(2Q))$. Thus the smaller fraction tends to zero.

## Enlarging the graph

For the remaining $m-D_*$ bits we need an explicit Cayley graph with clique and independence numbers at most $2^{o(m)}$. Here is an elementary construction. Set $w=\lfloor\log_2\log_2 m\rfloor$. On $\mathbb F_2^w$, include each nonzero difference independently with probability $1/2$. For any $k=4w$ vertices with distinct unordered pair differences, the chance of a clique or an independent set is $2^{1-\binom k2}$. There are at most $2^{wk}$ ordered choices, so some difference set precludes both for large $w$. Every set of size greater than $k+k^3$ contains $k$ such vertices greedily. After $j$ choices avoid these vertices and elements of the form $x+y+z$ among them, to prevent any repeated difference. Find a suitable graph by enumerating all difference sets and all vertex subsets, checking for a homogeneous set larger than $k+k^3$. This costs $4^{2^w}\operatorname{poly}(m)=\operatorname{poly}(m)$.

Take the lexicographic product of copies on successive groups of $w$ bits, with the remaining fewer than $w$ bits forming an empty graph as final factor. Here adjacency of distinct strings is decided by the first differing factor. These products are Cayley graphs, and both clique and independence numbers multiply by projection to the first factor and inspection of its fibers. Thus in this graph $H$ both numbers are at most $(k+k^3)^{m/w}2^w=2^{o(m)}$.

Finally take the lexicographic product of the block graph with $H$. This is a Cayley graph on $m$ bits and the two numbers grow by at most $2^{D_*}$. Any induced perfect graph can be colored with at most the ambient clique number of colors and each color class is independent, proving the perfect-subgraph bound.

If both sides of an anticomplete pair had positive limiting fractions along a subsequence, so would their projections onto the block graph. Select disjoint subsets of these projections of at least half the smaller cardinality rounded down. They are anticomplete, a contradiction since $D_*\to\infty$. The fraction of a radius-$r$ ball in the product differs from the block fraction by at most $2^{-D_*}$, as only the fiber of the center can differ. This is negligible even compared with $1/L_1$, since $D_1\ge10^4$ and, more precisely, $F_1(1,D_1)\ge\ell_2-o(\ell_2)$ while $F_1(1,D_1)\le D_1-\lfloor D_1/3\rfloor$ by allowing arbitrary bits in that many positions. This proves all assertions.

## Relative error tending to zero

In fact the constants in the profile can be sharpened to a uniform asymptotic equivalent
$$
          |B(v,r)|=(1+o(1)) n/L_r\qquad (1\le r\le h).
$$
Here is a replacement for the dimension and threshold selection. All other properties of the theorem still hold.

Take $D_i=i^2\ell_{i+1}^2$. The total dimension is $O((\log m)^2)$ by geometric decrease. Starting from the largest $i$, increase $b_i$ from $\lfloor D_i/(2i+1)\rfloor$ to the first integer for which the block fraction through the already chosen blocks satisfies
$$
 \prod_{j=i}^h \Pr\left(\mathrm{Bin}(D_j,1/2)\le i b_j\right)
    \ge 1/\ell_i .
$$
This test uses exact rational arithmetic. The sum of the negative binary logarithms for the factors $j>i$ is at most
$$
 C\sum_{j>i}(j-i+1)^2\ell_{j+1}^2=O(\ell_{i+2}^2)=o(\ell_{i+1})
$$
when $i<h$, by (1) at the initial thresholds and monotonicity. For $i=h$ that sum is empty. The initial $i$th factor costs at least $c\ell_{i+1}^2$ in negative binary logarithm, so the test initially fails. At $b_i=\lceil D_i/(2i)\rceil$ that cost is at most one by symmetry, so the test succeeds.

The overshoot has relative size $o(1)$ uniformly. To see this put $D=D_i$, $M=\ell_{i+1}$ and $t=i b_i$ at the first successful threshold, so $D=i^2M^2$. Since the binomial tail through $t$ is at least $1/\ell_i\ge 2^{-M-1}$, Hoeffding gives
$$
              D/2-O(\sqrt{DM})\le t\le D/2+i .
$$
All binomial masses from $t-\lfloor iM^{1/4}\rfloor$ to $t$ differ by ratios $1+o(1)$ uniformly. Indeed the consecutive ratios $s/(D-s+1)$ there differ from one by $O(1/(i\sqrt M))$, and there are at most $iM^{1/4}$ steps. The newest $i$ summands therefore contribute only $O(M^{-1/4})$ of the tail through $t$. The previous threshold failed, which proves the relative overshoot claim.

The factors from $j<i$ have product $1-o(1)$ by the last bound of (1). We have $\ell_i/L_i=1+o(1)$ uniformly. The proof of the anticomplete-pair bound still applies since $Q=O(\sum_i\ell_{i+1}^{-2})=o(1)$. The lexicographic enlargement changes the fraction by at most $2^{-D_*}\le2^{-\ell_2^2}=o(1/L_1)$. This proves the strengthening with the same deterministic polynomial-time adjacency bound.
