# A limit on sequential entropy arguments for union-closed sets

Write $h$ for binary entropy in bits and put
$$
          c_0=1-\max_{0\le b\le1}(1-b)h(b).
$$
Numerically $c_0\approx0.38305136$. In particular $c_0<0.383052$, already by substituting $b=593/2000$. For a direct numerical check one can use $\log z=2\sum_{j\ge0} t^{2j+1}/(2j+1)$ with $t=(z-1)/(z+1)$, truncating after 40 terms and bounding the tail by a geometric series for $z=b,1-b,2$.

Let $X$ be uniform on a family of binary strings. Sample two copies $X,Y$ by successively revealing the same coordinates of both. At each step, conditional on the full past and choice of next coordinates, the two marginal laws for the new bits must be the one-copy laws given the respective revealed bits. The joint law and next choice may depend arbitrarily on the past, with fresh randomization allowed. For a fixed order this is a bicausal coupling. Each coordinate is inspected once.

**Theorem.** Fix $0<\epsilon<1$. For any prescribed list of at most $(1-\epsilon)\log_2\log_2 n$ coordinate orders, there are families in dimension $n$ with

* every frequency $c_0+o(1)$ and every pair of columns differing on more than one third of the rows,
* $H(X)=(h(b)^2+o(1))n$, where $b$ maximizes $(1-b)h(b)$,
* uniformly for the sequential couplings above that inspect one bit at a time and finish in a listed order,
$$
                        H(X\lor Y)\le H(X)+o(n).
$$

Even the order may be chosen adaptively subject to the list constraint. For one order and its reversal the building block below also permits arbitrary reordering and joint sampling of batches of growing size within successive blocks. The diagonal coupling gives equality in the leading term.

[Gilmer](https://arxiv.org/abs/2211.09055) and [Liu, §II](https://arxiv.org/abs/2306.08824v1) give the background. For a union-closed family, $H(X\lor Y)\le H(X)$ for any coupling. A uniform multiplicative gain on **all** inputs with frequencies below a threshold would therefore give a frequency theorem. The construction rules out this general strategy above $c_0$ for the protocols specified, even using the full entropy of the union. These examples are not union-closed. The result leaves open smaller positive gains, optimizing over all orders for each family, unrestricted couplings, and arguments using union-closure as an input hypothesis. See the [literature notes](PRIOR.md).

## 1. A family that can be read from either end

Write $a=h(b)$. The maximizer is unique with $.296<b<.297$, by differentiating on $(0,1/2)$, where the second derivative of $(1-b)h(b)$ is strictly negative. The objective decreases on $(1/2,1)$. Take $m\to\infty$ and put
$$
  k=\lfloor am\rfloor,\quad q=\lfloor m^{1/6}\rfloor,\quad
  L=\lfloor m^{2/3}\rfloor,\quad N=m^4 .
$$
We will allow either direction through $N+2$ consecutive blocks of length $m$. Within a block one can inspect arbitrary adaptively chosen batches of at most $q$ still uninspected positions. Finish each block before proceeding to the next.

Choose a $d\times k$ binary matrix $D$ with $d=O(q\log m)$ such that every set of at most $q$ columns is linearly independent over $\mathbb F_2$. A random matrix works since each fixed nonempty subset sums to zero with probability $2^{-d}$ and there are at most $(k+1)^q$ subsets to test. Append an all-ones row and include it in the row count $d$, so the total weight is recorded as well. The record of a data block $z\in\{0,1\}^k$ is $Dz$ over the integers. Thus a change on any nonempty batch of at most $q$ data positions changes some count.

Fix a prime $m<p<2m$ and put $V=(\mathbb F_p^d)^L$, so $\log |V|=O(m^{5/6}\log^2m)=o(m)$. Take a uniform string of $kN$ bits with $\lfloor bkN\rfloor$ ones and split it into $N$ data blocks $z_i$. Independently take $S_0,S_1$ uniform independent in $V$. For $1\le i\le N$ update by
$$
        S_{i+1}-2S_i+S_{i-1}=\iota_{i\bmod L}(Dz_i),
$$
where $\iota_j$ inserts the record in slot $j$, reducing modulo $p$. Each adjacent state pair is uniform and independent of the entire data string, since for fixed data the updates of pairs are bijective.

The initial block encodes $(S_0,S_1)$ injectively and the final block encodes $(S_N,S_{N+1})$ injectively. At each intermediate block $i$, a mask indexed by $(i,S_i)$ selects $k$ active positions, filled by $z_i$ in increasing position order. All other positions are set to one. The state and mask of the next data block are computable from either end using the completed blocks. The word is uniform on its image by injectivity. Its entropy is
$$
             2\log_2 |V|+\log_2\binom{kN}{\lfloor bkN\rfloor}
                         =Nk h(b)+o(Nm).
$$

## 2. Choosing the tables

Choose independent Bernoulli($c_0$) bits for every codeword in the two end tables, and an independent uniform $k$-subset for every mask. With high probability the codes are injective by a union bound over $\exp(o(m))$ pairs. At each data block two distinct states have masks intersecting in at most $(a^2+o(1))m$ positions simultaneously. Indeed each intersection has mean $k^2/m$ and the hypergeometric probability of exceeding it by $\delta m$ is exponentially small in $m$ for fixed $\delta>0$. There are $\exp(o(m))$ pairs including all block choices.

Every frequency and every pairwise disagreement probability concentrates to within $o(1)$ of its expectation over these tables. Each statistic involves at most two tables. Changing one entry (a mask or an entire codeword) changes it by at most $1/|V|$ for masks or $1/|V|^2$ for codes by the state law, which is independent of the tables. Bounded differences and a union bound over polynomially many columns suffice.

Averaging over the tables, each frequency tends to $c_0=1-a(1-b)$. Conditional on the entire data string and states, masks in different blocks are independent uniform subsets, so in the average they are independent of the data. In one block two activity indicators have joint probabilities within $O(1/m)$ of independence. Two distinct data positions have asymptotically independent values by sampling without replacement. Code bits are likewise independent in this average. Thus every expected disagreement tends uniformly to $2c_0(1-c_0)>1/3$. Fix tables satisfying all these requirements.

## 3. Counting disagreements

Use primes to denote the second copy's states and records. There are at most two indices with $S_i=S'_i$ but $Dz_i\ne Dz'_i$ in any interval of $L$ consecutive blocks. Otherwise take three such indices $u<v<w$. The slot $v\bmod L$ of the state difference has constant slope on $[u,v]$ and again on $[v,w]$, since only step $v$ contributes to that slot in $(u,w)$. The slot vanishes at all three indices. Both slopes must vanish since $0<v-u,w-v<p$. Thus $Dz_v=Dz'_v$ modulo $p$, hence over the integers, a contradiction.

We need to bound the number of blocks with equal states but different data, even when the records happen to agree. Fix the reading direction. In either direction the starting code reveals a pair independent of all data. The conditional one-copy law at each active batch samples without replacement from the remaining data population. Even with adaptive choices the data bits seen in one copy in inspection order have the ordinary law of sampling without replacement. Indeed each selected batch has that conditional marginal given both pasts, and one can list its active results in a predetermined order before continuing.

Write $b'=\lfloor bkN\rfloor/(kN)$. Let $e_i$ be the expected sum over both copies of the absolute deviations from $b'$ of each active bit's one-copy probability at its batch start in block $i$. We have
$$
                        \sum_i e_i=O(\sqrt{kN}).
$$
For each active index in inspection order the remaining fraction just before it has expected absolute deviation at most $1/(2\sqrt r)$ with $r$ bits remaining, by the hypergeometric variance formula. Within each batch, the expected sum of these absolute deviations dominates the batch-start deviation multiplied by the number of active bits, by conditional Jensen for the remaining fractions.

Write $A_i$ for the event of starting with equal states $S_i=S'_i$ and observing at least one mismatched batch in that block. On this event stop at the first mismatch. By the property of $D$ there is some row whose count difference on the batch is nonzero. Select one such row and orient the difference to be positive. Earlier batches agree. In subsequent batches of size $t$ the increment of this signed count is bounded by $t$ in absolute value. Its conditional mean is the signed difference of the two remaining proportions times the number of inspected active entries belonging to the chosen row. The total expected absolute drift on the stopped paths is therefore at most $e_i$.

Subtract these conditional means to obtain a martingale sum $M$ after the first mismatch. Its increments are bounded by $2t$ with predictable $t$ (regard choosing a batch as a separate zero-increment step) and $\sum t^2\le mq$. Conditional on the stopping history,
$$
          \Pr(|M|>u)\le 2\exp(-u^2/(8mq))
$$
by the exponential martingale bound. Put $R=\sqrt{80mq\log m}$. The final signed difference $Z$ is the initial value (in $[1,q]$), plus $M$ and the drift. Its absolute value is at most $m$. Therefore, taking $Z=0$ off $A_i$,
$$
 \Pr(A_i)-e_i\le\mathbf E Z
 \le (q+R)\Pr(S_i=S'_i,\ Dz_i\ne Dz'_i)+e_i+2m^{-9}.
$$
The upper bound uses the martingale tail on $|M|>R$ and the drift estimate on the rest, since $Z=0$ if the records agree. Summing and using the deterministic two-index bound gives
$$
       \sum_i\Pr(A_i)\le 2(q+R)\lceil N/L\rceil
                          +O(\sqrt{kN}+Nm^{-9})=o(N).
$$
Here $R=o(L)$ is the reason for the choice of batch and history lengths.

## 4. Entropy of the full union

Supply both end blocks of each copy, all records of both copies and the flags of the events $A_i$ as side information. Their total entropy is at most $4m+2Nd\log_2(k+1)+N=o(Nm)$. They determine all states. Bound the remaining conditional entropy of the union by summing over blocks.

* With unequal states, only the intersection of the active sets can carry information. This costs at most $(a^2+o(1))m=k h(b)+o(m)$ bits per block.
* Blocks with $A_i$ cost at most $k$ each, hence $o(Nm)$ in expectation.
* Otherwise the data agree and their weight $T$ in the block is known from the records. The cost is at most $\log_2\binom{k}{T}\le k h(b)+h'(b)(T-kb)$. The positive part of the excess has unconditional expectation $O(\sqrt k)$ by the one-copy variance bound. This estimate also bounds the expected excess restricted to the indicated blocks.

It follows that $H(X\lor Y)\le Nk h(b)+o(Nm)$ uniformly. Equality in the leading term follows by taking $Y=X$. The [two-variable optimization](optimization.md) explains the choice of the constant and its precise scope.

## 5. Arbitrary preassigned menus

Let $K=K(n)$ satisfy $2^K=o(\log n)$. Given **any** menu of $K$ coordinate orders, take a reversible building block of length $s=s(n)\to\infty$ sufficiently slowly that $s^{2^{K-1}}\le\sqrt n$. Repeated application of Erdős–Szekeres gives a subset of length $s$ on which each order is either increasing or decreasing relative to the first, whenever at least $s^{2^{K-1}}$ coordinates remain. Greedily remove such groups until at most $\sqrt n+s$ and at least $\lfloor\sqrt n\rfloor$ coordinates remain. Place independent copies of the building block on the groups, in the order induced by the first order. On the unused coordinates take an independent uniform type class of weight nearest $c_0$ times their count. All frequencies and disagreement conclusions persist, and total entropy is $(h(b)^2+o(1))n$ by independence.

Allow either a fixed menu order or adaptive common choices of the next unrevealed coordinate, provided the resulting order belongs to the menu on every trajectory. At each step require the two bit marginals conditional on the entire revealed history and chosen next coordinate to be the respective single-copy conditional laws. The first coordinate chosen within a group determines its direction before any value in that group is exposed. Conditional on this direction the projected coupling within the group is bicausal in that direction. Indeed at each next local step the input law factors across groups, so that each single-copy conditional probability depends only on that copy's previous local bits and direction. Averaging over the possible external histories up to that step preserves the same conditional probabilities.

Subadditivity therefore bounds the global union entropy by the sum of the building block bounds plus one bit per group for the direction and the number of unused coordinates. Both errors are $o(n)$. This proves the obstruction for the entire menu, even allowing adaptive interleavings. It is an obstruction for orders specified before the family is constructed. It does not settle optimization over all coordinate orders after the family is given.
