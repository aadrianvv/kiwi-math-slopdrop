# The extremal tanglegram deficit is linear at every size

Let $M_n$ be the maximum, over tanglegrams with $n$ matched leaf pairs, of the minimum number of crossings over all layouts. Put $d_n=\frac12\binom n2-M_n$. We prove that for an absolute $C$ and every $n\ge2$,
$$
                       n/4\le d_n\le Cn .
$$
The lower bound is due to [Czabarka, Liu and Székely](https://arxiv.org/abs/2307.04309), who also obtain $d_{2^h}\le h2^h/4$. The [Walsh construction](extremal.md) gives a better explicit constant than our argument at powers of two. Here we handle all sizes. The optimal leading constant remains open in this analysis.

We use the [switching formula](../r067-random-tanglegram-crossing-number/PROOF.md#1-signs-and-sizes). Write $m(u,v)$ for the number of matches between subtrees rooted at $u,v$, and $M_{uv}$ for the determinant of the two-by-two table of counts for their children. Twice the deficit for this matching is
$$
                  \max_{x_u,y_v\in\{-1,1\}}\sum_{u,v} x_u y_v M_{uv}.
$$
We construct a random matching for which the expectation of the maximum is $O(n)$. The main difficulty is that even a single left split can interact with many levels on the right. We arrange divisibility of subtree sizes to control these interactions.

## 1. Tree sizes

Use the same tree on both sides. Let $h=\lceil\log_2 n\rceil$, $K=12$. Start with mass $n$. At depth $j<h-K$ split each mass into the multiple of $2^{b_j}$ nearest its half (either choice in a tie) and the remainder, where
$$
                  b_j=\min\{j,\lfloor(h-j)/2\rfloor\}.
$$
Thereafter split by ordinary floor and ceiling, padding with zero masses to depth $H=h+1$. Suppress empty branches and unary vertices at the end. Such vertices have zero determinants.

Indeed at a split in the first phase the change in normalized mass (mass divided by $2^{h-j}$ at depth $j$) along an edge is at most $2^{-(h-j)/2}$. The sum of these bounds is less than $1/4$. The initial normalized mass is in $(1/2,1]$, so the splits are positive and by depth $H$ every mass is zero or one. Writing $s(v)$ for mass, this also gives
$$
      s(v)\ll n2^{-j},\qquad s(v)/s(w)\ll 2^{\ell-j}
$$
for $w$ a positive ancestor at depth $\ell$. The last $K+1$ levels cost only a constant factor. The child masses at depth $i+1$ of any depth-$i$ vertex differ by at most $2^i$.

Whenever $j\le h-2i-K$, at most $2^{i+1}$ vertices at depth $j$ have mass indivisible by $2^{i+1}$. This is automatic up to depth $i+1$. At each intervening split at depth $k$ from $i+1$ through $j-1$, we have $b_k\ge i+1$. Hence a divisible mass produces two divisible children and an exceptional mass produces just one exception.

## 2. Unbiased rounding

The margins against each root are the given masses. Process pairs of vertices by increasing sum of depths, breaking ties in a fixed order. With $m=m(u,v)>0$, $a=m(u0,v)$ and $b=m(u,v0)$ already known, take $c=m(u0,v0)$ to be a random rounding of $ab/m$ to its two neighboring integers with conditional mean $ab/m$, keeping integral values fixed. Fill the other three entries by the margins. For $m=0$ fill zeros. This works since $ab/m$ lies in the feasible interval $[\max(0,a+b-m),\min(a,b)]$. Each new count has a unique pair of parents. The completed tables at depth $(H,H)$ give an actual bijection of the unit leaves. Each determinant $mc-ab$ has conditional mean zero and absolute value at most $m$.

For depths $i,j$ of $u,v$ we have deterministically
$$
                m(u,v)\ll n2^{-i-j}+i+1.                         \tag{1}
$$
In fact for either child $v'$ of positive $v$,
$$
          |m(u,v')-m(u,v)s(v')/s(v)|\le i .
$$
This is exact at the left root. When passing from a left parent $p$ to $u$, the prior error is multiplied by $m(u,v)/m(p,v)\le1$ and the new rounding costs at most one. A zero denominator gives zero error. Iterating down the right tree, the additive errors are weighted by ratios of the final mass to the successive masses, whose sum is bounded by the geometric estimate of §1. This proves (1).

## 3. Bounds from signs

Consider $i\le j$. For any deterministic group of pairs let $Z$ be the maximum absolute signed sum for that group. If there are $L$ choices of signs and the predictable bounds $q_{uv}$ on the absolute increments satisfy $\sum q_{uv}^2\le V$ deterministically, then
$$
                       \mathbf E Z\le\sqrt{2V\log(2L)} .
$$
Indeed for fixed signs the exponential of $t$ times the running sum minus $t^2/2$ times the accumulated squared bounds is a supermartingale by conditional Hoeffding. Sum the resulting exponential bounds over choices and both overall signs and optimize $t$.

For $i+j<h$, a single block of depths $(i,j)$ has $\log(2L)\ll 2^j$ and at most $2^{i+j}$ terms bounded by $C(i+1)n2^{-i-j}$ by (1). Thus
$$
               \mathbf E Z_{ij}\ll n(i+1)2^{-i/2}.                 \tag{2}
$$
We use (2) whenever $j\le32(i+1)$ or $j+1>h-2i-K$. There are only $O(i+1)$ such shallow blocks per $i$, costing $O(n)$ in total.

For $i+j\ge h$ group **all** $i$ from $i_0=\max(0,h-j)$ through $j$ at fixed $j$, omitting empty groups. Again $\log(2L)\ll2^j$. By (1) at depth $i_0$ and monotonicity all counts are $O(1+i_0)$. Take the predictable bound to be zero if either left child has zero count against $v$, and $m(u,v)$ otherwise. For fixed $v$ there are at most $\max(s(v)-1,0)$ branching vertices in the left subtree spanned by the $s(v)$ matched leaves. Thus at most $n$ bounds are positive across the group. The expected maximum is
$$
        O\big((1+i_0)\sqrt{n2^j}\big)=O\big(n(1+i_0)2^{(j-h)/2}\big),
$$
summable to $O(n)$ since $j\le h$.

## 4. The remaining shallow blocks

Put $D(u,v)=m(u0,v)-m(u1,v)$ and
$$
       F_i(j)=\max_{\operatorname{depth}(u)=i}
           \mathbf E\sum_{\operatorname{depth}(v)=j}|D(u,v)|.
$$
We claim that throughout $j\le h-2i-K$,
$$
                       F_i(j)\le64\cdot16^i(3/2)^j .             \tag{3}
$$
Initially $F_i(0)\le2^i$. For a fixed $u$ and a right split, the child differences round $D(u,v)m(u,v')/m(u,v)$ to the neighboring integers of parity $m(u,v')$ (again zero totals are trivial). Relative to the sign of the parent difference, taking either sign at zero, an even count cannot give a wrong-sign difference. An odd count can give at worst a wrong-sign unit. Since the differences add, the sum of absolute differences increases by at most twice the number of odd child counts.

At right depth $j$, $m(u,v)$ can be odd only if $s(v)$ is indivisible by $2^{i+1}$ or some strict ancestor $p$ of $u$ has $D(p,v)\ne0$. Otherwise all $i$ left splits halved the count exactly. Charging a nonzero integer difference by its absolute value, we obtain
$$
           F_i(j)\le F_i(j-1)+2\left(2^{i+1}+\sum_{a<i} F_a(j)\right).
$$
Induction on $i+j$ gives (3), since the three contributions divided by the proposed bound are at most $2/3$, $4/64$ and $2/15$.

Finally
$$
      |M_{uv}|\le\tfrac12 m(u,v)(|D(u,v0)|+|D(u,v1)|).
$$
For $i+j<h$, $j>32(i+1)$ and $j+1\le h-2i-K$, use (1) and (3) at $j+1$. Even the expected sum of absolute determinants in the block is
$$
                  O\big(n(i+1)16^i(3/4)^j\big).
$$
These bounds sum to $O(n)$ because $16(3/4)^{32}<1$. Interchanging sides gives the same bounds for $i>j$, since the rounding rule has the same properties in both directions. Adding the group maxima bounds the full maximum. Some matching therefore has deficit at most $Cn$, as claimed.
