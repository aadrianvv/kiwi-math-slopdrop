# A proposed subquadratic construction for integer sumset races

For finite sets of integers, write $hA$ for the $h$-fold sumset.
Fox, Kravitz and Zhang, [*Finer control on relative sizes of iterated
sumsets*, §4](https://arxiv.org/abs/2506.05691), ask for the order of the
least diameter $\nu(H)$ sufficient to prescribe the strict signs of
$|hA|-|hB|$ through time $H$.

**Theorem (research draft).** Every sequence $m_1,\dots,m_H$ in
$\{-1,0,1\}$ can be realized exactly as $|hA|-|hB|$ with
$A,B\subseteq [0,O(H^2/\sqrt{\log H})]\cap\mathbb Z$.
In particular, together with the [lower-bound draft](quadratic/near-quadratic.md)
this would give
$$
 H^2/\log H\ll \nu(H)\ll H^2/\sqrt{\log H}.
$$
There is no claim of a simultaneous cardinality bound. This proposal has no external review. The [quadratic construction](../audit-b8-sumset-race-diameter-bounds/supporting/QUADRATIC-DIAMETER-SUMSET-RACES.md)
and the cited paper use gaps between intervals and additive bases.
Here we use the same gap principle in many residue classes. One pair
of swapped interval endpoints is read at many times against a binary
sequence, with different bits read at different times.

## 1. Parameters

Take $q=s^2$ the largest odd square at most $(\log_2 H)/40$,
so that $q\asymp\log H$. Set
$$
 b=2^{8q},\quad w=\lceil H/q\rceil,\quad \Delta=w+1,
 \quad C=100q.
$$
We can pad the request by zeros through $qw$. All estimates below
are for sufficiently large $H$.
Let $K$ be a sufficiently large absolute constant fixed after the
absolute constants in the binary coding argument of §2. Take $k$
the smallest multiple of $1000$ at least $Ks\Delta/q$, and set
$$
 M=300qk,\quad m=qM,\quad n=100q,\quad
 \alpha=\Delta/(200qk),\quad P=\lceil 10\alpha k\rceil .
$$
In particular $M=3nk$, $C\ll b=o(\alpha k)$,
$P=o(\Delta)$, and $ks^{-1}\gg P$ with an arbitrarily large
constant by choosing $K$.

The set contains $0,m$. Its other elements are
$$
 1+qx+m(w+y),\qquad x=-1,0,1,\dots,M-2,
 \quad g_x\le y\le \Delta-f_x ,
$$
all variables integral. At $-1$ take the interval $[0,1]$,
at $0$ take $[1,\Delta]$. For $1\le x\le M-2$, we use
$g_x\in\{1,2\}$ and $0\le f_x\le\Delta-g_x$.
Both sets use identical $g$'s, and may differ only at explicitly
specified $f$'s. The diameter is
$$
 O(m\Delta)=O(sH^2/q)=O(H^2/\sqrt{\log H}).
$$

## 2. Binary coding in consecutive bins

We will need the following way to request many binary masks at once.
A mask at position $x$ is the string
$$
   (g_{x+q+t-2}-1)_{1\le t\le q}.
$$
All positions used for coding will be far from the ends, so no
wraparound occurs here.

**Coding lemma.** Given a bin of $d\ge b$ consecutive integers $a$
and requests $z_a\in[-5,5]^q\cap\mathbb Z^q$, a run of $O(sd)$
consecutive positions suffices for the following assignment. Choose
disjoint pairs of positions of a prescribed parity for each $a$.
The first position in each pair has an assigned mask, the second has
zero mask. A signed sum of the first masks equals $z_a$, each pair
used once. All chosen positions themselves have $g_x=1$. The
assignment uses only $g$'s in the run, taking all unspecified values
equal to one.

To prove this, decompose a request into the sum of five indicators
minus five indicators. For an indicator vector $v$, first form an
$s\times q$ zero-one matrix with row weights
$$
 (q+1)/2,\ (q+1)/2+1,\ \ldots,\ (q+1)/2+s-1
$$
and constant column weight $(s+1)/2$. Indeed the row weights sum to
$q(s+1)/2$, so fill successive rows with successive segments in a
cyclic listing of the columns. Permute the rows and columns uniformly
and independently and complement columns where $v_t=0$. The sum of
the resulting masks minus $(s-1)/2$ all-one masks equals $v$.
Each random row takes any specific string with probability
$O(2^{-q})$. Before complementing, the weight is uniform on the
displayed list and conditionally the row is uniform among strings of
that weight. The central binomial coefficients within $s$ of the
middle are all $\gg 2^q/s$ by Stirling's formula.

Choose independently across $a$ and the ten indicators. With positive
probability every string occurs among the random rows at most
$O(sd/2^q)$ times. Indeed the count is a sum of $10d$ independent
variables in $[0,s]$, of expectation in total $O(sd/2^q)$. The sum
of the variances is at most $10ds^2$, so Chebyshev and a union bound
give failure probability $O(2^{3q}/d)=o(1)$.

To supply these masks by consecutive windows in one run, use blocks
of $6q$ positions. In each, use candidates of the desired parity in
the first $\lfloor q/2\rfloor$ positions. Set $g=1$ except on the union of the
candidate mask windows, where independent fair bits specify $g-1$. The candidate positions precede all these
windows. Over a sufficiently large constant times $sd/q$ independent
blocks, each string has expected supply a sufficiently large constant
times $sd/2^q$. The sum of variances for a string is $O(sdq)$ by
independence between blocks. Chebyshev and the union bound again give
failure probability $o(1)$. Extra blocks with constant masks supply
the all-one corrections and the zero partners. This proves the lemma.

## 3. The arrays

We describe every allowed choice of the arrays. The choices that
implement the requests are specified in §6. All $g$'s are one except
inside runs of the coding lemma.

### Small positive indices

Call the indices $[k,3k]$ small. Their default costs $f_x$ are
zero for even $x$ and $C$ for odd $x$. The following changes are
permitted, on even positions only.

* Inside $[1.40k,1.45k]$, use the coding lemma for
  $a=0,\ldots,P-1$. In each pair place costs $a,a+1$ in one
  order in $A$ and the opposite order in $B$.
* At a single even position in $[2.40k,2.45k]$, costs zero and one
  can be chosen independently for the two sets.

The first run fits since $sP/k\le 1/(19K)$ for large $H$.
The untouched small positions have the following property. For
$l\ge2$, every integer $u\in[lk,3lk]$ is the sum of $l$ such
positions, with total cost zero when $u$ is even and $C$ otherwise.
For two terms, the three intact intervals
$$
 [k,1.39k],\quad[1.46k,2.39k],\quad[2.46k,3k]
$$
have pairwise sums including self-sums covering $[2k,6k]$, with
overlaps of length $>0.1k$ between consecutive sums in increasing
order of left endpoints. For even sums use two even terms (all listed
endpoints are even), and for odd sums exactly one odd term. For higher
$l$, add either $k$ or $3k$ and use induction.

### Ordinary indices

Call positive indices outside $[k,3k]$ ordinary. Put
$$
 F(x)=P+\alpha\max(0,M-2k-x),\qquad
 e_x=\begin{cases}C&x\text{ even},\\0&x\text{ odd}.\end{cases}
$$
For even indices let
$$
 D_x=\min(30q,1+\lfloor 3x/k+1/2\rfloor),
$$
and for odd indices let $D_x=1$. Default ordinary costs are
$$
 f_x=\min(\Delta-D_x,\lfloor F(x)\rfloor+e_x).
$$
At each $2\le r<2q$, allow two pairs of even positions, one member
in $[3rk-20,3rk-1]$ and the other in $[3rk+1,3rk+20]$.
Both have the same default value $\Delta-D_x$ in each pair.
If activated, swap the default and one less between the two positions,
in opposite orders in $A,B$. These are the prefix corrections.
We refer to the single change at $[2.40k,2.45k]$ as the correction
for $r=1$.

For the remaining coding runs partition $a=P,\ldots,\Delta-2$ into
consecutive bins of lengths $d\in[b,2b]$. Each bin with first integer
$a_0$ uses a run of odd candidates in
$$
  90qk\le x\le M-2k,\qquad a_0\le F(x)\le a_0+d.
$$
Take the run strictly between two consecutive multiples of $3k$.
On this linear part of $F$, each interval has length
$d/\alpha\gg Ksd$, since $F(90qk)>\Delta$ and $F(M-2k)=P$.
Its length is $o(k)$, so one side of a cut suffices. Distinct runs can be taken disjoint and away from
their interval endpoints. Use the coding lemma and the same swaps
of $a,a+1$ as for the small positions. At any even position inside
these runs the default is at most $\Delta-30q$. At an odd position
in a run with default $\Delta-1$ and $g_x=2$, lower the default
by one in both sets. This guarantees $f_x+g_x\le\Delta$, since all
chosen candidates have $g_x=1$. No other positions are changed.

## 4. Exact slice endpoints

Fix $h$, and consider words with exactly $j$ letters besides
$0,m$, where $1\le j\le h$. At index $i\in[0,M-1]$ write
their values as
$$
   j+qi + m(jw+y).
$$
Here the sum of letter indices is $i+cM$ and $c$ is added to the
sum of the vertical coordinates. The remaining copies of $0,m$
add the interval $[0,h-j]$.

**Intervals and lower endpoints.** The attainable $y$'s form the
integer interval
$$
 [L_{j,i},\ j\Delta+U_{j,i}+h-j].
$$
Put $v=(i+j)\bmod M$ in $[0,M-1]$. Then
$$
 L_{j,i}=-\lfloor(i+j)/M\rfloor+
 \begin{cases}
 0&v=0,\\
 g_{v-1}&v>0.
 \end{cases}
$$
Indeed shift each letter index by one, so the resulting nonnegative
indices sum to $v$ plus a nonnegative multiple of $M$. Use only
zero indices or one nonzero index $v$ for the minimum. Two or more
nonzero indices cost at least two.

To check the interval assertion ignore the final $[0,h-j]$.
It holds for $j=1$. For $j=2$, in shifted indices, the pair
$0,v$ has upper endpoint at least two, ignoring the common carry
$-\lfloor(i+j)/M\rfloor$. A pair starting with 1 and with the
required residue has lower endpoint at most three, even at $v=0$
since $g_{M-2}=1$. Its upper endpoint is at least $\Delta$.
All other pairs of nonzero shifted indices have lower endpoint at
most five and upper endpoint at least two. This yields an interval.
For $j\ge3$ group by first letter index. Each group yields an
interval by induction and any two groups intersect, since those two
indices can be the first two indices of one word, completed by the
remaining indices to the specified residue.

**Upper endpoints.** In unshifted indices we have
$$
 U_{j,i}=\max\{c-\sum f_x:\ \sum x=i+cM\}
$$
over $j$ letters. The following description is sufficient.

1. For $j>n$, the upper endpoints are independent of every
   choice of swaps or corrections.
2. For $1\le j\le n$, an index $1\le i\le M-2$ outside
   $[1,k)$ and outside the interval $[2k,3jk]$ **when $j\ge2$**
   has $U_{j,i}=-f_i$. On $[2k,3jk]$ for $j\ge2$, and at all
   remaining indices, the endpoints are independent of the choices.
   Here for $j=1$ there is no interval excluded by the condition
   involving $2k$.

We give details, since extra representations could otherwise destroy
the coding. For $j>n$, a sum of small indices can reach the unique
representative in $[3jk-M+1,3jk]$ of every residue with cost at
most $C$. Indeed the intervals $[lk,3lk]$ for $2\le l\le j$
cover $[2k,3jk]$, and copies of index zero pad the word. The
representative is at least $3k+1$. Among words using only small
indices and zero, no higher lift or smaller parity cost is possible.
Each additional ordinary index can increase the lift by at most one
above this bound, but costs at least $P$. Negative indices only
decrease the sum and cost $\Delta-1$. This proves the first assertion.

For $j\le n$, every word with $l$ ordinary indices has
$c\le l$, since $3jk\le M$ and ordinary indices are less than
$M$ (the exceptional possibility $l=0,c=1$ occurs only at
$i=0,j=n$). Thus on $[2k,3jk]$ for $j\ge2$, small indices
and zeros attain the optimal parity cost at lift zero for
$i\le M-1$. At $i=0$ the cost-zero word of zeros is optimal
except for the fixed gain at $j=n$. The endpoint at $M-1$ outside that interval will be checked
separately below.

For clarity we record three elementary cost estimates for ordinary
indices.

* Every ordinary cost lies between $P$ and $\Delta-1$, and for even
  indices is at least $P+C$. If it does not come from the cap
  $\Delta-D_x$ or its one-unit adjustments, it is within $3b$
  of $F(x)$. In all cases it is at most $F(x)+3b$.
* If $y$ and $i=y+u$ are ordinary and $u\ge k$ is the sum of
  small indices, the cost at $i$ is at most the cost at $y$ plus
  the cost of the small indices. For the linear part,
  $F(y)-F(i)\ge\alpha k$ when $i\le M-2k$. If $i>M-2k$,
  use the exact plateau costs $P+e_i$, the lower bounds at $y$,
  and the charge of at least $C$ when parity changes.
  For a cap at $y$ of even parity, the cap drops by at least one
  after a displacement $k$ whenever a prefix adjustment is possible
  at $y$, and never increases along the even indices. A change to
  odd parity costs at least $C$. For odd parity at $y$, the
  unadjusted cap is $\Delta-1$. The one-unit adjustment caused by
  $g_y=2$ can occur only in a coding run, where the linear estimate
  applies. This proves the assertion, including cap transitions.
* If $l\ge2$ ordinary indices $y_1,\dots,y_l$ and some small
  indices sum to $i+(l-1)M$, then their combined cost minus
  $l-1$ is at least $f_i$ whenever $i$ is ordinary.
  A capped term already suffices with the contribution of the
  others. Otherwise use
  $$
    M-i\le\sum_{a=1}^l(M-y_a),\qquad
    \sum F(y_a)\ge lP+\alpha(M-i-2kl).
  $$
  The margin $(l-1)P-2l\alpha k$ dominates $(l+1)(3b+1)$.
  Exactly the same argument works if the lift is smaller than
  $l-1$, since then $M-i\le\sum (M-y_a)$ still holds.

Now take $k\le i\le M-2$ outside the swallowed interval
$[2k,3jk]$ for $j\ge2$, with $j=1$ immediate. One copy of
$i$ with zeros gives $-f_i$. Negative indices cannot improve
this, by the lift bound and their cost. If $k\le i<2k$, only a
single small index can reach it using small indices and zeros.
Ordinary indices have cost at least $P$, and a single ordinary
index with lift one must have combined cost at least $P+C$ for
even $i$ by parity. For odd $i$ the cost at $i$ is $C$.
Thus neither can improve. For $i>3jk$, a word must use ordinary
indices, and the lift with $l$ such indices is at most $l-1$.
The last two cost estimates prove optimality.

At $1\le i<k$ and $j\ge2$, a tail index and an untouched small
index give lift one with cost $P$ for odd $i$, $P+C$ for even
$i$. Indeed take the small term even in $[1.1k,1.2k]$, the
other then in the tail plateau $[M-2k,M-2]$. No word without negative indices using
ordinary indices can improve by parity and the lift bound. Small
indices alone cannot reach this residue, and negative indices are
too costly. At $j=1$ these indices have fixed costs.

Finally at $i=M-1>3jk$, for $j\ge2$ the same two terms as in
the previous paragraph, now with sum $M-1$, give cost $P$
at lift zero. This is optimal since a word using $l\ge1$ ordinary
indices has lift at most $l-1$, and negative indices are too
costly. At $j=1$ the only choice is fixed. This completes the
upper endpoint description.

## 5. How a swap contributes

Residues modulo $m$ separate the slices. For a fixed residue, after
the slice with parameters $(j,i)$ comes $(j+q,i-1\bmod M)$ when
$j+q\le h$. Both endpoints increase strictly from one such slice to
the next, accounting for the possible carry at $i=0$. Indeed
$h\le qw$, so $|L_{j,i}|\le 2+\lceil h/M\rceil=O(s)$, and
$-\Delta\le U_{j,i}\le 1+3jk/M$ by the lift estimates. These
errors are smaller than the increments of order $qw$ in the two
endpoints (in particular $3hk/M\le w/100$). The initial slice
$j=0$, with index zero only and interval $[0,h]$ in units of
$m$, also satisfies the ordering.

Consequently, a one-step extension of the upper endpoint of a slice
adds one point exactly when the slice is last or the new point is
strictly below the next lower endpoint. This calculation is additive
across all varying endpoints, since all lower endpoints are fixed.
Equivalently one can count from the first lower endpoint through the
last upper endpoint and subtract all positive gaps.

Every variable position $i$ has ample room before the right
boundary, so for $1\le j\le n$ the next lower endpoint uses
$g_{i+j+q-2}$, without a carry (all such positions are at distance
at least $k$ from both ends). When its upper endpoint is
determined by a cost $f_i=a$, the number of missing integers before
the next slice in the vertical coordinate is
$$
   ((q-j)w+a+g_{i+j+q-2}-1-h)_+ .
$$
Thus changing the cost from $a+1$ to $a$ contributes, at time
$h\ge j$, precisely
$$
 \mathbf 1\{h<\max(j+q,(q-j)w+a+g_{i+j+q-2})\}.
 \tag{1}
$$
When the position is swallowed, the change contributes nothing.

In a coding pair the two positions are always swallowed simultaneously
or neither is swallowed. This follows from the run placement between
consecutive multiples of $3k$, or from the small run being entirely
below $2k$. Neither is swallowed for $1\le j\le q$.
Suppose the first member has smaller cost in $A$ and the zero-mask
partner has smaller cost in $B$. Subtracting (1) at the partner from
(1) at the first member gives the mask bit at coordinate $j$ at the
single time
$$
   h=(q-j)w+a+1,
   \qquad 1\le j\le q,
   \tag{2}
$$
provided $h\ge j+q$. It gives zero at all other times. This follows
because the thresholds differ by either zero or one. Reversing the
pair negates the contribution. For $j>q$ neither member can give
a net contribution with its partner. When $j\le n$, the second
threshold in (1) is at most $-w+(\Delta-2)+2=1$, and both have
the same first threshold. For $j>n$ the endpoints are fixed.
Notice that (2) runs over $1,\ldots,qw$ exactly once as
$j=1,\dots,q$ and $a=0,\dots,\Delta-2$.

## 6. Prefix corrections and conclusion

For $r=1$, the single correction at the small even position changes
only the upper endpoint at $j=1$, since it is swallowed for every
$j\ge2$. For $2\le r<2q$, each correction pair has equal default
costs. Through $j<r$ its two changes cancel by (1), since both read
$g=1$ there. At $j=r$ the left member is swallowed and the right
member survives. At $j>r$ both are swallowed or the endpoints are
fixed. Hence each correction contributes either sign, or zero, on a
single interval
$$
    r\le h<B_r,\qquad
    B_r=\max(r+q,(q-r)w+a_r+1),
$$
where $a_1=0$ and $a_r$ for $r\ge2$ is one less than the
common default cost at the pair. Both pairs have the same default,
since the definition of $D_x$ is constant throughout the selected
positions for a given $r$.

Set $m_0=0$. Use the available corrections to contribute
$m_r-m_{r-1}$ on each such interval. The first difference has
absolute value at most one at $r=1$ and at most two later.
For $r\le q$ the second threshold dominates and decreases with
$r$ (from $r=1$ to $r=2$ use $a_2<w$). It is always above
$2q$. For $r>q$ the first threshold dominates and is above
$2q$. In particular all requests through $2q-1$ are met, and at
any later time the total contribution of the corrections has absolute
value at most three. Indeed among $1\le r\le q$ the active indices
form a prefix, whose differences telescope to at most one in absolute
value, and among $q<r<2q$ a suffix, giving at most two.

Assign to each $a$ the vector of residual requests at (2), putting
zeros at times $h<2q$. Its entries have absolute value at most four.
For every nonzero residual the condition $h\ge j+q$ holds. Apply
the coding lemma separately in each bin and orient the swaps as
specified by the signs in its representation. The masks never touch
the coordinates read by the corrections, by the separation of the
runs and the distance $O(q)$ of those coordinates from the
corresponding positions. Unused positions take their default costs
in both sets. Equation (2) now gives the requested difference at
every time. This proves the proposed bound.

## Finite checks

[quadratic/check_subquadratic.py](quadratic/check_subquadratic.py) exhausts a small family
of interval examples and computes both endpoints by integer convolution
for a reduced example with four hand-placed mask pairs and five prefix
corrections. The script passed 2,250 interval checks, 97,200 endpoint
checks and 1,497 checks of the size differences predicted by the swap
formulas. It does not test the asymptotic packing lemma or all requests.
