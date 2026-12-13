# Two levels of permutation orders for synchronization strings and twins

Research draft, 13 December 2026. Proposed proof, pending independent review.
This strengthens the word applications of the
[conditional-tail lemma](APPLICATIONS.md). We use only the permutation
lemma there (§§2–5), the abstract alignment lemma (§6), and the
[sharp conditional-mean bound](SHARP.md). We do **not** use the previous
word bounds as hypotheses.

## 1. Statement

Let
$$
 \gamma=\frac{19-\sqrt{217}}{12},\qquad
 \lambda=\frac53-2\gamma=\frac{\sqrt{217}-9}{6},\qquad
 \beta=\frac{1+\lambda}{2+\lambda}
       =\frac{\sqrt{217}-3}{\sqrt{217}+3}=0.661608\ldots .
$$

**Theorem.** For every integer $k\ge2$ there is an infinite word
on at most $k$ letters such that in every nonempty interval $I$ the
number of distinct pairs in any list $(a,b)\in I^2$ with
$a\ne b$, equal symbols at $a,b$, and both coordinates nondecreasing
is at most
$$
 C |I|\min\left(k^{-43/65},\,k^{-\beta}\log(2k)\right). \tag{1}
$$
This bounds the size of either member of a pair of disjoint equal
subsequences (twins) in every interval. In particular it bounds the
extremal function $\mathrm{LT}(k,n)$ for all $k,n$ by the right side
with $|I|=n$. It improves the $k^{-1/2}$ upper order in
[Bukh and Zhou, Theorem 4](https://arxiv.org/pdf/1307.0088#page=2),
but does not meet their lower order $k^{-2/3}$.

Consequently $\epsilon$-synchronization strings of every length,
including infinite length, exist over alphabets of size at most
$$
 C'\min\left(\epsilon^{-65/43},\,
       \left(\epsilon^{-1}\log(2/\epsilon)\right)^{1/\beta}\right),
 \quad 0<\epsilon<1. \tag{2}
$$
Here $65/43=1.511627\ldots$ and $1/\beta=1.511468\ldots$.
Indeed a common subsequence of adjacent words $U,V$ provides such a
list in their union. Taking a sufficiently large absolute multiplier
in (2) makes (1) strictly less than $\epsilon(|U|+|V|)/2$. For the
logarithmic alternative this uses $\log(2k)=O(\log(2/\epsilon))$
at the indicated scale. Thus insertion-deletion distance satisfies
$$
 \operatorname{ED}(U,V)=|U|+|V|-2\operatorname{LCS}(U,V)
     >(1-\epsilon)(|U|+|V|).
$$
This improves the upper exponent $2$ of
[Cheng, Haeupler, Li, Shahrasbi and Wu](https://arxiv.org/abs/1803.03530)
towards their lower exponent $3/2$. It does not settle the exact
small-$\epsilon$ order. The
[fixed-parameter ternary result](https://arxiv.org/abs/2609.04122)
is a different question.

## 2. Inputs and principle

For a law $\mu$ on permutations put
$$
 Q_\mu(u)=\max_{\sigma\in\operatorname{supp}\mu}
         \Pr_{\sigma'\sim\mu}\{\operatorname{LCS}(\sigma,\sigma')>u\},
 \qquad G(\mu)=\int_0^\infty\sqrt{Q_\mu(u)}\,du.
$$
We use two distinct laws:

* On $P$ primary labels, use a law $\mu_P$ with
  $G(\mu_P)\le B P^\gamma$, given by the
  [permutation lemma](APPLICATIONS.md).
* Inside each tie class on $m$ letters use a fresh independent draw
  from the [sharp conditional-mean law](SHARP.md), giving expected
  common subsequence length at most $212m^{1/3}$ against any fixed
  first draw in its support.

The observation is that each superblock will contain **one block per
index**, with the index order itself sampled from $\mu_P$. Matching
equal indices in a pair of superblocks therefore incurs a factor
bounded by the common subsequence length of their index orders.
A second, independent order from $\mu_P$ controls the primary values
inside the blocks. The tail cost of the product is at most a constant
times the product of the two tail costs. Different indices will be
handled deterministically, not via a slope average.

We use the following consequence of the
[local alignment lemma, §6](APPLICATIONS.md). Let $Y$ be a label from
a finite probability space, and $c(y,z)$ a symmetric nonnegative bounded
cost. Suppose for some $T>0$,
$$
 \int_0^\infty\sqrt{\max_{y\in\operatorname{supp}(Y)}
                           \Pr(c(y,Y)>u)}\,du\le C_0 T .
$$
For each $N$ we can choose $N$ labels $Y_1,\ldots,Y_N$ from the support
so that in every interval $J\subseteq[N]$ the sum of costs on any
list of distinct ordered pairs of different positions, nondecreasing
in both coordinates, is at most $C_1 |J|T$. Here $C_1$ depends only on
$C_0$. To see this, use the relations $c>2^h T$ for $h\ge0$ up to the
cost bound, omitting impossible events. Writing $\rho_h$ for the
maximal conditional probability, integration over
$[2^{h-1}T,2^h T]$ gives $\sum 2^h\sqrt{\rho_h}\le2C_0$.
In particular $\sum\sqrt{\rho_h}\le2C_0$, as required by the lemma.
Charge $T$ deterministically per pair (there are fewer than $2|J|$
pairs), and charge an additional $2^{h+1}T$ at each satisfied
threshold. The lemma gives the stated estimate.

## 3. Two alphabets and a common deterministic cross-bound

Take a finite field $\mathbb F_P$, a subset $X$ of size $s$, and an
ordered partition of $\mathbb F_P$ into at most $3s$ bins of size at
most $P/s$. The letter set is
$$
 X\times\mathbb F_P\times\mathbb F_P,\qquad K=sP^2.
$$
For each index $i\in\mathbb F_P$ use the
[Bukh–Zhou forms](https://arxiv.org/pdf/1307.0088#page=13)
$A_i=i^2x+iy+z$ and $B_i=2ix+y$. A constituent block is a permutation
of the $K$ letters, sorted by an arbitrary prescribed primary order
on the values of $A_i$, then by the bin of $B_i$, with arbitrary
tie-breaking inside each resulting class. Any fixed $(A_i,B_i)$ leaves
$x\in X$ free and forces $y,z$, so a tie class has at most $P$ letters.

For two blocks with different indices $i,j$, any common subsequence
visits at most $2P-1$ primary cells $(A_i,A_j)=(a,b)$ because both
primary ranks are nondecreasing. In each cell, writing $d=i-j\ne0$,
$$
 B_i=(a-b)/d+dx,\qquad B_j=(a-b)/d-dx. \tag{3}
$$
The letter is determined by $x$ in this cell.
We give two choices for which, regardless of both primary orders and
all tie-breaks, different indices guarantee
$$
 \operatorname{LCS}\le C_2 P\,D_P, \qquad
 s\asymp P^\theta,\quad \frac23<\theta\le\lambda ,\tag{4}
$$
where $(\theta,D_P)$ equals either $(\lambda,\log(2P))$ or $(21/22,1)$.
The inequality $21/22<\lambda$ follows, for example, by squaring
$\sqrt{217}>162/11$.

### 3.1 Prime-field choice

Take a large prime $P$, $s=\lfloor P^\lambda\rfloor$,
$t=\lfloor P/s\rfloor$ and consecutive bins of $t$ representatives,
with the final bin truncated. There are at most $3s$ bins.
For a uniform $s$-subset $X$ and prescribed $c,d\in\mathbb F_P$,
$d\ne0$, the probability that at least $m$ of its elements satisfy
$[dx+c]<t$ is at most
$$
 \binom tm (s/P)^m\le 1/m!
$$
by $st\le P$. A union bound over the fewer than $P^2$ choices gives
a fixed $X$ with at most $C\log(2P)$ elements satisfying every such
condition. In (3) the sum of the two integer representatives of
$B_i,B_j$ can have at most two values. In the portion of a common
subsequence with one fixed sum, at least one of the two representatives
does not increase between the first and last selected letters. As its
bin is nondecreasing, that bin must stay constant on this portion.
Thus there are at most $2C\log(2P)$ letters per cell, proving (4).

### 3.2 Log-free choice

Take an odd prime $q$, $P=q^{22}$, and choose coordinates identifying
$\mathbb F_P$ with the vector space $\mathbb F_q^{22}$. Identify the
first 21 coordinates, as a vector space, with $\mathbb F_{q^{21}}$.
Set
$$
 X=\{(u,\operatorname{Norm}_{\mathbb F_{q^{21}}/\mathbb F_q}(u)):
                      u\in\mathbb F_{q^{21}}\}.
$$
Thus $s=q^{21}=P^{21/22}$. Every affine line over $\mathbb F_q$
meets $X$ in at most 21 points. For a vertical line this is clear.
Otherwise, writing the line as $(u_0+hv,w_0+hz)$ with
$v\ne0$ and $h\in\mathbb F_q$, the norm is represented by the degree
21 polynomial
$$
 \prod_{l=0}^{20}\big(u_0^{q^l}+h v^{q^l}\big).
$$
Its leading coefficient is the nonzero norm of $v$, so subtracting
$w_0+hz$ gives at most 21 roots.

Bin $B$ by its first 21 coordinates in lexicographic order of their
integer representatives. There are $s$ bins of size $q=P/s$.
In (3) the coordinatewise sums of those representatives of $B_i,B_j$
have at most $2^{21}$ possible vectors since the field sum is fixed.
On selected letters with one fixed sum vector, the two bin vectors
must each be constant: if one increases in lexicographic order the
other decreases in lexicographic order. The preimage of a fixed bin
under $x\mapsto(a-b)/d+dx$ is an affine line over $\mathbb F_q$
since multiplication by $d$ is invertible and $\mathbb F_q$-linear.
There are therefore at most $21\cdot2^{21}$ selected letters per cell,
which proves (4) with an absolute constant.


## 4. The superblock law

A superblock label $Y$ contains the following data.

* Take independent permutations $\sigma,\pi$ of $\mathbb F_P$ from
  $\mu_P$.
* List the $P$ constituent blocks, one for each index $i$, in the order
  $\sigma$. Use the same primary order $\pi$ for every constituent
  block of this superblock.
* For every index, every primary value and every secondary bin, draw
  an independent tie order using the conditional-mean law of §2 on the
  letters in that class. These draws are independent of $\sigma,\pi$.
  Each class has the same fixed relabelling for every superblock.

Write $W_i(Y)$ for the constituent permutation with index $i$.
The superblock has length $P K$. Given two labels $Y,Y'$, define the
**equal-index cost**
$$
 c(Y,Y')=\max_{S}\sum_{i\in S}\operatorname{LCS}(W_i(Y),W_i(Y')),
$$
where $S$ ranges over the sets of indices appearing in the same relative
order in $\sigma,\sigma'$. This is symmetric and at most $PK$.

**Claim.**
$$
 \int_0^\infty\sqrt{\max_y\Pr_{Y'}(c(y,Y')>u)}\,du
       \le C_3 P^2, \tag{5}
$$
where $y$ ranges over the support and $Y'$ is an independent draw.

Fix any first full label $y$. For each index $i$ and primary value $a$,
let $U_{i,a}$ be the common subsequence length of the portions of
$W_i(y),W_i(Y')$ having that primary value. These portions contain the
same ordered sequence of tie classes. Thus $U_{i,a}$ is a sum of at
most $3s$ independent common subsequence lengths, each bounded by $P$
and of expectation at most $212 P^{1/3}$ under the conditioning.
For each summand $V$, convexity gives
$\mathbb E e^{V/P}\le\exp((e-1)\mathbb E V/P)$. Consequently, for
$R=2048sP^{1/3}$,
$$
 \Pr_{Y'}(\exists i,a:\ U_{i,a}>R)
 \le P^2\exp(-sP^{-2/3})\le P^{-10} \tag{6}
$$
for all sufficiently large $P$ since $\theta>2/3$. The bound is
uniform in $y$.

On the complementary event, each $W_i(y),W_i(Y')$ has common
subsequence length at most $R\,\operatorname{LCS}(\pi,\pi')$.
Only $\operatorname{LCS}(\sigma,\sigma')$ indices can contribute to
a common index order. Therefore
$$
 c(y,Y')\le
 R\,\operatorname{LCS}(\sigma,\sigma')\operatorname{LCS}(\pi,\pi').
$$
This is used as an event inclusion, not a conditioning on good draws.

For the product write $V_1=\operatorname{LCS}(\sigma,\sigma')$,
$V_2=\operatorname{LCS}(\pi,\pi')$, $Q=Q_{\mu_P}$ and $G=G(\mu_P)$.
These two lengths are independent once $y$ is fixed.
Partitioning $V_1$ into $(2^h,2^{h+1}]$, $h\ge-1$, yields
$$
 \max_y\Pr(V_1 V_2>u)
   \le \sum_{h\ge-1}Q(2^h)Q(u/2^{h+1}).
$$
Taking square roots and integrating gives an upper bound
$\sum_{h\ge-1} 2^{h+1}\sqrt{Q(2^h)}G\le4G^2$, by integrating
$\sqrt Q$ on $[2^{h-1},2^h]$.
With (6), the left side in (5) is thus at most
$$
 4R G^2+PK\,P^{-5}=O(P^{\theta+1/3+2\gamma})+O(1)
      =O(P^2)
$$
by $\theta\le5/3-2\gamma$. This proves the claim.

## 5. All intervals and the two boundary tags

Choose arbitrarily many superblock labels by applying the consequence
of the local alignment lemma in §2 to (5) with $T=P^2$.
Concatenate their superblocks in order. Attach **two bits** to each
letter: the parity of the global position of its constituent block in
the sequence of constituent blocks, and the parity of its superblock
position in the sequence of superblocks. These bits can only remove
matches. The alphabet size is at most $4K$.

Consider any interval $I$ in the word and any list of distinct ordered
pairs of different positions in $I$, nondecreasing in both coordinates,
having equal symbols in each pair. The projection of the pairs onto
constituent block positions, after suppressing repetitions, is a
monotone list of distinct block pairs. No constituent block can be
paired with itself, since it is a permutation. Within any one pair
of blocks both position coordinates must in fact increase strictly:
if one repeated, its unique partner in the other block would also
repeat, contradicting distinctness. Thus the number of matches
in each block pair is at most the corresponding common subsequence
length.

**Different indices.** The first tag rules out adjacent constituent
blocks. If any match exists, $I$ therefore contains at least one full
intervening block, so $|I|\ge K$. At most $|I|/K+2\le3|I|/K$ constituent
blocks meet $I$. Hence fewer than $6|I|/K$ distinct block pairs occur.
By (4) the total number of matches between different indices is at most
$$
 6C_2 |I|\,P D_P/K. \tag{7}
$$
This includes different-index comparisons within the same superblock.

**Equal indices.** Each index occurs in just one constituent block
of each superblock. Thus equal-index comparisons require different
superblocks, and the second tag rules out adjacent superblocks. If any
such comparison exists then $|I|\ge PK$ and the superblock positions
meeting $I$ form an interval of length at most $3|I|/(PK)$.
Project just the equal-index pairs onto superblock positions and
suppress repetitions. This gives a monotone list of distinct ordered
pairs of different superblocks. Inside one such superblock pair,
the used indices appear in a common order of the two index permutations,
and each contributes at most the common subsequence length of its
two constituent blocks. Thus the contribution is at most the
equal-index cost $c$. The chosen local alignment bound on superblock
labels gives total at most
$$
 C_4\,\frac{|I|}{PK}\,P^2=C_4 |I|\,P/K. \tag{8}
$$

Combining (7) and (8) bounds the required ratio by
$O(P D_P/K)=O(P^{-1-\theta}D_P)$. Both estimates apply to the same
word and every interval, including those cutting through the ends
of superblocks or constituent blocks.

## 6. Alphabet size and conclusion

For the prime-field choice, $4K\le4P^{2+\lambda}$ and
$K\asymp P^{2+\lambda}$. For any sufficiently large desired alphabet
size $k$, choose $P$ by Bertrand's postulate between
$\lfloor (k/4)^{1/(2+\lambda)}/2\rfloor$ and twice that integer.
Then $4K\le k$ and $K\asymp k$. This gives the second bound in (1).

For the log-free choice, $K=q^{65}$ and $P/K=q^{-43}$. Choose an odd
prime $q$ between $\lfloor(k/4)^{1/65}/2\rfloor$ and twice that integer
for large $k$. Again $4K\le k$ and $K\asymp k$. This gives the first
bound in (1). For each $k$ use the better of the two constructions;
no single word is required to arise from both. The finitely many
bounded alphabet sizes are covered by increasing the constant, since
a list in $I$ has length at most $2|I|-1$.

The constructions supply arbitrarily long words over the same finite
alphabet for each $k$. The interval property is inherited by prefixes,
so taking a diagonal subsequence gives the infinite version. $\square$

