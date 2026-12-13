# The optimal alphabet order for synchronization strings and the optimal large-alphabet order for twins

Research draft, 13 December 2026. Proposed proof, pending independent review.

A [Las Vegas polynomial-time construction](ENDPOINT_ALGORITHM.md) produces words at the same endpoint bound.

## 1. Results

An $\epsilon$-synchronization string is a word $W$ such that
for every $i<j<l$ the insertion-deletion distance satisfies
$$
 \operatorname{ED}(W[i,j),W[j,l))>(1-\epsilon)(l-i).
$$
Equivalently, the longest common subsequence of the adjacent substrings
has length less than $\epsilon(l-i)/2$. Let $q(\epsilon)$ be the minimum
alphabet size supporting such strings of arbitrarily large length.

**Theorem 1.** As $\epsilon\downarrow0$,
$$
 \boxed{q(\epsilon)=\Theta(\epsilon^{-3/2}).}
$$
This matches the lower bound of
[Cheng, Haeupler, Li, Shahrasbi and Wu, §5](https://arxiv.org/pdf/1803.03530#page=21)
and improves the $O(\epsilon^{-2})$ upper bound in
[their paper](https://arxiv.org/abs/1803.03530).
This is a small-$\epsilon$ assertion, not the distinct question of the
smallest alphabet for **some** constant $\epsilon<1$.

Twins are two disjoint identical subsequences of a word, not necessarily
contiguous. Let $\mathrm{LT}(k,n)$ be the minimum, over length-$n$ words
on a $k$-letter alphabet, of the maximum length of either member of a
twin pair.

**Theorem 2.** There is an absolute constant $C$ such that
$$
 \mathrm{LT}(k,n)\le C n k^{-2/3}\qquad(k,n\ge1).
$$
This matches in order [Bukh and Zhou, Theorem 3](https://arxiv.org/pdf/1307.0088#page=2)
when $n$ is sufficiently large relative to $k$. In particular
$$
 \boxed{\lim_{n\to\infty}\frac{\mathrm{LT}(k,n)}n
          =\Theta(k^{-2/3})\qquad(k\to\infty).}
$$
We do not claim a positive lower bound for $n\le k$ or determine the
leading constants.

Both results follow from a stronger interval property. In an interval
$I$ of positions of a word $W$, call a list of **distinct ordered pairs**
$(u,v)\in I^2$ a weak matching if $u\ne v$, $W_u=W_v$, and both
coordinates are nondecreasing along the list. Repetitions in a single
coordinate are allowed. Positions used on one side may also be used on
the other side.

**Theorem 3.** For every $k,n\ge1$ there is a length-$n$ word on at
most $k$ letters in which every weak matching in every interval $I$
has length at most
$$
                         C |I| k^{-2/3}. \tag{1}
$$
The same holds for an infinite word on at most $k$ letters.

The key is to use the **pieces of one primary plane** in the
[Bukh–Zhou finite-field construction, §7](https://arxiv.org/pdf/1307.0088#page=13)
as the labels of a smaller instance of Theorem 3. Different labels
permit at most two matches between their blocks, regardless of
tie-breaking. Equal labels are rarer by induction; for those comparisons
we use random tie orders with cube-root conditional mean. Splitting
each plane into a sufficiently large **constant** number of disjoint
pieces makes the induction contract. This avoids any logarithmic
loss across levels.

## 2. A conditional-mean bound on permutations

We give the short proof needed here, also the substance of the
[sharp iid permutation bound](SHARP.md). Write $L(\sigma,\tau)$
for the longest common subsequence length of two permutations.

**Lemma 4.** For each $m\ge1$ there is a law $\nu_m$ on permutations
of $m$ letters for which
$$
 \mathbb E_{\tau\sim\nu_m} L(\sigma,\tau)\le212m^{1/3}
                \quad(\sigma\in\operatorname{supp}\nu_m). \tag{2}
$$

**Proof.** First take $m=r^3$ for an odd prime $r$. On $\mathbb F_r^3$
choose an index $i\in\mathbb F_r$ uniformly, and two independent uniform
orders $\pi,\xi$ of the field elements, independently of $i$.
Put
$$
 A_i=i^2x+iy+z,\qquad B_i=2ix+y .
$$
List the letters in lexicographic order of
$$
 \left(\operatorname{rank}_{\pi}(A_i),\ [B_i],\
           \operatorname{rank}_{\xi}(x)\right),
$$
where brackets denote the least nonnegative representative. The same
$\xi$ is reused in every tie of the first two keys within this draw.
The coordinates $(A_i,B_i,x)$ determine the letter uniquely.

Fix the entire first draw and generate the second independently.
For different indices $i,j$, any common subsequence visits at most
$2r-1$ primary cells $(A_i,A_j)=(a,b)$ because both integer ranks
are nondecreasing. In one cell, with $d=i-j\ne0$,
$$
 B_i=(a-b)/d+dx,\qquad B_j=(a-b)/d-dx. \tag{3}
$$
Their sum in the field is fixed, so the sum of their integer
representatives takes at most two values. Both representatives
are nondecreasing in the cell along the subsequence, and $B_i$
determines the letter there. Hence each sum contributes at most one
letter. Thus $L<4r$ for different indices.

For equal indices, the used primary values form a common subsequence
of the two $\pi$ orders. For each primary value there are $r$
secondary values, each contributing at most the common subsequence
length of the two $\xi$ orders. For a fixed order and a uniform
order on $r$ symbols the probability of a common subsequence of length
at least $h$ is at most $\binom rh/h!\le(e^2r/h^2)^h$.
Summing the tail starting at $6\sqrt r$ gives expectation at most
$7\sqrt r$. Conditional on equality of indices the second orders
remain independent and uniform, so the conditional mean of $L$ is
at most $r(7\sqrt r)^2=49r^2$. The probability of equal indices
is $1/r$, giving total mean at most $53r$ even with the first
draw fixed.

For general $m\ge2$ choose by Bertrand's postulate an odd prime
$m^{1/3}\le r\le4m^{1/3}$. Restrict both orders to the same fixed
$m$ letters and relabel by a fixed bijection. Restriction does not
increase $L$; every first restricted word in the support has a full
realization. This proves (2), and $m=1$ is immediate. $\square$

## 3. Controlling rare comparisons on every interval

**Lemma 5.** Let $\mu$ be a distribution on a finite set and $R$ a
symmetric relation with
$\Pr_{Z\sim\mu}(R(z,Z))\le\rho$ for every $z$ in the support, where
$0<\rho\le1$. For every $N$ we can choose $Z_1,\ldots,Z_N$ from the
support such that in every interval $J\subseteq[N]$ any list of
distinct ordered pairs $(a,b)\in J^2$ with $a\ne b$, both coordinates
nondecreasing, and $R(Z_a,Z_b)$ for all pairs, has length at most
$$
                   D |J|\sqrt\rho,\qquad D=2^{20}. \tag{4}
$$

**Proof.** Start with independent labels from $\mu$. For any nonempty
list satisfying the deterministic pair and ordering conditions, let
$v$ be the size of its support (the union of the two sets of indices),
$\ell$ the length of the smallest interval containing that support,
and $h$ the number of pairs. Then $2\le v\le\ell$ and $h<2v$:
after compressing the support to its ranks the sum of the two ranks
increases strictly at each step. For each such list with
$h>D\ell\sqrt\rho$ take as a bad event the assertion that every pair
satisfies $R$. Avoiding all these events suffices since the shortest
spanning interval only lowers the allowed bound.

The undirected graph of the pairs has no isolated vertices. Take
a spanning forest, with at least $v/2$ edges. Reveal one root in
each component, then expose one new independent label per forest
edge, requiring its relation with its parent. Each step costs at
most $\rho$ in conditional probability. The bad event therefore
has probability at most $\rho^{v/2}$.

Use the dependency graph in which two events are adjacent when their
supports meet. Give each event weight $x=(2\sqrt\rho)^v$. For a
fixed index in the support, every other index lies at distance less
than $2v/(D\sqrt\rho)$ from it. The number of choices of support is
at most
$$
 \left(\frac{4ev}{(v-1)D\sqrt\rho}\right)^{v-1}
 \le\left(\frac{8e}{D\sqrt\rho}\right)^{v-1}.
$$
For each choice, at most $16^v$ lists are possible: after compression
a list is a subset of a unit northeast path across the $v$-by-$v$
grid, with fewer than $4^v$ paths and fewer than $4^v$ subsets of
each. Thus the sum of weights of all bad events containing a fixed
index is bounded by
$$
 \sum_{v\ge2}32\sqrt\rho(256e/D)^{v-1}<1/4 .
$$
In particular all weights are below $1/4$. For an event with $v$
indices the product of $1-x'$ over its neighbours is at least
$\exp(-2v/4)\ge2^{-v}$ since $\log(1-z)\ge-2z$ for $0\le z\le1/2$.
The event probability is at most $x\,2^{-v}$. The asymmetric Lovász
local lemma proves positive probability of avoiding all bad events.
Only actual members of the support were used in the dependency
graph, not all indices of the spanning interval. $\square$


## 4. The construction

We prove Theorem 3 by strong induction on $k$ for every finite length
$n$. Fix once and for all
$$
 t=2^{30},\qquad k_0=2^{1600},\qquad C=2^{1600}.
$$
For $k\le k_0$ any word works: a list in $I$ has length at most
$2|I|-1$ and $C k^{-2/3}\ge2$.

Let $k>k_0$. Choose an odd prime $p$ between
$\lfloor(k/2)^{1/3}/2\rfloor$ and twice that integer by Bertrand's
postulate. In particular
$$
 p>2^{512},\qquad 2p^3\le k\le128p^3,\qquad
 p^{-2}\le32k^{-2/3}. \tag{5}
$$
Put
$$
 b=\lfloor p/t\rfloor,\quad M=t p^2,\quad L_0=p b,\quad
 N=\lceil n/L_0\rceil .
$$
Here $M<k$ and $b\ge p/(2t)$. By induction, choose a length-$N$
word on the $M$ labels
$$
         (i,a,g)\in\mathbb F_p\times\mathbb F_p\times\{0,\ldots,t-1\}
$$
satisfying (1) with $M$ in place of $k$.

### 4.1 Turning a label into a block

Use the forms $A_i,B_i$ of Lemma 4, now over $\mathbb F_p$.
The block for $(i,a,g)$ lists precisely those letters
$(x,y,z)\in\mathbb F_p^3$ for which
$$
                 A_i=a,\qquad gb\le[B_i]<(g+1)b .
$$
The final $p-tb$ possible secondary values are unused. The block
lists its $b$ secondary values in increasing order; for each one it
lists the $p$ possible $x$ values according to a permutation. There
is exactly one letter per choice of $x$ and $B_i$ since
$y=B_i-2ix$ and $z=a-i^2x-iy$. Thus every block has length $L_0$
and contains no repeated letter.

For **different labels** the common subsequence length of their
blocks is at most two, whatever the tie orders. Indeed, labels of
the same index but different $a$ or $g$ have disjoint letter sets.
For different indices $i,j$ every common letter lies in the single
cell of prescribed primary values, so (3) and its two-integer-sums
argument give the bound. There is no summation over primary cells
at this stage.

### 4.2 The tie templates

A template is a list of $b$ permutations of the $p$ possible $x$
values. Its $h$-th permutation orders the $h$-th secondary value
in a block. Sample the $b$ permutations independently from the law
$\nu_p$ of Lemma 4. For two templates $z,z'$ put
$$
                T(z,z')=\sum_{h=1}^b L(z_h,z'_h).
$$
For blocks with **identical labels** the common subsequence length
is exactly $T(z,z')$: their secondary values coincide in the same
order and a common letter must have the same secondary value.
The relation below can therefore be defined on templates alone,
independently of the inductively chosen label word.

For every fixed first template $z$ in the support, the summands in
$T(z,Z)$ are independent, lie in $[0,p]$, and have mean at most
$212p^{1/3}$. For a summand $V$, convexity gives
$\mathbb E e^{V/p}\le\exp((e-1)\mathbb E V/p)$. Markov's inequality
and independence imply, for $R_0=1024 b p^{1/3}$,
$$
 \Pr(T(z,Z)>R_0)
 \le \exp\big(-(1024-212(e-1)) b p^{-2/3}\big)
 \le e^{-b p^{-2/3}}\le p^{-16}. \tag{6}
$$
For the last inequality, $b p^{-2/3}\ge p^{1/3}/(2t)\ge p^{1/4}$
and $p^{1/4}\ge16\log p$ at $p>2^{512}$.

Apply Lemma 5 to the symmetric relation $T(z,z')>R_0$ with
$\rho=p^{-16}$. Use its output templates at the $N$ block positions.
The resulting sequence of templates is not assumed independent; only
(4) is needed now.

### 4.3 The interval estimate

Concatenate these blocks and append one bit to each letter recording
the parity of its block position. This uses at most $2p^3\le k$
letters. We verify (1) on the whole concatenation before taking
the length-$n$ prefix.

Let a nonempty weak matching be given in an interval $I$. A pair
cannot lie in one block since there are no repeated letters in
a block. Adjacent blocks cannot be paired because of the parity bit.
Thus $I$ contains at least one full intervening block, so $|I|\ge L_0$.
The block indices meeting $I$ form an interval $J$ with
$$
                   |J|\le |I|/L_0+2\le3|I|/L_0 .
$$
Project the list to its ordered pairs of block positions, suppressing
repetitions. This gives fewer than $2|J|$ distinct ordered pairs
of different block positions, nondecreasing in both coordinates.
Within one block pair both coordinates of the original matches
must increase strictly: if one coordinate repeated, its unique
partner in the other block would also repeat, contrary to distinctness.
Hence each pair of blocks contributes at most their common subsequence
length before the parity tags were added.

* Pairs of different labels contribute at most $4|J|$ altogether
  by §4.1.
* The sublist of block pairs with equal labels is a weak matching in
  the inductive word. There are at most $C |J| M^{-2/3}$ such pairs.
  Charge $R_0$ to each.
* Pairs with exceptional template cost $T>R_0$ form a sublist of
  size at most $D|J|p^{-8}$ by (4). Charge $L_0$ additionally for
  each such pair; this safely overcounts.

Thus the ratio of matching length to $|I|$ is at most
$$
 \begin{aligned}
 \frac{3}{L_0}\left(4+C M^{-2/3}R_0+D p^{-8} L_0\right)
 &\le \big(24t+3072 C t^{-2/3}+3\big)p^{-2}\\
 &\le \big(32(24t+3)+(3/32)C\big)k^{-2/3}\\
 &\le C k^{-2/3}.
 \end{aligned} \tag{7}
$$
Here $D p^{-8}\le p^{-2}$, $M=t p^2$, $L_0=pb$ and
$32\cdot3072\,t^{-2/3}=3/32$. The factor $t^{-2/3}$ on the recursive
term is why the division into disjoint groups is important. The
constant $t$ was fixed before choosing the base cutoff and $C$.

Every prefix inherits the property, proving the induction. Arbitrarily
long such words over the same finite alphabet yield an infinite word
by a diagonal subsequence. This completes Theorem 3.

## 5. Consequences and matching lower orders

For twins, the position pairs of their matched letters give a weak
matching in the whole word, proving the upper bound in Theorem 2.
The published [Bukh–Zhou lower bound](https://arxiv.org/pdf/1307.0088#page=2)
is
$$
 \mathrm{LT}(k,n)\ge 3^{-4/3} n k^{-2/3}-3^{-1/3}k^{1/3}.
$$
For fixed $k$, $\mathrm{LT}(k,n)$ is superadditive in $n$ since one
can concatenate twins from a prefix and the complementary suffix.
The ratio to $n$ is bounded above by $1/2$, so its limit exists by
Fekete's lemma. Taking $n\to\infty$ gives the asserted two-sided order.

For synchronization strings, choose
$k=\lceil(4C/\epsilon)^{3/2}\rceil$. For any pair of adjacent
substrings, a common subsequence supplies a weak matching in their
union. By (1) the common subsequence length is at most $\epsilon/4$
times their combined length. This proves the strict synchronization
inequality, even for the infinite word.

For clarity, the standard lower-bound implication from twins can
also be seen directly. Given disjoint equal subsequences, orient each
matched pair from its earlier to its later position. Both coordinates
are still strictly increasing, since taking pairwise minima and maxima
of two strictly increasing sequences preserves strict increase.
Group consecutive pairs greedily: if the first remaining pair is
$(a,b)$, take as a batch all remaining pairs whose first coordinate
is less than $b$. With $d$ the final second coordinate of this batch,
its pairs give a common subsequence of adjacent position intervals
$[a,b)$ and $[b,d+1)$. The batch size is less than
$\epsilon(d+1-a)/2$ in an $\epsilon$-synchronization string.
The next batch has first second-coordinate greater than $d$;
consequently the batch after that starts beyond $d$. Thus the spans
of every other batch are disjoint, and the sum of all span lengths is
at most $2n$. The twin length is at most $\epsilon n$. Applying the
published lower bound above and letting $n\to\infty$ yields
$3^{-4/3} k^{-2/3}\le\epsilon$ for an alphabet supporting arbitrarily
long strings. This proves Theorem 1. $\square$

