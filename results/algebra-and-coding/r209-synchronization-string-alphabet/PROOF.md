# Optimal alphabet order for synchronization strings

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r209.md)

Proposed proof. The review is internal, not peer review or formal verification.

## 1. Results and prior work

Write $L(U,V)$ for the length of a longest common subsequence. Insertion-deletion distance is $\operatorname{ED}(U,V)=|U|+|V|-2L(U,V)$. For $0<\epsilon<1$, a word $W$ of length $n$ is an **$\epsilon$-synchronization string** if for every $1\le i<j<l\le n+1$,
$$
 \operatorname{ED}(W[i,j),W[j,l))>(1-\epsilon)(l-i),
$$
or equivalently $L(W[i,j),W[j,l))<\epsilon(l-i)/2$. Let $q(\epsilon)$ be the minimum alphabet size supporting such strings of arbitrarily large length.

**Theorem 1.** As $\epsilon\downarrow0$,
$$
 \boxed{q(\epsilon)=\Theta(\epsilon^{-3/2}).}
$$
For every length $n\ge1$ and rational $0<\epsilon<1$ a deterministic algorithm constructs a string with this property on $O(\epsilon^{-3/2})$ symbols in time polynomial in $n$, $1/\epsilon$ and the input bit length. An infinite string exists over the same size alphabet. The running-time guarantee concerns finite strings only.

[Haeupler and Shahrasbi, Definition 5.4](https://arxiv.org/pdf/1704.00807#page=15) introduced this condition. Their [remarks after Theorem 5.7](https://arxiv.org/pdf/1704.00807#page=18) ask to close the alphabet-size gap and specifically discuss whether $o(\epsilon^{-2})$ is possible. [Cheng, Haeupler, Li, Shahrasbi and Wu, Theorems 1.1–1.2](https://arxiv.org/pdf/1803.03530#page=4) give the **known lower bound** $\Omega(\epsilon^{-3/2})$ and an upper bound $O(\epsilon^{-2})$, including a deterministic polynomial-time construction for fixed $\epsilon$. The new bound is the matching upper order. This is not the question of the least alphabet for *some* constant $\epsilon<1$, addressed by [Xu, Fu, Qiao and Tao](https://arxiv.org/abs/2609.04122).

The same construction controls **twins**, two disjoint identical subsequences, not necessarily contiguous. Write $\operatorname{LT}(k,n)$ for the minimum, over all length-$n$ words on a $k$-letter alphabet, of the largest possible length of either member of a twin pair.

**Corollary 2.** For all $k,n\ge1$,
$$
 \operatorname{LT}(k,n)\le C n k^{-2/3},
 \qquad
 \lim_{n\to\infty}\frac{\operatorname{LT}(k,n)}n
       =\Theta(k^{-2/3})\quad(k\to\infty).
$$
The ratio limit is first taken at fixed $k$. Its lower order follows from [Bukh and Zhou, Theorem 3](https://arxiv.org/pdf/1307.0088v3#page=2). The upper bound is constructive. We do not claim a positive lower bound when $n\le k$ or sharp leading constants.

### The property to be constructed

A **weak matching** in an interval $I$ of a word $W$ is a list of distinct ordered pairs $(u,v)\in I^2$ such that $u\ne v$, $W_u=W_v$, and both coordinates are nondecreasing along the list. A single coordinate may repeat. Positions used on one side may also appear on the other side. We prove the following stronger statement.

**Theorem 3.** For any integers $k,n\ge1$ we can deterministically construct in time polynomial in $k,n$ a length-$n$ word on at most $k$ letters in which every weak matching in every interval $I$ has length at most
$$
                          C|I|k^{-2/3}. \tag{1}
$$

Here is why it helps to allow repeated coordinates. We expand a recursively constructed word into blocks. A matching projects onto a monotone list of block pairs, which may reuse a block on just one side. Property (1) controls the projected list with equal block labels. For different labels the geometry of a single cell in [Bukh and Zhou's finite-field orders, §7](https://arxiv.org/pdf/1307.0088v3#page=13) bounds the contribution by two. For equal labels, a deterministic table controls the comparison unless the two table indices agree. A second word controls these coincidences. Splitting a plane into a sufficiently large constant number of pieces makes the recursive estimate contract.

## 2. From adjacent comparisons to weak matchings

First consider a list of matching pairs with **strictly** increasing coordinates, excluding identity pairs. Orient each pair with its earlier position first. Both coordinates remain strictly increasing: taking the pointwise minimum and maximum of two strictly increasing lists preserves strict increase.

Suppose adjacent substrings of combined length $m$ have LCS less than $\delta m$. If the first remaining oriented pair is $(a,b)$, take as a batch all remaining pairs with first coordinate less than $b$. Their second coordinates run from $b$ to some $d$; the batch is a common subsequence of $[a,b)$ and $[b,d+1)$. Its size is less than $\delta(d+1-a)$. The next batch has first second-coordinate greater than $d$. Therefore the batch after that starts beyond $d$. The spans of alternate batches are disjoint, so the total length of all spans inside $I$ is at most $2|I|$. The strict list thus has length at most $2\delta |I|$.

For an integer $p\ge2$ suppose the adjacent bound holds with $\delta=p^{-2}$. Any two equal letters at distance $d>0$ force $1<(d+1)/p^2$, so $d\ge p^2$. In a weak matching a step repeating the first coordinate must then increase the second by at least $p^2$. There are at most $|I|/p^2$ such steps and at most as many repeating the second. Keep the first pair and the pairs whose steps from their immediate predecessors increased both coordinates. The retained list is strictly increasing in both coordinates, so the preceding paragraph applies. In particular the original weak matching has length at most
$$
                            6p^{-2}|I|. \tag{2}
$$
The argument gives $4$ instead of $6$ as well. It never uses disjointness between the two sides.

## 3. A deterministic auxiliary word

For $p>2^{512}$ and any $N\ge1$ we need a length-$N$ word on $p^{32}$ symbols satisfying (2). We construct it in time polynomial in $N,p$. Use a product alphabet with two coordinates each of size $Q=p^{16}$. For two adjacent nonempty substrings of combined length $m$, put $h=\lceil m/p^2\rceil$. A witness consists of $h$ positions in each substring, paired in increasing order. If a substring is too short there is no witness. In one coordinate of independent uniform letters, the event that a specified witness matches has probability $Q^{-h}$ since all $2h$ positions are distinct. At most
$$
                       \binom mh^2\le(e p^2)^{2h}
$$
witnesses exist for these substrings. Let $H$ be the smallest positive integer with $p^H>N$.

### 3.1 Short witnesses

Use the first coordinate to forbid all matching witnesses with $h\le H$. Their list is polynomial in $N,p$: there are at most $N^3$ adjacent pairs of substrings and
$$
                  (e p^2)^{2H}\le p^{6H}\le(pN)^6.
$$
One can enumerate the subsets directly, discarding duplicate events if desired. Conditional on any partial assignment of letters, an already assigned conflicting pair gives event probability zero. Otherwise every pair not completely assigned contributes a factor $1/Q$, independently. This gives an exact polynomial-time partial-expectations oracle.

Use [Harris, Theorem 3.7(2)](https://arxiv.org/pdf/1909.08065v6#page=11), with slack parameter $1/4$ and $\lambda=1$. It suffices that at each variable the sum, over events using it, of the event probability to the power $3/4$ times $2^{\text{number of variables in the event}}$ is at most one. At fixed $h$ the combined interval has length $m\le hp^2$, so at most $(hp^2)^3$ choices of start, length and split can include a given variable. The sum is at most
$$
 \sum_{h=1}^H(hp^2)^3(e p^2)^{2h}(p^{-16h})^{3/4}2^{2h}
 \le p^6\sum_{h\ge1}h^3(36p^{-8})^h<1.
$$
For the last inequality use $h^3\le8^{h-1}$.

The theorem gives deterministic time polynomial in the number of events, number of variables, alphabet size and $2^{2H}$, all polynomial in $N,p$. Pad with unused variables up to $N+p$ so the oracle runtime is polynomial in the variable count alone. Here all event probabilities, their slack powers and conditional probabilities are rational powers of $1/p$ with integer exponents (or zero). In the resampling-table construction of [Harris, §3](https://arxiv.org/pdf/1909.08065v6#page=10) only polynomially many factors occur per probability product; the threshold search is dyadic. Sums and comparisons therefore have polynomial bit cost. If there are no short events, use any first coordinate.

### 3.2 Long witnesses

Use the second coordinate to forbid witnesses with $h>H$. Their total expected count in this coordinate is at most
$$
                       N^3(e^2p^{-12})^H<1
$$
since $p^H>N$. To compute this expectation after a partial assignment without enumerating all witnesses, fix the adjacent substrings and form the matrix $w_{ij}$ of conditional probabilities that position $i$ in the first agrees with position $j$ in the second. Each entry is $0$, $1$ or $1/Q$. Any particular increasing matching uses disjoint variables, so its probability is the product of its entries. Sum these products by
$$
 A_1(i,j)=w_{ij},\qquad
 A_s(i,j)=w_{ij}\sum_{a<i,\ b<j} A_{s-1}(a,b).
$$
Summing $A_h$ gives the expected count for this pair of substrings by conditioning on the last matched positions. Sum over the polynomially many adjacent pairs with $h>H$. Denominators divide $Q^N$ and the total number of candidates has polynomial bit length. Assign each next symbol so as not to increase the conditional expectation, trying all $Q$ values. The final count is a nonnegative integer less than one.

A length-$h$ common subsequence in the product word would give a forbidden witness in one of the coordinates. Thus all its adjacent comparisons have LCS strictly less than $m/p^2$, even when $m/p^2$ is integral. This proves (2) for the auxiliary word.

## 4. A deterministic table of orders

Fix
$$
 t=2^{30},\qquad p>2^{512}\ \text{prime},\qquad b=\lfloor p/t\rfloor .
$$
A **template** $z$ consists of $b$ permutations of $p$ symbols, one per slot. We construct $p^{32}$ templates such that for distinct entries $z,z'$,
$$
                  T(z,z'):=\sum_{j=0}^{b-1}L(z_j,z'_j)
                       \le8192 b p^{1/3}. \tag{3}
$$
Time polynomial in $p$ suffices.

### 4.1 Two comparisons of finite-field orders

For any odd prime $r$ use the letters $(x,y,z)\in\mathbb F_r^3$ and the forms
$$
 A_i=i^2x+iy+z,\qquad B_i=2ix+y\quad(i\in\mathbb F_r).
$$
Here the third coordinate $z$ is a field element, not a template. Write $[u]$ for the least nonnegative representative. Given permutations $\pi,\xi$ of the field elements, order the letters lexicographically by
$$
  \left(\operatorname{rank}_{\pi}(A_i),[B_i],\operatorname{rank}_{\xi}(x)\right).
$$
The map to $(A_i,B_i,x)$ is a bijection by solving for $y$ and then $z$.

* For different indices $i,i'$ a common subsequence visits at most $2r-1$ pairs of primary values: both primary ranks are nondecreasing and their sum increases at every change. In a cell $A_i=a$, $A_{i'}=a'$ put $d=i-i'$. Then
$$
        B_i=(a-a')/d+dx,\qquad B_{i'}=(a-a')/d-dx. \tag{4}
$$
The sum of the integer representatives takes at most two values because its residue is fixed. Each value contributes at most one letter: both representatives are nondecreasing in the cell, and $B_i$ determines the letter there. This gives at most two letters **per cell** and less than $4r$ in total, regardless of the two choices of primary and innermost orders.
* With the same index, the LCS is $rL(\pi,\pi')L(\xi,\xi')$. The distinct primary values used, in order, form a common subsequence of the primary orders. In each primary block the $r$ secondary values occur in the same order in both permutations, and the LCS in each secondary block is $L(\xi,\xi')$. The upper bound is attained by concatenating these optimal choices.

These are deterministic comparisons. The first is the cell argument of [Bukh–Zhou, proof of Theorem 6](https://arxiv.org/pdf/1307.0088v3#page=13), allowing arbitrary outer and inner orders.

### 4.2 A family on $r$ symbols

By Bertrand's postulate choose an odd prime $p^{1/3}\le r\le4p^{1/3}$. Build $r^{96}$ orders on $r$ symbols with pairwise LCS at most $4\sqrt r$. When adding an order, forbid common subsequences of length $h=\lceil4\sqrt r\rceil$ with every previous order. For a uniform new order the expected total number of witnesses is at most
$$
              r^{96}\binom rh/h!\le r^{96}(e^2/16)^h<1.
$$
Indeed, $r>2^{170}$, so $96\log r<\sqrt r$, and $e^2/16<e^{-1/2}$.

Build this order one symbol at a time by conditional expectations. For each old order assign its ranks $1,\ldots,r$ to the symbols. In the new prefix count increasing subsequences by length $j\le h$ and final rank $u$, including the empty subsequence at rank zero. This is a dynamic program: each new rank appends to the shorter subsequences ending at smaller ranks. For each such prefix subsequence let $a$ be the number of unused ranks greater than $u$. Its expected number of extensions to length $h$ in a uniform completion is
$$
                           \binom a{h-j}/(h-j)!,
$$
with the binomial coefficient zero if $a<h-j$. Each subset of the unused ranks occurs in increasing order with probability $1/(h-j)!$. Every witness has a unique prefix part. Sum over prefix subsequences and old orders and choose a next symbol not increasing the conditional expectation. At completion the integer number of witnesses is zero. All arithmetic has polynomial bit length, for example after clearing denominators with $h!$. The number of orders requested is a fixed power of $r$.

### 4.3 Combining the slots

Index the orders by the $r^{96}$ polynomials $f\in\mathbb F_r[X]$ of degree at most $95$, including zero. Call the corresponding order $\pi_f$. In slot $j=0,\ldots,b-1$ of template $z_f$ use the order from §4.1 with index $f(j\bmod r)$ and **both** primary and innermost orders equal to $\pi_f$. Restrict all these orders to a common fixed $p$-element subset of $\mathbb F_r^3$ and relabel by a fixed bijection. Restriction cannot increase LCS.

For $f\ne g$ the indices agree in at most $95\lceil b/r\rceil\le96b/r$ slots by the polynomial root bound and $b\ge95r$. Indeed $b\ge p/(2t)$ and $r\le4p^{1/3}$. A slot with unequal indices costs at most $4r$; one with equal indices costs at most $r(4\sqrt r)^2=16r^2$. Consequently
$$
 T(z_f,z_g)\le4br+(96b/r)16r^2
                =1540br\le6160 b p^{1/3}.
$$
Since $r^{96}\ge p^{32}$, the first $p^{32}$ entries give (3).

## 5. The recursive word

Prove Theorem 3 by strong induction on $k$ at all lengths. With $t=2^{30}$ as above, fix
$$
                         k_0=C=2^{1600}.
$$
For $k\le k_0$ use any word: the sum of the coordinates in a weak matching increases strictly, so the length is at most $2|I|-1$, and $Ck^{-2/3}\ge2$.

Let $k>k_0$. Apply Bertrand's postulate to $\lfloor(k/16)^{1/3}\rfloor$ and choose a prime $p$ strictly between this integer and twice it. Thus
$$
             p>2^{512},\qquad 2p^3\le k<16p^3,\qquad
             p^{-2}\le32k^{-2/3}. \tag{5}
$$
Put
$$
 b=\lfloor p/t\rfloor,\quad M=t p^2,\quad L_0=p b,\quad N=\lceil n/L_0\rceil .
$$
We have $M<k$ and $b\ge p/(2t)$. Recursively construct a word of length $N$ satisfying (1) with $M$ in place of $k$. Its alphabet consists of labels
$$
       (i,a,g)\in\mathbb F_p\times\mathbb F_p\times\{0,\ldots,t-1\}.
$$
Also construct the length-$N$ auxiliary word of §3 on the indices of the table of §4. At each of the $N$ positions use its label and its designated template to build the following block.

### 5.1 Blocks and comparisons

Use $A_i,B_i$ from §4.1, now over $\mathbb F_p$. The block of label $(i,a,g)$ lists the letters in $\mathbb F_p^3$ satisfying
$$
                 A_i=a,\qquad gb\le[B_i]<(g+1)b.
$$
The final $p-tb$ possible secondary values are unused. List the $b$ secondary values in increasing order. For the value $gb+j$, list the $p$ possible $x$ values in the order given by slot $j$ of the template. There is exactly one letter per choice of $x$ and $B_i$. The block has length $L_0$ and contains no repeated letter.

* **Different labels.** With the same $i$, different labels have disjoint sets of letters. With distinct indices every common letter is in a single primary cell, so (4) gives at most two matches. This uses no assumption on the templates.
* **Identical labels.** The LCS of the blocks equals $T(z,z')$, since every common letter has the same secondary value on both sides and the slot subsequences concatenate. Distinct table indices therefore cost at most (3); equal table indices cost at most $L_0$.

Concatenate the blocks and tag each letter by the parity of its block position. This uses at most $2p^3\le k$ symbols and cannot increase any comparison. Verify (1) on the concatenation before taking its length-$n$ prefix.

### 5.2 Interval estimate

Consider a nonempty weak matching in an interval $I$. A pair cannot lie in one block, which has distinct letters, or in adjacent blocks, whose tags differ. Thus $I$ contains a whole intervening block and $|I|\ge L_0$. The block positions meeting $I$ form an interval $J$ with
$$
                      |J|\le |I|/L_0+2\le3|I|/L_0.
$$
Project the matching to ordered pairs of block positions, suppressing repetitions. Repetitions of the same pair are consecutive by monotonicity. This gives fewer than $2|J|$ distinct ordered pairs of different positions, nondecreasing in both coordinates. Within a fixed block pair the original coordinates increase strictly: a repeated coordinate would have a unique partner in the other block, contradicting distinctness of the original pairs. Hence the number of matches contributed by one block pair is at most the LCS of the two untagged blocks.

1. Different labels contribute at most $4|J|$ in total.
2. Pairs with equal labels form a weak matching in the recursive word, so number at most $C|J| M^{-2/3}$. Charge $8192 b p^{1/3}$ to each.
3. Pairs with equal table indices form a weak matching in the auxiliary word, so number at most $6p^{-2}|J|$ by (2). Charge $L_0$ additionally to each. This covers the exceptional comparisons in the preceding step even if the two kinds of equality coincide.

No independence between the two words is required. The ratio of matching length to $|I|$ is bounded by
$$
 \begin{aligned}
 \frac3{L_0}\left(4+C M^{-2/3}8192 b p^{1/3}+6p^{-2} L_0\right)
 &\le (24t+24576 C t^{-2/3}+18)p^{-2}\\
 &\le \big(32(24t+18)+(3/4)C\big)k^{-2/3}\\
 &\le C k^{-2/3}.
 \end{aligned} \tag{6}
$$
Here $32\cdot24576\, t^{-2/3}=3/4$ and $32(24t+18)<C/4$. The factor $t^{-2/3}$ is the gain from splitting the primary planes into disjoint pieces. Every prefix inherits (1), completing the induction.

### 5.3 Running time

Integer roots and trial division suffice to choose all parameters and primes. At each stage the table, auxiliary word and blocks take time polynomial in the current $k,n$. The length $N$ in the single recursive call does not increase and its alphabet size strictly decreases. There are at most $k$ stages. All exponents and cutoffs above are absolute constants; the algorithm is polynomial in $k,n$, not intended as a practical implementation.

## 6. Consequences and sharpness

Choose $k=\lceil(4C/\epsilon)^{3/2}\rceil$. A common subsequence of two adjacent substrings gives a weak matching in their union. Its length is at most $\epsilon/4$ times their combined length by (1), giving the strict synchronization inequality. For rational $\epsilon$ the ceiling can be evaluated by integer comparisons after squaring, so the stated polynomial running time follows. Over the same finite alphabet, a diagonal subsequence of arbitrarily long words gives an infinite word satisfying every finite interval test.

The paired positions of twins also form a weak matching, giving the upper bound in Corollary 2. For clarity, the lower bound of [Bukh–Zhou, Theorem 3 and §2](https://arxiv.org/pdf/1307.0088v3#page=3) is
$$
 \operatorname{LT}(k,n)\ge
                 3^{-4/3}n k^{-2/3}-3^{-1/3}k^{1/3}. \tag{7}
$$
Here is their argument. In each full block of $3k$ positions let $c_u$ count symbol $u$. Distribute $\lfloor c_u/3\rfloor$ copies to each of three disjoint subsequences. Their common length is $m=\sum_u\lfloor c_u/3\rfloor\ge k/3$. Number copies of each symbol separately in each subsequence to get three permutations of the same $m$ letters. Some pair has LCS at least $m^{1/3}$ by [Beame–Huynh-Ngoc, Lemma 5.9](https://eccc.weizmann.ac.il/report/2008/024/download/#page=15): attach to every letter its three pairwise ending lengths, meaning the longest common subsequence ending at that letter for each pair. Two letters occur in the same relative order in two permutations, so those two ending lengths in that pair differ. Thus the triples are distinct and the product of the three LCS lengths is at least $m$. Erase the copy numbers to obtain twins. Concatenating across $\lfloor n/(3k)\rfloor$ full blocks gives (7).

For fixed $k$, $\operatorname{LT}(k,n)$ is superadditive in $n$ by concatenating twins in a prefix and suffix. Its ratio to $n$ is bounded above by $1/2$, hence has a limit by Fekete's lemma. The upper bound and (7) give the stated order as $k\to\infty$.

Finally, by the strict-list argument in §2 with $\delta=\epsilon/2$, every twin in an $\epsilon$-synchronization string has length at most $\epsilon n$. Applying (7) and letting $n\to\infty$ at fixed admissible alphabet size $k$ gives $3^{-4/3} k^{-2/3}\le\epsilon$. This recovers the lower order for Theorem 1 as in [Cheng et al., §5](https://arxiv.org/pdf/1803.03530#page=21). $\square$

## Reproducibility

The proof describes a deterministic algorithm and establishes its bounds without a computational search or numerical premise. No execution is required for the theorem.
