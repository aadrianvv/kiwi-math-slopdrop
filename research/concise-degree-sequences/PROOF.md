# Concise numbers of labeled graph realizations

*Research draft, 13 December 2026. For independent review.*

Let $d(k)$ be the minimum $n$ such that some list $(d_1,\ldots,d_n)$ has exactly $k$ simple graph realizations on the fixed vertex set $\{1,\ldots,n\}$ with $\deg(i)=d_i$. Graphs are **labeled**: we count edge sets, not isomorphism classes.

**Theorem.** For every integer $k\ge2$,

$$
d(k)=O(\log k\, (1+\log\log k)).
$$

This proves Chan and Pak's Conjecture 6.3 [1], also discussed by Pak in July 2026 [2]. All realizations in the construction are connected split graphs. The same argument realizes $k$ as the number of binary matrices with fixed row and column sums and $O(\log k\, (1+\log\log k))$ rows and columns in total. This binary result **does not** settle the separate nonnegative-integer contingency table problem [1, Conjecture 5.30].

A self-contained estimate gives $d(k)=O(\log^2 k)$, already sufficient for the conjecture. The displayed estimate uses a theorem of Aistleitner, Borda and Hauke [3]. Taking the prime-denominator theorem in Shkredov's preprint [4] as input sharpens this to the optimal worst-case bound

$$
\max_{1\le k\le K}d(k)=\Theta(\log K).
$$

The answer to the conciseness question itself does not rely on [4]. These are existence statements, not claims about deterministic polynomial-time construction from $k$ in binary.

## 1. The matrix word

Use the matrices

$$
L=\begin{pmatrix}1&0\\1&1\end{pmatrix},\qquad
U=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
J=\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$

For a word $w$ in these letters, write $M(w)$ for its matrix product in order, and put $F(w)=(1,1)M(w)(1,1)^{\mathsf T}$. In particular $F(\varnothing)=2$.

## 2. Binary margins and simple graph degrees

**Lemma.** For each word $w$, there are binary margins with exactly $F(w)$ labeled matrices and a labeled degree list with exactly $F(w)$ simple graph realizations. The total number of rows and columns, equal to the vertex count, is $|w|+4+3j$ where $j$ counts the letters $J$.

**Proof.** First suppose $w$ has only $L,U$. Write

$$
LwL=L^{a_1}U L^{a_2}U\cdots U L^{a_q}.
$$

Zero internal exponents are allowed. Use $q+1$ columns and, for each $h\in[q]$, use $a_h$ rows of sum $h$. The number of rows plus columns is $|w|+4$.

Begin with the binary matrix having each row's ones in its first $h$ positions. Keep its row sums. From its column sums subtract one in the first position and add one in the last. For a matrix with the new margins and any cut $i$ between columns $i$ and $i+1$, the total number of ones in its first $i$ columns falls short of that in the starting matrix by exactly one. Each individual row shortfall is nonnegative.

In a changed row of sum $h$ the shortfall at cut $h$ is positive, hence exactly one. Thus one 1 moves from a column $u\le h$ to a column $v>h$. This row contributes one to the shortfall exactly at the cuts $[u,v-1]$. It follows that the changed rows tile the $q$ ordered cuts by intervals. Conversely, for each tile $[u,v-1]$, choose any row of sum $h$ in that interval and move its 1 from $u$ to $v$. The tiles have disjoint sets of eligible rows, so there is no conflict. The prescribed shortfalls give exactly the prescribed column sums by differencing. This is a bijection.

Let $T_i$ count the weighted tilings of the first $i$ cuts, where an interval receives weight $\sum_h a_h$ over its members. Set $T_0=1$, $S_i=\sum_{h=0}^i T_h$. By the final tile,

$$
T_i=\sum_{b=1}^{i}T_{b-1}\sum_{h=b}^{i}a_h .
$$

Thus $T_1=a_1$, $S_1=1+a_1$, and for $i\ge2$ we have

$$
T_i=T_{i-1}+a_i S_{i-1},\qquad S_i=S_{i-1}+T_i.
$$

In particular $(T_1,S_1)=(0,1)L^{a_1}U$ and each subsequent step right multiplies by $L^{a_i}U$. Therefore

$$
T_q=(0,1)L M(w)L U (1,0)^{\mathsf T}=F(w).
$$

All prescribed row and column sums are positive: $a_1,a_q\ge1$ and there are at least two rows.

For a general word, $F(uJv)=F(u)F(v)$ since $J=(1,1)^{\mathsf T}(1,1)$. Split at each $J$, retaining empty subwords. To multiply the numbers of realizations of two margins, put their matrices in diagonal blocks, a full block of ones above the diagonal, and zeros below it. Prescribe the resulting margins. The sum of the first block's row sums minus the sum of its column sums equals the number of cells above the diagonal blocks. This forces both off-diagonal blocks, so the two factors are independent. Sizes add, giving $|w|-j+4(j+1)=|w|+4+3j$.

Finally take one vertex per row and one per column. For $r$ rows, prescribe degree $r-1$ plus the row sum at each row vertex and degree equal to the column sum at each column vertex. The total degree of the row vertices minus that of the column vertices is $r(r-1)$. This equals twice the number of edges within the row set minus twice the number within the column set. Hence the row vertices form a clique and the column vertices an independent set. The edges between them give exactly the desired binary matrices. Every column vertex has positive degree, so all realizations are connected. $\square$

## 3. Representing integers

For $k\ge2$ and $0<a<k$ with $\gcd(a,k)=1$, let $S(a/k)$ be the sum of the partial quotients of the ordinary finite continued fraction of $a/k$. Starting at $(k,a)$, subtract the smaller entry from the larger until reaching $(1,1)$. This takes $S(a/k)-1$ subtractions: Euclidean division groups consecutive subtractions, omitting the very last subtraction to zero. The first subtraction gives $(k-a,a)$. Reversing the remaining subtractions amounts to starting at $(1,1)$ and right multiplying by $L$ or $U$ at each step. This gives a word $w$ with

$$
|w|=S(a/k)-2,\qquad F(w)=k.
$$

By [3, Corollary 2], there exists a reduced fraction $a/k$ with $S(a/k)=O(\log k\, (1+\log\log k))$ for every $k\ge3$. The lemma proves the theorem; use the empty word for $k=2$. For $k=1$ take a single edge.

Two further estimates use the identity

$$
F(uJv)=F(u)F(v),
$$

since $J=(1,1)^{\mathsf T}(1,1)$. It suffices to find short words for **prime** values and concatenate them with a single $J$ between consecutive prime factors, including multiplicities.

### An elementary bound

For a prime $p$, consider $1\le a<p$. A partial quotient $A$ of $a/p=[0;a_1,\ldots,a_s]$ following the convergent $b/q$ satisfies

$$
1\le |qa-pb|\le \frac{p}{Aq},\qquad 1\le q<p.
$$

This follows by writing $a/p=(b x+b')/(q x+q')$ with $x\ge A$ the remaining complete quotient, $b'/q'$ the previous convergent, and $|bq'-b'q|=1$ (using $1/0$ before $0/1$). The denominators $q$ increase strictly except for a possible initial repetition of 1.

Fix $q$ and an integer threshold $t\ge1$. If $A\ge t$, then $qa$ modulo $p$ must lie within distance $p/(tq)$ of zero. Since $q$ is invertible modulo $p$, this permits at most $2p/(tq)$ numerators. Counting the possible repetition twice and summing thresholds gives

$$
\sum_{a=1}^{p-1} S(a/p)
\le 4p\sum_{q=1}^{p-1}\frac1q\sum_{t=1}^{p}\frac1t
=O(p\log^2 p).
$$

Thus some word for $p$ has length $O(\log^2 p)$. For $k=\prod_i p_i$ the joined word has length $O(\sum_i\log^2 p_i)=O(\log^2 k)$. This proves $d(k)=O(\log^2 k)$ without any distribution theorem for continued fractions.

### The sharp worst-case scale using prime denominators

Shkredov [4, Corollary 1] states that for every prime $p$ one can take a reduced $a/p$ with uniformly bounded partial quotients. The denominators of the convergents grow at least as fast as Fibonacci numbers, so such a fraction has $S(a/p)=O(\log p)$. Joining the prime words gives length $O(\sum_i\log p_i)=O(\log k)$, hence $d(k)=O(\log k)$ with this input.

Conversely, permuting a degree list preserves its number of labeled realizations. On $n$ vertices there are at most $\binom{2n-1}{n}<4^n$ sorted lists of possible degrees. Thus covering all values through $K$ requires $\Omega(\log K)$ vertices in the worst case.

## Replay

The [script](verify-concise-degrees.py) checks 304 words (length at most seven and at most eleven constructed vertices) by independent labeled enumeration of graph and binary-table realizations.

## References

1. S. H. Chan and I. Pak, [*Computational complexity of counting coincidences*](https://doi.org/10.1016/j.tcs.2024.114776), Theoretical Computer Science **1015** (2024), 114776. [Conjecture 6.3](https://arxiv.org/pdf/2308.10214#page=17).
2. I. Pak, [Lecture slides, July 22, 2026, p. 61](https://lpc2026.conf.tuwien.ac.at/pdf/slides/pak.pdf#page=61).
3. C. Aistleitner, B. Borda and M. Hauke, [*On the distribution of partial quotients of reduced fractions with fixed denominator*](https://doi.org/10.1090/tran/9065), Transactions of the American Mathematical Society **377** (2024), 1371–1408. [Corollary 2](https://arxiv.org/pdf/2210.14095#page=3).
4. I. D. Shkredov, [*On some results of Korobov and Larcher and Zaremba's conjecture*](https://arxiv.org/pdf/2603.14116v2#page=2), 2026 preprint, Corollary 1.
