# Concise numbers of labeled graph realizations

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r239.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Let $d(k)$ be the minimum $n$ such that some list $(d_1,\ldots,d_n)$ has exactly $k$ simple graph realizations on the fixed vertex set $\{1,\ldots,n\}$ with $\deg(i)=d_i$. Graphs are **labeled**: we count edge sets, not isomorphism classes.

**Theorem.** For every integer $k\ge2$,

$$
d(k)=O(\log k\, (1+\log\log k)).
$$

This proves Chan and Pak's Conjecture 6.3 [1], also discussed by Pak in July 2026 [2]. All realizations in the construction are connected split graphs. The same argument realizes $k$ as the number of binary matrices with fixed row and column sums and $O(\log k\, (1+\log\log k))$ rows and columns in total. This binary result **does not** settle the separate nonnegative-integer contingency table problem [1, Conjecture 5.30].

The proof is existential. We use the familiar correspondence between the subtractive Euclidean algorithm and words in two triangular matrices. Kravitz and Sah [4] used this strategy to prescribe linear-extension counts of width-two posets; see also Chan and Pak [5]. What is needed here is a realization of every such word by **binary margins and prescribed graph degrees**. This is not a claim about deterministic polynomial-time construction from binary input.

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

Aistleitner, Borda and Hauke [3, Corollary 2] give, for **every** integer $k\ge3$, some reduced $a/k$ with
$$
S(a/k)\le (12/\pi^2)\log k\log\log k+O(\log k).
$$
The lemma proves the theorem; use the empty word for $k=2$. For $k=1$ take a single edge (the $1\times 1$ matrix with sole entry 1).

### An elementary proof of the size estimate

Here is a self-contained alternative to the use of [3], following the prime-factor strategy of [4, §4]. It is enough to build short words for primes: insert a letter $J$ between the words for consecutive prime factors, including repeated factors. Indeed,
$$
F(uJv)=F(u)F(v)
$$
because $J=(1,1)^{\mathsf T}(1,1)$.

For a prime $p$, consider $1\le a<p$. A partial quotient $A$ of $a/p=[0;a_1,\ldots,a_s]$ following the convergent $b/q$ satisfies

$$
1\le |qa-pb|\le \frac{p}{Aq},\qquad 1\le q<p.
$$

This follows by writing $a/p=(b x+b')/(q x+q')$ with $x\ge A$ the remaining complete quotient, $b'/q'$ the previous convergent, and $|bq'-b'q|=1$ (using $1/0$ before $0/1$). The denominators $q$ increase strictly except for a possible initial repetition of 1.

Fix $q$ and an integer threshold $t\ge1$. If $A\ge t$, then the nonzero residue $qa$ modulo $p$ is within distance $p/(tq)$ of zero. Since $q$ is invertible modulo $p$, at most $2p/(tq)$ numerators satisfy this. Counting the possible repetition twice and summing over $q$, the total number of occurrences of partial quotients at least $t$ over all numerators is at most
$$
\frac{4p}{t}\sum_{q=1}^{p-1}\frac1q\le\frac{4p(1+\log p)}t.
$$
Set $B=\lceil16(1+\log p)\rceil$. Fewer than $p/4$ numerators have any partial quotient exceeding $B$. Thus at least $p/4$ numerators remain, even when $p=2$. On the remaining set $G$ we have
$$
\sum_{a\in G} S(a/p)
\le 4p(1+\log p)\sum_{t=1}^B\frac1t
=O(p\log p\,(1+\log\log p)).
$$
So the prime $p$ admits a word of length $O(\log p\,(1+\log\log p))$. If $k=\prod_i p_i$, the sum of the $\log p_i$ is $\log k$ and the number of inserted letters is at most $\log_2 k$. Thus the same order of word length holds for every $k\ge2$.

## Replay

The [script](checks/verify.py) checks 304 words (length at most seven and at most eleven constructed vertices) by independent labeled enumeration of graph and binary-table realizations. See [replay instructions and output](checks/REPLAY.md). These finite checks are not used in the proof.

## References

1. S. H. Chan and I. Pak, [*Computational complexity of counting coincidences*](https://doi.org/10.1016/j.tcs.2024.114776), Theoretical Computer Science **1015** (2024), 114776. [Conjecture 6.3](https://arxiv.org/pdf/2308.10214#page=17).
2. I. Pak, [Lecture slides, July 22, 2026, p. 61](https://lpc2026.conf.tuwien.ac.at/pdf/slides/pak.pdf#page=61).
3. C. Aistleitner, B. Borda and M. Hauke, [*On the distribution of partial quotients of reduced fractions with fixed denominator*](https://doi.org/10.1090/tran/9065), Transactions of the American Mathematical Society **377** (2024), 1371–1408. [Corollary 2](https://arxiv.org/pdf/2210.14095#page=3).
4. N. Kravitz and A. Sah, [*Linear extension numbers of $n$-element posets*](https://arxiv.org/pdf/1906.06036#page=9), Proposition 4.1 and §4.2.
5. S. H. Chan and I. Pak, [*Linear extensions and continued fractions*](https://arxiv.org/pdf/2401.09723#page=2), §1, especially Theorem 1.6.
