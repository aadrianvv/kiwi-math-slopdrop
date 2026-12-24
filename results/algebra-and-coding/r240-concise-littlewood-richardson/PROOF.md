# Concise Littlewood–Richardson coefficients

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r240.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Write $c_{\lambda\mu}^{\nu}$ for the coefficient of $s_\nu$ in $s_\lambda s_\mu$. Let $m(k)$ be the minimum size $|\nu|$ of partitions realizing $c_{\lambda\mu}^{\nu}=k$.

**Theorem.** For every integer $k\ge2$,

$$
m(k)=O\big((\log k)^2(1+\log\log k)^2\big).
$$

This proves Chan and Pak's unary conciseness conjecture [1, Conjecture 6.7], also stated by Pak in July 2026 [2]. The construction uses only triples satisfying

$$
\nu=\lambda+\mu-e_1+e_n
$$

in $n$ rows.

The proof is existential. We use the familiar correspondence between the subtractive Euclidean algorithm and words in two triangular matrices. Kravitz and Sah [4] used this strategy to prescribe linear-extension counts of width-two posets; see also Chan and Pak [5]. The new step here is a **tableau rule realizing every such word**, with a quadratic cost in word length for the unary size. This is not a claim about deterministic polynomial-time construction from binary input.

## 1. A two-state Littlewood–Richardson rule

Use the matrices

$$
L=\begin{pmatrix}1&0\\1&1\end{pmatrix},\qquad
U=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
J=\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$

For a word $w$ in these letters, write $M(w)$ for its matrix product in order, and put $F(w)=(1,1)M(w)(1,1)^{\mathsf T}$. In particular $F(\varnothing)=2$.

**Lemma.** For every word $w$ of length $n-3$, $n\ge3$, there are partitions $\lambda,\mu,\nu$ as above with $|\nu|\le n(n+1)$ and

$$
c_{\lambda\mu}^{\nu}=F(w).
$$

**Construction.** Start with $\lambda_n=\mu_n=1$. At each boundary between rows $i-1$ and $i$ for $2\le i\le n$, let the gaps $(\lambda_{i-1}-\lambda_i,\mu_{i-1}-\mu_i)$ be

* $(0,1)$ for $L$,
* $(1,0)$ for $U$,
* $(1,1)$ for $J$.

Read **$JwJ$** from top to bottom at these $n-1$ boundaries. Both $\lambda$ and $\mu$ are partitions with each $i$th part at most $n+1-i$. The two outside gaps ensure that $\nu=\lambda+\mu-e_1+e_n$ is a partition containing $\lambda$.

**Proof.** Apply the Littlewood–Richardson rule to tableaux of skew shape $\nu/\lambda$, content $\mu$, with rows weakly increasing, columns strictly increasing and the right-to-left, top-to-bottom reading word ballot. Thus in every prefix the count of $j$ is at least that of $j+1$ for every $j$.

Every entry in row $i$ is at most $i$: the rightmost entry is read first, so induction and the ballot condition give this bound. For each $i<n$ the first $i$ rows have size $\sum_{j\le i}\mu_j-1$. Consequently there is precisely **one missing copy** among labels $1,\ldots,i$ after these rows. Call its label the deficit.

The first row consists of $\mu_1-1$ ones and leaves deficit $1$. For each internal row $i=2,\ldots,n-1$ there are just two possible states:

* **0.** Fill with $\mu_i$ copies of $i$, leaving the previous deficit unchanged.
* **1.** Put the previous deficit in the leftmost box, followed by $\mu_i-1$ copies of $i$. The new deficit is $i$.

Row $n$ necessarily contains the previous deficit and $\mu_n$ copies of $n$. All these choices determine the rows uniquely. We now check their full compatibility.

For $3\le i\le n-1$, if $\mu_{i-1}=\mu_i$, then a transition $1\to0$ is forbidden: only $\mu_{i-1}-1$ copies of $i-1$ have appeared when the $\mu_i$ copies of $i$ are read. This is the only ballot obstruction. Indeed, the previous count of $i-1$ is $\mu_{i-1}$ in state 0 and $\mu_{i-1}-1$ in state 1. After the copies of $i$, restoring a missing label cannot violate ballotness: if that label is $j>1$, all $\mu_{j-1}\ge\mu_j$ copies of its predecessor have already appeared.

For column strictness, only the leftmost box of a state-1 row needs checking. If $\lambda_{i-1}>\lambda_i$, there is no box immediately above it in the skew shape. If $\lambda_{i-1}=\lambda_i$, the previous row's leftmost entry lies directly above it. In previous state 0 that entry is $i-1$ and the deficit is smaller, so $0\to1$ is forbidden. In previous state 1 the entry above is less than $i-1$ and the new box contains $i-1$, so this transition is allowed.

At the first and last boundaries both gaps are positive. Thus either state in row 2 is allowed after row 1, and the prescribed final row is allowed after either state, including for the ballot check on its $\mu_n$ copies of $n$. All tableaux are therefore counted exactly by the stated product: with row and column indices 0 and 1, the three types of internal boundary have transition matrices $L,U,J$, respectively. $\square$

## 2. Representing integers

For $k\ge2$ and $0<a<k$ with $\gcd(a,k)=1$, let $S(a/k)$ be the sum of the partial quotients of the ordinary finite continued fraction of $a/k$. Starting at $(k,a)$, subtract the smaller entry from the larger until reaching $(1,1)$. This takes $S(a/k)-1$ subtractions: Euclidean division groups consecutive subtractions, omitting the very last subtraction to zero. The first subtraction gives $(k-a,a)$. Reversing the remaining subtractions amounts to starting at $(1,1)$ and right multiplying by $L$ or $U$ at each step. This gives a word $w$ with

$$
|w|=S(a/k)-2,\qquad F(w)=k.
$$

Aistleitner, Borda and Hauke [3, Corollary 2] give, for **every** integer $k\ge3$, some reduced $a/k$ with
$$
S(a/k)\le (12/\pi^2)\log k\log\log k+O(\log k).
$$
The lemma now proves the theorem; use the empty word for $k=2$. For $k=1$ take $c_{(1),(1)}^{(2)}=1$.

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

The accompanying [script](checks/verify.py) performs an independent cell-by-cell Littlewood–Richardson enumeration without the two-state rule. It checks all 364 words over $L,U,J$ of length at most five and a realization of each integer from 2 through 40. See [replay instructions and output](checks/REPLAY.md). These finite checks are not used in the proof.

## References

1. S. H. Chan and I. Pak, [*Computational complexity of counting coincidences*](https://doi.org/10.1016/j.tcs.2024.114776), Theoretical Computer Science **1015** (2024), 114776. [Conjecture 6.7](https://arxiv.org/pdf/2308.10214#page=19).
2. I. Pak, [Lecture slides, July 22, 2026, pp. 63–64](https://lpc2026.conf.tuwien.ac.at/pdf/slides/pak.pdf#page=64).
3. C. Aistleitner, B. Borda and M. Hauke, [*On the distribution of partial quotients of reduced fractions with fixed denominator*](https://doi.org/10.1090/tran/9065), Transactions of the American Mathematical Society **377** (2024), 1371–1408. [Corollary 2](https://arxiv.org/pdf/2210.14095#page=3).
4. N. Kravitz and A. Sah, [*Linear extension numbers of $n$-element posets*](https://arxiv.org/pdf/1906.06036#page=9), Proposition 4.1 and §4.2.
5. S. H. Chan and I. Pak, [*Linear extensions and continued fractions*](https://arxiv.org/pdf/2401.09723#page=2), §1, especially Theorem 1.6.
