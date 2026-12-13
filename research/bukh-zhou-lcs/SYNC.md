# Synchronization strings over a subquadratic alphabet

**Update:** The [stronger common construction](APPLICATIONS.md) improves the exponent here; this version is retained for comparison.

Companion application of the Bukh–Zhou counterexample and the twins
construction. Research draft, 13 December 2026; proposed proof,
pending independent review.

## 1. Statement

An $\epsilon$-synchronization string $S$ satisfies
$$
 \operatorname{ED}(S[i,j),S[j,k))>(1-\epsilon)(k-i)
                 \qquad(0\le i<j<k\le |S|),
$$
where edit distance counts insertions and deletions. Equivalently, the
two adjacent words have longest common subsequence length less than
$\epsilon(k-i)/2$.

**Theorem.** For every $0<\epsilon<1$ there are $\epsilon$-synchronization
strings of arbitrary length, including an infinite string, over an
alphabet of size
$$
 \boxed{O\!\left(\epsilon^{-(1+2/\sqrt5)}\right)},\qquad
 1+2/\sqrt5=1.894427\ldots . \tag{S}
$$
This is an existence result. For the small-$\epsilon$ problem it improves
the exponent $2$ in
[Cheng, Haeupler, Li, Shahrasbi and Wu](https://arxiv.org/abs/1803.03530).
It does not close the gap to their lower bound with exponent $3/2$.
The distinct question of the smallest alphabet for **some** constant
$\epsilon<1$ is addressed by [Xu et al.](https://arxiv.org/abs/2609.04122).

We show more: for every contiguous interval $I$ in the constructed word,
any increasing self-matching of $S[I]$ has fewer than
$\epsilon |I|/2$ nonidentity pairs when $|I|>0$. An increasing
self-matching means a list of pairs $(u,v)$ in $I^2$ of equal symbols
with both coordinates strictly increasing along the list. We impose
no disjointness between the sets of first and second coordinates.

## 2. A simultaneous local alignment lemma

Let $\mu$ be a distribution on a finite label set. Suppose a finite
collection of symmetric relations $R$ has bounds $0<\rho_R\le1$ with
$$
 \Pr_{Z\sim\mu}(R(z,Z))\le\rho_R
       \quad(z\in\operatorname{supp}\mu),\qquad
 \sum_R\sqrt{\rho_R}\le B .
$$
Relations of probability zero can be ignored. Then there exists a
constant $D$ depending only on $B$ such that, for every $N$, we can
choose labels $Z_1,\ldots,Z_N$ from the support so that simultaneously:

* For every interval $J\subseteq[N]$ of consecutive integers and every
  relation $R$, any list of distinct ordered pairs $(a,b)\in J^2$ with
  $a\ne b$, both coordinates **nondecreasing** along the list, and
  $R(Z_a,Z_b)$ for all pairs, has length at most
  $D|J|\sqrt{\rho_R}$.

**Proof.** Sample $N$ labels independently from $\mu$. For every
nonempty list satisfying the deterministic pair and ordering conditions,
let $v$ be the size of its support (the union of the two sets of indices),
and let $\ell$ be the length of the smallest interval containing that
support. Write $m$ for the list length, so $2\le v\le\ell$ and $m<2v$.
For each relation $R$ keep as bad events only the lists satisfying
$m>D\ell\sqrt{\rho_R}$; the event is that all their pairs satisfy $R$.
It suffices to avoid these events, since passage to the smallest interval
can only lower the allowed bound. Each event has probability at most
$\rho_R^{v/2}$ by the spanning-forest argument of the twins proof:
the undirected graph of the pairs has no isolated vertices, hence a
spanning forest with at least $v/2$ edges. Expose one new label per
forest edge after exposing the root labels.

Use the dependency graph in which two events are adjacent if their
supports meet. Give each event the weight $x=(2\sqrt{\rho_R})^v$.
For fixed $R,v$ and a fixed index $a$ in the support, the other $v-1$
indices lie at distance less than $2v/(D\sqrt{\rho_R})$ from $a$.
The number of possible support sets is at most
$$
 \left(\frac{4ev}{(v-1)D\sqrt{\rho_R}}\right)^{v-1}
 \le\left(\frac{8e}{D\sqrt{\rho_R}}\right)^{v-1}.
$$
For each set, at most $16^v$ lists are possible, by taking a subset
of a unit northeast path on the compressed $v\times v$ grid. Thus
the sum of weights of all bad events containing a fixed index is at most
$$
 \sum_R\sum_{v\ge2}32\sqrt{\rho_R}(256e/D)^{v-1}.
$$
Choose $D$ large enough depending only on $B$ that this is at most
$1/4$. In particular each weight is at most $1/4$. For an event with
$v$ indices the product of $1-x'$ over its neighbours is at least
$\exp(-2v/4)\ge2^{-v}$ since $\log(1-z)\ge-2z$ for $0\le z\le1/2$.
The event probability is at most $x\,2^{-v}$, so the asymmetric
Lovász local lemma gives positive probability of avoiding all bad events.
Only actual entries of the support were used in the dependency graph,
not every index between the first and last. This completes the proof.

## 3. Application to the permutation blocks

Use the distribution of a full permutation block, including its index,
from §3 of the [companion twins proof](TWINS.md). Thus for a large prime $p$ the block
length is $k_0=p^2s\asymp p^{2+\lambda}$, where
$\lambda=\tfrac12-(3-\sqrt5)/2>0$. Take the sparse set $X$ supplied by
§6 of that proof. Use the following relations on two block labels:

1. Same index, with bound $\rho=1/p$.
2. Same index and common subsequence length exceeding $D_0p^{3/2}$,
   with bound $\rho=p^{-1}e^{-\sqrt p}$ from the conditional
   exponential estimate in §3 of the twins proof ($D_0$ is its
   absolute threshold constant).
3. Different indices $i,j$ and $H_X(i-j)\ge 2^h$, for all nonnegative
   integers $h$ with $2^h\le s$. Here the bounds are
   $\rho_h=\Pr_{d\in\mathbb F_p^\times}(H_X(d)\ge 2^h)$.

The hypotheses of the lemma hold with an absolute $B$ since
$\sum_h2^h\sqrt{\rho_h}=O(1)$. Choose the sequence of block labels
given by the lemma. For **every** interval of $m$ blocks and every
monotone list of distinct ordered pairs of different block positions
in it, the sum of the common subsequence lengths over these pairs
is at most
$$
 Dm\left(D_0p^{3/2}/\sqrt p
            + k_0 p^{-1/2} e^{-\sqrt p/2}
            + \sum_h 4p\,2^{h+1}\sqrt{\rho_h}\right)
 \le C_1 m p . \tag{1}
$$
Indeed, the first two charges cover pairs of like index, and the last
charges cover pairs of unlike indices by the deterministic bound
$L\le4pH_X(i-j)$. Intersecting a monotone list with any relation always
gives a list to which the lemma applies.

## 4. From blocks to intervals of letters

Concatenate these blocks, adding to each symbol one bit giving the parity
of its block position. This doubles the alphabet size and cannot create
new matches. Inside any interval $I$ consider a self-matching and discard
its identity pairs. Each remaining pair lies in different blocks because
each block is a permutation. It cannot lie in adjacent blocks because
of the parity bit. Thus if any such match exists, $I$ contains at least
one entire intervening block, so $|I|\ge k_0$. The number of blocks
meeting it is at most $|I|/k_0+2\le3|I|/k_0$.

Recording the block pairs along the matching and suppressing repetitions
gives a monotone list of distinct pairs of different block positions.
Each pair contributes at most the common subsequence length of its
two underlying blocks. By (1), the number of nonidentity matches is
at most
$$
 3 C_1 |I|p/k_0\le C_2 |I| p^{-(1+\lambda)} .
$$
Choose by Bertrand's postulate a prime $p$ of order
$\epsilon^{-1/(1+\lambda)}$, with the implied constant large enough
that $C_2p^{-(1+\lambda)}<\epsilon/2$ and all large-prime assumptions
hold. This gives the claimed local matching property, which implies
the synchronization inequality by matching adjacent subintervals.
The alphabet has size
$$
 2k_0=O\left(\epsilon^{-(2+\lambda)/(1+\lambda)}\right)
     =O\left(\epsilon^{-(1+2/\sqrt5)}\right).
$$
The choice of alphabet is independent of $N$. Taking prefixes gives
every finite length. Since the property is inherited by prefixes, a
diagonal subsequence of arbitrarily long valid words over this finite
alphabet yields an infinite one.

