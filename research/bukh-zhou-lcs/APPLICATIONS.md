# Small-alphabet synchronization strings and short twins via permutation tails

Research draft, 13 December 2026. Proposed proof, pending independent review.

## 1. Results

Write
$$
 \gamma=\frac{19-\sqrt{217}}{12}=0.355756\ldots,\qquad
 \beta=1-\gamma=\frac{\sqrt{217}-7}{12}=0.644243\ldots.
$$
We prove the following.

**Theorem.** For every $k,n\ge1$ there is a word $W$ of length $n$
on an alphabet of size at most $k$ with this property: in every interval
$I$ of consecutive positions, any list of distinct ordered pairs
$(a,b)\in I^2$ with $a\ne b$, $W_a=W_b$ and both coordinates
**nondecreasing** has length at most $C |I| k^{-\beta}$.
Here and below the constants are absolute. For fixed $k$ there is
also an infinite word with this property.

There are two immediate consequences.

1. For $0<\epsilon<1$, there exist $\epsilon$-synchronization strings
   of arbitrary length on an alphabet of size
$$
 \boxed{O\!\left(\epsilon^{-(\sqrt{217}+7)/14}\right)} ,
 \qquad (\sqrt{217}+7)/14=1.552208\ldots . \tag{S}
$$
   Indeed, in adjacent subintervals a longest common subsequence
   supplies such a list, with strictly increasing coordinates.
   Choose $k$ so that $C k^{-\beta}<\epsilon/2$. Then the insertion
   and deletion distance of any adjacent substrings $U,V$ is
   $|U|+|V|-2\operatorname{LCS}(U,V)>(1-\epsilon)(|U|+|V|)$.
   The exponent in (S) is $1/\beta$. For the small-$\epsilon$
   problem this improves the upper exponent $2$ of
   [Cheng, Haeupler, Li, Shahrasbi and Wu](https://arxiv.org/abs/1803.03530)
   but does not close the gap to their lower exponent $3/2$. The
   different problem of the smallest alphabet for **some** constant
   $\epsilon<1$ is addressed by [Xu et al.](https://arxiv.org/abs/2609.04122).

2. Twins are two disjoint identical subsequences, not necessarily
   contiguous. Writing $\mathrm{LT}(k,n)$ for the minimum possible
   maximum length of either member of a twin pair, over $k$-ary words
   of length $n$, we have
$$
 \boxed{\mathrm{LT}(k,n)\le C n k^{-\beta}.} \tag{T}
$$
   This follows by using the whole word for $I$. For the twin problem
   of Axenovich, Person and Puzynina, this improves the upper order
   $k^{-1/2}$ in [Bukh and Zhou, Theorem 4](https://arxiv.org/pdf/1307.0088#page=2).
   Their Theorem 3 gives lower order $k^{-2/3}$ for large $n$;
   the exact order remains open here.

The engine of the proof is a tail estimate for random permutations,
which is stronger than an expected-value bound. We use the
[sharp iid permutation construction](SHARP.md) **only inside small
tie classes**, where a first moment suffices. For ordering the primary
bins, we recurse on the stronger tail estimate itself.

## 2. A permutation law with controlled conditional tails

Let $L(\sigma,\tau)$ denote the longest common subsequence length of
two permutations of the same letters. For a law $\mu$ on permutations
of $m$ letters put
$$
 Q_\mu(u)=\max_{\sigma\in\operatorname{supp}\mu}
                   \Pr_{\tau\sim\mu}\{L(\sigma,\tau)>u\},\qquad
 G(\mu)=\int_0^\infty \sqrt{Q_\mu(u)}\,du .
$$
The supremum is **inside** the integral. The upper bound $G(\mu)\le m$
is immediate. Restricting permutations to a fixed subalphabet cannot
increase $G$: each first restricted permutation has a full realization,
and restriction decreases the length for every pair of full realizations.

**Permutation lemma.** For every $m\ge1$ there exists a law $\mu_m$
such that $G(\mu_m)\le Bm^\gamma$.

We prove the lemma in §§3–5. To see the exponents ahead of the details, set
$$
 \lambda=\tfrac76-\gamma,\qquad
 \gamma(2+\lambda)=1 .
$$
For $m$ of order $p^{2+\lambda}$, a random index from $\mathbb F_p$
will allow distinct-index comparisons to cost $O(p)$ in $G$. On equal
indices the square root of the probability costs $p^{-1/2}$, a common
primary subsequence costs $G(\mu_p)$, and each aligned primary bin
costs order $p^\lambda p^{1/3}$. Thus the second cost has order
$p^{-1/2}p^\gamma p^\lambda p^{1/3}=p$. We will take the multiplier
in $p^\lambda$ small enough to close this induction with an absolute
constant at the stated exponent.

## 3. Sparse slopes

Let $p$ be a large prime, $r$ a positive integer, $s=r^2$ and
$t=\lfloor p/s\rfloor$. Assume $s\le p^{5/6}$ and $t\ge r^{1/4}$.
For $X\subset\mathbb F_p$, let
$$
 H_X(d)=\max_{c\in\mathbb F_p}\#\{x\in X:[dx+c]<t\},
       \quad d\in\mathbb F_p^\times,
$$
where $[\,\cdot\,]$ denotes the least nonnegative representative.
This is the maximum number of elements of $dX$ in a cyclic interval
of length $t$, and $H_X(-d)=H_X(d)$.

**Slope lemma.** There is $X$ of size $s$ such that
$$
 \int_0^\infty\sqrt{\Pr_d(H_X(d)>u)}\,du\le C_H, \tag{1}
$$
where $d$ is uniform nonzero and $C_H$ is absolute.

**Proof.** Choose $a$ uniformly in $\mathbb F_p$ and consider
$X_a=\{u+av:0\le u,v<r\}$. This parametrization is injective with
probability at least $1-O(r^2/p)$: any collision gives a nonzero
difference pair $(u',v')$ with $|u'|,|v'|<r$, $v'\ne0$ and $u'+av'=0$.
Subtracting the parameters of one point counted in a maximizing
interval yields
$$
 H_{X_a}(d)\le T(d,da),\qquad
 T(d,b)=\#(\Lambda(d,b)\cap[-1,1]^3),
$$
where
$$
 \Lambda(d,b)=\{(u/r,v/r,w/t):u,v,w\in\mathbb Z,\
                               w\equiv du+bv\pmod p\}.
$$
Indeed, the representative differences within the translated interval
have absolute value less than $t$ and give the coordinates $w$. Distinct
field elements give distinct difference triples even if representatives
in the parametrization must first be chosen. This lattice has determinant
$\Delta=p/(r^2t)\in[1,2]$.

For independent uniform $d\in\mathbb F_p^\times$, $b\in\mathbb F_p$,
we claim
$$
 \Pr(T(d,b)\ge M)\le C M^{-9/4}\qquad(M\ge1). \tag{2}
$$
In the random choice above $b=da$ has exactly this conditional law.

**Lattice fact.** For any lattice $\Lambda$ of determinant in $[1,2]$
in $\mathbb R^3$, if $T=\#(\Lambda\cap[-1,1]^3)$ exceeds an absolute
constant, either $\Lambda$ or its dual
$\Lambda^*=\{y:\langle y,x\rangle\in\mathbb Z\ \forall x\in\Lambda\}$
has a nonzero vector of Euclidean length at most $C'/T$.

To prove this fact, let $E$ be the span of the points in the box and
$j=\dim E$. For $j\ge1$ let $\Delta_E$ be the covolume of
$\Lambda\cap E$ in $E$. Take $j$ independent points of the box and
let their integer span be $\Gamma$, of covolume $V$ in $E$. Within
each coset of $\Gamma$ the translates of its half-open basis
parallelepiped based at the counted points are disjoint, and lie
inside the radius-$(j+1)\sqrt3$ ball in $E$. Thus each coset contributes
at most $C/V$ points. There are $V/\Delta_E$ cosets in $\Lambda\cap E$,
so $T\le C/\Delta_E$. For $j=3$ this is bounded. For $j=1$ the
shortest generator has length $\Delta_E$. For $j=2$, if $u_1,u_2$
are a basis of $\Lambda\cap E$, the vector
$(u_1\times u_2)/\Delta$ has length $\Delta_E/\Delta$ and belongs
to $\Lambda^*$ since any three lattice vectors have determinant an
integer multiple of $\Delta$. The case $j=0$ has $T=1$.

**Short primal vectors.** For $0<\eta<1$, a nonzero point of
$\Lambda(d,b)$ with all coordinates of absolute value at most $\eta$
requires $|u|,|v|\le\eta r$ and $|w|\le\eta t$. Necessarily
$(u,v)\ne0$, as otherwise $p\mid w$ with $|w|<p$. Thus if any point
exists then $\eta r\ge1$. There are at most
$C\eta^2 r^2(1+\eta t)$ candidate triples. For any one the congruence
has probability at most $1/(p-1)$ by uniformity of $d,b$, since one of
$u,v$ is nonzero modulo $p$. As $r^2t\le p$, the probability of such a
vector is at most
$$
 C(\eta^3+\eta^2/t)\le C' \eta^{9/4},
$$
using $t\ge r^{1/4}$ and $\eta r\ge1$. The second term is essential:
we do **not** assume $t\ge r$.

**Short dual vectors.** The dual consists of
$$
 (rU/p,rV/p,tW/p),\qquad
 U,V,W\in\mathbb Z,\quad U\equiv-dW,\quad V\equiv-bW\pmod p.
$$
This follows by pairing with the basis
$(1/r,0,d/t),(0,1/r,b/t),(0,0,p/t)$, using any integer representatives.
If all coordinates have absolute value at most $\eta<1$, a nonzero
vector requires $0<|W|\le\eta p/t<p$: otherwise $U,V$ would be multiples
of $p$ of absolute value less than $p$. The first congruence forces
$U\ne0$, so $\eta p/r\ge1$ when a vector exists. The number of
candidate triples is at most $C(\eta p/t)(\eta p/r)^2$.
The two congruences for each triple have probability at most
$1/(p(p-1))$, since $W$ is invertible. This gives
$O(\eta^3 p/(r^2t))=O(\eta^3)$.

The lattice fact with $\eta=C'/M$ now proves (2) for sufficiently
large $M$. Increase the absolute constant to cover the rest.
Finally, by concavity of the square root,
$$
 \mathbb E_a\int_0^\infty \sqrt{\Pr_d(H_{X_a}(d)>u)}\,du
 \le\int_0^\infty\sqrt{\Pr_{d,b}(T(d,b)>u)}\,du
 \le 1+C\int_1^\infty u^{-9/8}\,du<\infty .
$$
The bound is absolute, and the event of injectivity has probability
at least $1/2$ for all large $p$. Thus we can fix an injective $a$
with bounded integral, proving (1). $\square$


## 4. The recursive construction

Let $\kappa=2^{-64}$. For a large prime $p$ choose an integer $r$ in
$$
 \tfrac12\sqrt{\kappa p^\lambda}\le r\le\sqrt{\kappa p^\lambda}.
$$
Put $s=r^2$, $t=\lfloor p/s\rfloor$, $m_0=p^2s$. These satisfy the
conditions of the slope lemma for all sufficiently large $p$:
$4/5<\lambda<5/6$, $t\ge p^{1/6}/2$, $r^{1/4}\le p^{5/48}$.
Take the resulting set $X$ of size $s$.

On $X\times\mathbb F_p\times\mathbb F_p$, use the forms from
[Bukh and Zhou, proof of Theorem 6, §7](https://arxiv.org/pdf/1307.0088#page=13):
$$
 A_i=i^2x+iy+z,\qquad B_i=2ix+y .
$$
Choose a uniform $i\in\mathbb F_p$ and, independently, a permutation
$\pi$ of the primary values from a law $\mu_p$ supplied inductively.
Sort the letters by
$$
 \left(\operatorname{rank}_\pi(A_i),\lfloor [B_i]/t\rfloor\right).
$$
Independently within **each** tie class of size $u$, order the letters
using the [sharp conditional-mean construction](SHARP.md) on $u$ labels,
via a fixed identification of the class with those labels. Use
independent randomness in different classes and independent of $\pi$.
Denote the resulting law by $\nu$. We will bound its $G$.

Fix an entire realization of the first draw. In the next estimates
only the second draw is random, and the estimates hold uniformly
for the fixed realization.

**Different indices.** Given a different second index $j$, the slope
$d=i-j$ is uniform nonzero when conditioning only on inequality.
For fixed $i\ne j$ and arbitrary primary orders and tie-breaks,
$$
 L\le 4p H_X(d). \tag{3}
$$
In fact, along any common subsequence both integer primary ranks
are nondecreasing. Their sum increases at each change of the pair
of primary values, so at most $2p-1$ primary cells $(A_i,A_j)=(a,b)$
are visited. Within a cell,
$$
 B_i=(a-b)/d+dx,\qquad B_j=(a-b)/d-dx.
$$
Here $x$ determines the letter since $(i+j)x+y=(a-b)/d$ and then
$z=a-i^2x-iy$. The sum $[B_i]+[B_j]$ has at most two possible integer
values. Among selected letters having one of these values, one coarse
key is constant: comparing the first and last letters shows that at
least one representative did not increase, while the corresponding
coarse key cannot decrease. Thus these letters lie in one bin of width
at most $t$ in one representative. Since $H_X(d)=H_X(-d)$, at most
$H_X(d)$ such letters are selected per sum. This proves (3).

**Equal indices.** Condition now on equality of the indices. For
each fixed primary value $a$ the secondary tie classes coincide in
both draws and have the same ordering. There are $\lceil p/t\rceil\le3s$
classes in this primary bin, each of size at most $st\le p$ since
each combination $(A_i,B_i)$ leaves just $x\in X$ free.
Let $U_a$ denote the longest common subsequence length between the
two full bins for $a$. It is the sum of the common subsequence
lengths for the individual tie classes. These summands are independent
under our conditioning and lie in $[0,p]$.

By the sharp conditional-mean construction, each summand has expectation
at most $212 p^{1/3}$: the bound there is $53q$ on $q^3$ letters and
one may pad a class of size $u\ge2$ by a prime $q\le4u^{1/3}$, with the
singleton case immediate. Hence $\mathbb E U_a\le636s p^{1/3}$.
For every summand $V$, convexity gives
$\mathbb E e^{V/p}\le\exp((e-1)\mathbb E V/p)$.
By independence and Markov's inequality, with $R=2048s p^{1/3}$,
$$
 \Pr(U_a>R)\le\exp(-s p^{-2/3}).
$$
Consequently the conditional probability of an exceptional draw
in which some $U_a>R$ is at most
$$
 p\exp(-s p^{-2/3})\le p^{-6} \tag{4}
$$
for all sufficiently large $p$, since $s\ge\kappa p^\lambda/4$ and
$\lambda>2/3$. For a nonexceptional draw, the primary values used
by a common subsequence must themselves form a common subsequence
of the primary orders. Thus
$$
 L\le R\,L(\pi,\pi'), \tag{5}
$$
where $\pi'$ is the second primary order. There is no need to condition
$\pi'$ on the nonexceptional event: we use (5) as an event inclusion.

**The tail recurrence.** Combining (3)–(5) and using probability $1/p$
for equal indices, uniformly for the first draw,
$$
 Q_\nu(u)\le
 \Pr_d(4pH_X(d)>u)+p^{-1}Q_{\mu_p}(u/R)
       + p^{-7}\mathbf1_{\{u<m_0\}} .
$$
If a first permutation has more than one realization the bound still
holds, since it is uniform in the realization. Taking square roots,
using subadditivity, and integrating gives
$$
 G(\nu)\le4C_H p+2048s p^{-1/6} G(\mu_p)+m_0 p^{-7/2}. \tag{6}
$$
In particular, no first-moment estimate has been substituted for the
conditional tail of the primary order.

## 5. Closing the induction

For $m>2^{4096}$ choose a prime $p$ with
$$
 (4m/\kappa)^\gamma\le p\le4(4m/\kappa)^\gamma
              <2^{29}m^\gamma<m .
$$
This is possible by Bertrand's postulate, since $1/3<\gamma<2/5$.
Then $p>2^{1365}$ and
$$
 m_0=p^2s\ge(\kappa/4)p^{2+\lambda}\ge m .
$$
At this size the estimates above all apply: $4r^2/p<1/2$ gives the
injectivity probability, $p^{1/6}/2\ge p^{5/48}$, and
$s p^{-2/3}\ge p^{1/12}$ since
$\lambda-2/3-1/12>1/20$ and $p^{1/20}>2^{66}$. This implies (4).

Take $B\ge\max(2^{4096},2^{31}(4C_H+1))$. For $m\le2^{4096}$ use any
fixed order, so $G(\mu_m)\le m\le Bm^\gamma$. For larger $m$ apply
(6) to the inductive law at $p$ and restrict to a fixed $m$-subset:
$$
 \begin{aligned}
 G(\mu_m)
 &\le (4C_H+1+2048\kappa B)p\\
 &\le \left(2^{29}(4C_H+1)+2^{-24}B\right)m^\gamma
 \le Bm^\gamma .
 \end{aligned}
$$
Here $\lambda-1/6+\gamma=1$, and $m_0\le p^3$. The choice of $\kappa$
and the base cutoff do not depend on $B$. This proves the permutation
lemma.

## 6. A simultaneous local alignment lemma

Let $\mu$ be a distribution on a finite label set. Suppose a finite
collection of symmetric relations $R$ has bounds $0<\rho_R\le1$ with
$$
 \Pr_{Z\sim\mu}(R(z,Z))\le\rho_R
       \quad(z\in\operatorname{supp}\mu),\qquad
 \sum_R\sqrt{\rho_R}\le B_1 .
$$
Relations of probability zero can be ignored. Then there exists a
constant $D$ depending only on $B_1$ such that, for every $N$, we can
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
$\rho_R^{v/2}$: the undirected graph of the pairs has no isolated vertices, hence a
spanning forest with at least $v/2$ edges. Expose one new label per
forest edge after exposing the root labels. Each edge constraint then
has conditional probability at most $\rho_R$, by independence and the
uniform bound for fixed labels.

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
Choose $D$ large enough depending only on $B_1$ that this is at most
$1/4$. In particular each weight is at most $1/4$. For an event with
$v$ indices the product of $1-x'$ over its neighbours is at least
$\exp(-2v/4)\ge2^{-v}$ since $\log(1-z)\ge-2z$ for $0\le z\le1/2$.
The event probability is at most $x\,2^{-v}$, so the asymmetric
Lovász local lemma gives positive probability of avoiding all bad events.
Only actual entries of the support were used in the dependency graph,
not every index between the first and last. This completes the proof.

## 7. From permutation tails to words

Take $k\ge4$ and let $m=\lfloor k/2\rfloor$. Use the law $\mu_m$
of the permutation lemma, and the dyadic thresholds $2^h$ for
nonnegative integers $h$ with $m^\gamma\le 2^h<m$.
The relation at threshold $2^h$ is that the two permutations have
$L>2^h$. Its uniform bound is $\rho_h=Q_{\mu_m}(2^h)$.
By integrating over the consecutive half-dyadic intervals
$[2^{h-1},2^h]$,
$$
 \sum_h 2^h\sqrt{\rho_h}\le2G(\mu_m)\le2Bm^\gamma,\qquad
 \sum_h\sqrt{\rho_h}\le2B.
$$
This cutoff is important: all comparisons below the first threshold
will be charged deterministically, without a separate relation at
each small scale.

Use §6 to choose $N$ labels, each a permutation of $m$ letters.
In any interval of $l$ blocks and any monotone list of distinct pairs
of different block positions, the sum of the common subsequence
lengths for its pairs is at most
$$
   4lm^\gamma + D l\sum_h 2^{h+1}\sqrt{\rho_h}
   \le (4+4DB)l m^\gamma. \tag{7}
$$
Indeed, the list has fewer than $2l$ pairs. Each length is at most
$2m^\gamma$ or belongs to $(2^h,2^{h+1}]$ for some retained threshold.
The sublist satisfying a given relation is itself admissible in §6.

Concatenate the permutations, tagging each letter with the parity of
its block position, using $2m\le k$ symbols. Inside any interval $I$
consider a monotone list of distinct ordered pairs of different positions
with equal symbols. Each pair lies in different blocks, since a block
is a permutation. It cannot lie in adjacent blocks because of the parity
bit. Thus if any pair exists then $I$ contains at least one complete
intervening block, so $|I|\ge m$ and the number of blocks meeting it
is at most $|I|/m+2\le3|I|/m$.

Record the block pairs along the list and suppress repetitions. This
gives a monotone list of distinct pairs of different block positions.
Within any one block pair, neither coordinate of the matched letter
pairs can repeat: its partner is unique in the opposite permutation
and the letter pairs are distinct. Hence both coordinates there are
strictly increasing, and the number of matches is bounded by the
common subsequence length of those permutations. By (7), the whole
list has length at most
$$
 3(4+4DB)|I|m^{\gamma-1}\le C |I| k^{-\beta}.
$$
Choose $N=\lceil n/m\rceil$ and take the prefix of length $n$.
The bounded cases $k<4$ follow by increasing $C$, since any such
list has length below $2|I|$. A diagonal subsequence of arbitrarily
long valid words over the fixed finite alphabet gives the infinite
version. This proves the theorem.

