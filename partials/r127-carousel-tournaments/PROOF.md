# Carousel inducibility within a universal factor, including finite hosts

Research draft, 12 December 2026.

Let $C_n$ for odd $n$ be the tournament on $\mathbb Z/n$ in which each
vertex beats its next $(n-1)/2$ successors. For even $n$ delete one
vertex from $C_{n+1}$. Write $I(H,T)$ for the number of unlabelled
induced copies, and $I(H)$ for the limiting maximum density.

**Theorem.** For all $n\ge k\ge5$ and every tournament $T$ of order $n$,
$$
I(C_k,T)\le A I(C_k,C_n)
$$
with an absolute constant $A$. In particular,
$$
 I(C_{2j+1})=\Theta(4^{-j}),\qquad
 I(C_{2j})=\Theta(j4^{1-j}).
$$

This answers the order-of-magnitude part of [Sikora and Kuc,
Question 9.2(a)](https://arxiv.org/abs/2612.14000v1). Their upper bounds
for both inducibilities have an additional factor of order $\sqrt j$.
We use their parity generating function, then recover a single coefficient
by random marking and an independent-set estimate. The finite theorem
gives a constant-factor version of [Burke, Lidický, Pfender and Phillips,
Conjecture 3](https://arxiv.org/abs/2103.07047). Exact optimality and
uniqueness in general remain open here, as does Coregliano's exact
inducibility prediction. [Schubr, edition 2](https://doi.org/10.5281/zenodo.25096326)
reports exact results for targets 5 and 6 and for a strip near $n=k$.
We use the elementary signed-order and deletion observations of his
Section 2, reproduced below. No finite computation is needed.

## 1. An independent-set estimate

Let $J$ be a random independent set of any finite simple graph, with
probability proportional to $\prod_{v\in J}w_v$ for nonnegative weights.
Write $W=\sum_v w_v$, $K=|J|$ and $B_i(J)$ for the total weight of vertices
outside $J$ with exactly $i$ neighbours in $J$. Then for $r\ge1$,
$$
 r\Pr(K=r)\le\sqrt W.
$$

Indeed set $D=K-B_0(J)$. Deleting one marked member $u$ gives, for any
real function $f$,
$$
 \mathbb E[D f(J)]
 =\mathbb E\sum_{u\in J}\big(f(J)-f(J\setminus\{u\})\big).
$$
Taking $f=1$ gives $\mathbb E K=\mathbb E B_0$. Taking $f=D$ gives
$$
 \mathbb E D^2=\mathbb E(K+\sum_{u\in J}w_u+B_1)=\mathbb E(B_0+\sum_{u\in J}w_u+B_1)\le W.
$$
Indeed the newly available vertices are $u$ and the vertices blocked
only by $u$. Taking $f=\mathbf1_{K\ge r}$ and applying Cauchy–Schwarz
proves the estimate.

## 2. A coefficient bound for alternating transitive sets

Colour each vertex of a tournament on $N$ vertices blue or red. Count
sets whose induced tournament admits a linear order with every arc
pointing forward and whose colours alternate in this unique order.
Write $a_m$ for their number at size $m$, including $a_0=1$. For
$1\le m<N$ put
$$
 d=N-m,\qquad h=\min(m,d),\qquad
 t=\frac{2m}{\sqrt{N^2-m^2}},\qquad
 \lambda=\sqrt{1+t^2/4}+t/2.
$$
We claim the uniform estimate
$$
 a_m\ll \frac{\lambda^N t^{-m}}{\sqrt h}. \tag{1}
$$
By [Sikora and Kuc, Theorem 1.6](https://arxiv.org/abs/2612.14000v1),
$Z=\sum_s a_st^s\le 2\lambda^N$.
Here is their argument in the form needed. Encode the colours by
$\sigma_u\in\{\pm1\}$. On an alternating transitive set $X$ all
$z_u=\sigma_u(-1)^{d^-_X(u)}$ agree. The indicator of agreement on any
nonempty set is $2^{1-|X|}\sum_{S\subseteq X,\ |S|\text{ even}}\prod_{u\in S}z_u$.
In this product the internal arcs of $S$ give
$(-1)^{\binom{|S|}2}=i^{|S|}$. Summing first over $S$ for fixed
$U=X\setminus S$ and putting $x=t/2$ gives
$$
 Z\le 2\sum_U x^{|U|}\operatorname{Re}\prod_{u\notin U}
 (1+i x\sigma_u(-1)^{d^-_{U\cup\{u\}}(u)})
 \le 2(x+\sqrt{1+x^2})^N,
$$
where the empty set on the right is counted twice.

Draw a set $X$ from $Z$, giving each individual set weight $t^{|X|}$.
It suffices to show $\Pr(|X|=m)\ll h^{-1/2}$.

Independently declare each member of $X$ unmarked with probability
$p=\min(1/2,1/t)$ and mark the others as anchors. Then
$$
 h/4\le q:=mp^2=\min\{m/4,d(N+m)/(4m)\}\le h.
$$
Below we may assume $h$ exceeds an absolute constant, since otherwise
the probability estimate is trivial.

Given the anchors in their transitive order, consider the gaps between
consecutive anchors. A non-anchor vertex is eligible for a gap if all
anchors to its left beat it and it beats all anchors to its right.
These eligibility sets are disjoint. A gap is **active** when its
eligibility set has size at most $L N/m$, where $L=4096$, and it contains
either zero or two unmarked members of $X$. Always freeze both exterior
gaps. Let $R$ be the number of active gaps containing two members.

**Frequency of active pairs.** Conditional on any fixed $X$ of size $m$,
with probability at least $1/2$ we have
$$
 h/512\le R\le 8h. \tag{2}
$$
In disjoint consecutive blocks of four positions the pattern
anchor, unmarked, unmarked, anchor has independent indicators of mean
$(1-p)^2 p^2$. Their sum has mean at least $q/32$ for $m\ge8$ and
variance at most its mean, so with probability at least $3/4$ it is at
least $q/64$ for sufficiently large $h$. Among all gaps with exactly
two members, at most $m/L$ have oversized eligibility
sets. Each such gap also accounts for more than $L-2$ vertices outside
$X$, since eligibility allows no member of $X$ from another gap.
Thus at most $h/(L-2)$ pairs are lost. For the upper bound, the expected
number of adjacent unmarked pairs is at most $q$. Markov's inequality
and the union bound give (2).

**Conditional law.** Reveal the anchors, the identities of the active
gaps, and the full contents of every other gap, including exterior ones.
If there are no anchors, freeze everything. Deleting the two members
of any occupied active gap preserves alternation and transitivity.
The revealed vertices therefore already form an alternating transitive
set. In each active gap we may insert either nothing or an eligible
pair which, by itself, gives an alternating transitive set together
with the revealed vertices.

Form a graph on all these candidate pairs, making each gap a clique
and joining pairs in distinct gaps if some cross arc goes backwards
in the gap order. An independent set describes exactly one compatible
completion. The fixed anchors separate the gaps, so all adjacent-colour
conditions are local to the individual insertions. The only other
conditions are the cross arcs just checked. Changing a gap from two
members to zero or back leaves its active status unchanged. In the
joint law a specified marked configuration has weight proportional to
$[t(1-p)]^{\#\text{anchors}}(tp)^{\#\text{unmarked}}$. Hence conditional
on the revealed data, the graph has the independent-set law of Section 1
with weight $(tp)^2$ per candidate and $K=R$.

Only consider data admitting a completion of size $m$ satisfying (2).
For these data $R$ is forced to a single value $r$ at size $m$.
If $s_i$ are the active eligibility sizes, then
$$
 \sum_i s_i\le d+2r,
$$
by counting against that completion. Also $tp\le1$ and
$tp\,N/m\ll1$ (use $t/2$ when $N\ge2m$).
For $d\ge m$ there are at most $m$ active gaps and each contributes
at most $(tp L N/m)^2/2=O(1)$ to $W$. For $d<m$ every $s_i\le2L$
and $\sum_i s_i\le17d$, so again $W=O(h)$. Section 1 now gives
conditional probability $O(h^{-1/2})$ for size $m$ together with (2).
Averaging and using the lower probability $1/2$ of (2) given size $m$
proves (1).

In particular, for $N,m$ of equal parity,
$$
 a_m\ll \binom{(N+m)/2}{m}. \tag{3}
$$
Indeed with $a=(N+m)/2$, $b=(N-m)/2$, the numerator in (1) is
$a^a/(b^b m^m)$, and $mb/a\asymp h$. Apply Stirling's bounds.
For $N=m$ the assertion follows directly. Letting $N$ tend to infinity
also gives the limiting upper bound $O(2^{-m})$ for either parity of
$m$, with an absolute constant. Independent fair colours in a transitive
tournament give density $2^{1-m}$ in expectation. This determines the
order in Sikora and Kuc's Question 9.2(b). [Schubr](https://doi.org/10.5281/zenodo.25075921) reports sharp results for $m=4,5$ and for all sizes on transitive hosts.

## 3. From marked vertices to all host orders

A signed order represents the tournament where earlier vertices beat
later ones precisely for equal signs. Odd alternating words of length
$k$ represent $C_k$. For example, on positions modulo $k$, the forward
arc differences are $2,4,\ldots,k-1$, which become $1,\ldots,(k-1)/2$
after multiplication by the inverse of two. Conversely, a signed order
representing an odd carousel must alternate. Consecutive equal signs
would give twins (identical relations to every other vertex), whose
out-degrees differ by one, contradicting regularity. An even alternating
word represents $C_k$ by deleting the last letter from length $k+1$.

For odd $k,n$, fix a vertex $v$ and sign it positive. Assign positive
signs to its out-neighbours and negative signs to its in-neighbours.
Reverse arcs between different signs on the remaining vertices.
A $k$-copy through $v$ gives an alternating transitive $(k-1)$-set
in this two-coloured tournament. Indeed the carousel is vertex-transitive,
so we can put $v$ first in an alternating signed representation, and
the reversal restores its linear order. This is the pivot observation
of Sikora and Kuc, Lemma 6.3. Summing (3) over pivots gives
$$
 I(C_k,T)\ll\frac nk\binom{(n+k-2)/2}{k-1}=I(C_k,C_n).
$$
For the exact expression on the right, in an alternating order of
length $n$, the $k$ selected positions must have odd successive gaps
including the wraparound, and this suffices. Choosing a marked start
and composing $n$ into $k$ positive odd parts proves the formula.

For even $n$ and odd $k$, perform the same reversal at one vertex $v$.
If the reversed tournament has a directed triangle, every copy misses
one of those three vertices or $v$. Otherwise the reversal is transitive
and gives a signed order of the entire host with $v$ first. Adjacent
equal signs give twins. If the word alternates, moving its first
letter to the end and flipping its sign preserves the tournament
and gives adjacent equal signs at the end since $n$ is even. Each
copy misses at least one of the twin vertices. Thus in either case
at most four deletion cards cover all copies. Apply the odd-host
result to each and use $I(C_k,C_{n-1})\le I(C_k,C_n)$.

Finally, for even $k$, every $C_k$ has exactly two deletions giving
$C_{k-1}$. In its alternating order, moving and flipping the first
letter gives twins at the end, and either twin can be removed to
leave an alternating order. Every other deletion retains twins.
Hence $2I(C_k,T)\le(n-k+1)I(C_{k-1},T)$. Equality holds for the
carousel host, because inserting any letter into an alternating odd
word either yields an alternating word or a twin of an adjacent letter.
Duplicating a vertex of $C_{k-1}$ gives $C_k$ by vertex transitivity
and the preceding twin description. This proves the theorem.
The stated limiting orders follow by dividing the odd-host formula
and the corresponding even-target identity by $\binom nk$.

The same coefficient bound and Sikora and Kuc's Corollary 6.5(c)
also give $I(G_j)=\Theta((2j+1)4^{-j})$ for their third pivot family.

## Scope of the literature check

The December 2026 arXiv math.CO listings, the above preprints, DataCite
records including Zenodo, GitHub repository searches by title terms
and arXiv identifier, the local comparison repository, and the project
indices showed no overlapping uniform constant-factor theorem.
Direct arXiv and Zenodo search APIs returned rate limits.
This is a limited search. In particular no priority claim is made for
the independent-set identity in isolation. We do not obtain a bound
of the same order for all regular tournaments together or for the
degree-parity relaxation of Sikora and Kuc's Conjecture 9.1.
