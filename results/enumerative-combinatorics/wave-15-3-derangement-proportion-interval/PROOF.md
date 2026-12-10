> **ID:** `Wave 15.3` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2026
> **Target / Source:** [Vatter, arXiv:2602.16355v4, Q4.3](https://arxiv.org/abs/2602.16355)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_derangement_proportion.py`](checks/replay_derangement_proportion.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Vatter v4 already records nonconvergence; retained scope is the full [0,1] attainable limit spectrum.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Every real number is an attainable limiting derangement proportion

**Scope: full answer to the published spectrum follow-up to Vatter's
Question 4.3. The parent question (classifying which classes have a
limit) is separate and not answered here.**
Source: Vincent Vatter, *An assortment of problems in permutation
patterns*, DMTCS 2026, §4 and final updates.
https://dmtcs.episciences.org/en/articles/17543

**Theorem.** Every real number in [0,1] is the limiting derangement
proportion of an infinite permutation class. All proportions
can be realized at a single common exponential growth rate.

For the interval, let $`M=13`$, and let $`L`$ consist of all permutations
whose sum-indecomposable blocks have size at most $`M`$. This is a
permutation class: a subpattern of a direct sum is a direct sum of
subpatterns of its blocks. Let $`P(z)=\sum_{j=1}^M i_jz^j`$, with
$`i_j`$ the number of sum-indecomposables of length $`j`$. There is a
unique positive $`r`$ with $`P(r)=1`$. Since $`i_{13}\ge 12!>4^{13}`$
(first entry maximal suffices), $`r<1/4`$. Since $`i_j\le j!\le13^j`$,
$`P(1/26)<1`$, so $`r>1/26`$.
Unique sum decomposition gives $`L(z)=(1-P(z))^{-1}`$, with a
unique simple dominant pole at $`r`$. Indeed no other root can lie
on or within the circle by the triangle inequality and the positive
degree-one term. Thus $`L_n\sim a r^{-n}`$, $`a>0`$.

**Transfer lemma.** Let $`T`$ be a nonempty permutation class whose
enumeration $`t_j`$ grows at an exponential rate strictly smaller
than $`1/r`$ (use a limsup). Define $`C=L\ominus T`$, the class of skew
sums $`\alpha\ominus\beta`$ with $`\alpha\in L,\beta\in T`$, allowing
either factor empty. Then its limiting derangement proportion is

```math
1-\frac{\sum_{j<M}t_jr^j}{T(r)} .
```

For each fixed tail length $`j`$, a representation with $`|\alpha|>M`$
is unique among representations with $`|\alpha|>M`$. Indeed $`\alpha`$
is a nontrivial direct sum, hence skew-indecomposable, and is the first
block in the unique skew decomposition of the whole permutation. The
number of representations with $`|\alpha|\le M`$ is exponentially
negligible. Consequently after dividing by $`a r^{-n}`$, the total
number of permutations tends to $`T(r)`$; dominated convergence
follows from $`L_s\le A r^{-s}`$ and $`\sum_jt_jr^j<\infty`$.

Displacements on $`\alpha`$ are shifted by $`+j`$; those on $`\beta`$
are shifted by $`-|\alpha|`$. For fixed $`j`$, the latter cannot create
a fixed point once $`n>2j`$. Displacements on $`\alpha`$ have absolute
value at most $`M-1`$. If $`j\ge M`$, all the corresponding skew sums
are therefore eventually derangements. If $`0\le j<M`$, avoiding a
fixed point requires omitting at least one of the block types of $`L`$:
take the singleton for $`j=0`$, and the sum-indecomposable
$`23\cdots(j+1)1`$ for $`j>0`$, which has displacement $`-j`$.
Removing one block raises the positive pole radius, so the surviving
fraction tends to zero. A second application of dominated convergence
proves the formula.

**Independent digits in the tails.** The standard double-ended-fork
antichain in Av(321) gives sum-indecomposable permutations $`u_m`$ of
each sufficiently large length $`m`$, one per length. See Albert,
Brignall, Ruškuc and Vatter, *Rationality for subclasses of
321-avoiding permutations*, https://arxiv.org/abs/1602.00672, §9.
Their inversion graphs are the connected paths with two leaves
attached at each end of the shorter central path. As induced
subgraphs, neither fork can contain a smaller one: both branching
vertices and their connecting path and two terminal leaves at both
ends must remain. These forks are realized by inflating both end
vertices of the increasing-oscillation path by the permutation 12.

For arbitrary $`p\ge5`$ take $`m_0=p+14`$ and use the tagged permutations
$`u_m\oplus\tau`$, $`m\ge m_0,\ \tau\in S_p`$. They form an antichain: the
sum-indecomposable $`u_m`$, of length >p, cannot straddle the two
direct-sum summands of any tagged host and is too large for its tag.
It must occur in the core; incomparability of the cores forces equal
core lengths. At equal total length a containment is equality.
Let $`B`$ be the class of all proper subpatterns of these tagged
permutations. Adjoin independently any subset of the $`p!`$ tags at each
length; the result $`T`$ is a class, and all such $`T`$ are contained
in $`\mathrm{Av}(321)\oplus S_{\le p}`$, hence have exponential
growth at most 4. In particular

```math
T(r)=B(r)+\sum_{m\ge m_0}d_m r^{m+p},\qquad 0\le d_m\le p!
```

with all integer choices available. These sums fill an interval:
$`\{\sum_{k\ge0}d_k r^k\}=[0,p!/(1-r)]`$, since the intervals
$`[d,d+p!r/(1-r)]`$ cover the full range with no gaps
($`p!r/(1-r)>1`$). Repeatedly choose a covering interval and
rescale the remainder; bounded remainders give convergence.
The transfer lemma has fixed strictly positive numerator
$`\sum_{j<M}t_jr^j`$, independent of the choices, so its increasing
continuous transform maps this interval to a nondegenerate interval.
Every resulting class has growth $`1/r`$.

In particular the interval of attainable $`T(r)`$ values is
$`[B_p(r),B_p(r)+W_p]`$, with

```math
W_p=\frac{p!r^{2p+14}}{1-r}\longrightarrow\infty .
```

The term $`K=\sum_{j<M}t_jr^j`$ in the transfer lemma is independent
even of $`p`$ once $`p\ge M`$. In fact $`B_p`$ contains all permutations
of length at most $`p`$ as subpatterns of tags, so $`t_j=j!`$
for $`j<M`$.

**Adjusting the denominator.** Given a finite permutation class $`A`$,
let $`N_A=L\oplus A`$. Every element outside $`L`$ splits uniquely
immediately before its first sum-indecomposable block of length
greater than $`M`$, into an arbitrary $`L`$ prefix and a suffix
$`\beta\in A`$ whose first block is large. To see the forward claim,
any representation $`L\oplus A`$ must begin the $`A`$ part at or
before that first large block; truncate the $`A`$ part there and use
downward closure. The converse follows by construction. Thus

```math
(N_A)_n \sim a r^{-n}(1+J_A),\qquad
J_A=\sum_{\substack{\beta\in A\\
\text{first sum block has length}>M}}r^{|\beta|}.
```

Its derangements have vanishing proportion, since a singleton
in the long $`L`$ prefix is a fixed point, and omitting singleton
blocks lowers the exponential growth.

As $`A`$ varies the available $`J_A`$ values form an unbounded
increasing grid starting at zero with gaps at most $`r^{M+1}`$.
Precisely, let $`s_q`$ count length-$`q`$ permutations whose first
sum block exceeds $`M`$, and set $`J_q=\sum_{M<j\le q}s_jr^j`$.
Use all permutations of length at most $`q-1`$ and any $`h`$ of
the $`s_q`$ eligible permutations at length $`q`$, for each
$`0\le h\le s_q`$. These sets are finite classes and give every
point $`J_{q-1}+hr^q`$, connecting at the endpoints. Divergence
follows from $`s_q\ge(q-1)!`$ for $`q>M`$ (start with the maximum).

**Realizing a prescribed interior value.** Take $`0<x<1`$. Use
$`C=(L\ominus T)\cup N_A`$. Up to exponentially negligible terms
its two sources share exactly $`L`$: for large $`n`$, every member
of $`N_A`$ is sum-decomposable, whereas a skew sum with both
parts nonempty is skew-decomposable and cannot be sum-decomposable.
The empty-prefix exception in $`L\ominus T`$ contributes at most
$`t_n=o(r^{-n})`$. Their limiting derangement fraction is therefore

```math
\frac{T(r)-K}{T(r)+J_A}.
```

To arrange equality with $`x`$ we need $`J_A=((1-x)T(r)-K)/x`$.
As $`T(r)`$ runs through the interval for $`p`$, the right side runs
through an interval with length $`(1-x)W_p/x`$ tending to infinity.
Its lower end is bounded below by $`-K/x`$. For sufficiently large
$`p`$, its nonnegative portion has length greater than $`r^{M+1}`$,
so contains an available $`J_A`$. Choose the corresponding digit
sequence for $`T(r)`$. All these classes have growth $`1/r`$.
At the same growth $`1/r`$, $`L`$ gives 0 and $`L\ominus L`$ gives 1.
Indeed skew representations with both lengths >M are unique (both
factors are skew-indecomposable), and all are derangements since
both shifts have magnitude at least M. Their number is
$`\Theta(nr^{-n})`$, while splits with one short factor contribute
only $`O(r^{-n})`$.

**Rationals.** Write $`I`$ for increasing permutations and $`D_{\le j}`$
for decreasing permutations of lengths 0 to $`j`$. For $`0\le a<b`$
take the union of $`I\ominus D_{\le a}`$ with
$`I\oplus D_{\le(b-a)}`$. For $`n>2b`$, the first has exactly $`a`$
nonidentity members, all derangements: the increasing block shifts
by the positive tail length and the decreasing tail shifts by more
than any internal displacement. The second has the identity plus
$`b-a-1`$ nonidentity members, all with fixed points; tail lengths
0 and 1 coincide. The two sets share only the identity, because the
nonidentity members of one are skew decomposable and those of the
other sum decomposable. The resulting fraction is exactly $`a/b`$.
Finally $`I\ominus I`$ has all nonidentity rotations and their
proportion tends to 1.

**Prior work / novelty.** Vatter already gives the fractions $`k/(k+1)`$
from bounded decreasing tails in the final updates; the rational
construction is an elementary extension and not a separate result.
Variation on antichains and use of digit intervals have precedents in
permutation-class *growth-rate* spectra. The candidate contribution is
the transfer lemma and the denominator grid that together give the
entire spectrum, not the antichain or digit lemma in isolation.
Targeted searches by author, question, interval and antichain did not
find a matching derangement-spectrum result. The parent convergence
classification remains open here.
