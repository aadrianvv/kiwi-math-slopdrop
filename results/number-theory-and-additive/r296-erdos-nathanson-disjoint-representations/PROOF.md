# Superlogarithmically many disjoint representations without a minimal subbasis

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r296.md)

Let $`\mathbb N=\{1,2,\ldots\}`$. An asymptotic basis of order $`h`$ represents every sufficiently large integer by a sum of exactly $`h`$ elements, with repetitions allowed. A minimal such basis has no proper subset with this property.

**Theorem.** For every integer $`h\ge3`$ there exists $`A\subseteq\mathbb N`$ with the following properties:

1. Every sufficiently large $`m`$ has at least $`(\log m)^{31/30}`$ pairwise disjoint representations as a sum of exactly $`h`$ elements of $`A`$. In fact all summands in the entire chosen collection are distinct.
2. No subset of $`A`$ is a minimal asymptotic basis of order $`h`$.

Moreover, no subset is minimal for the property of representing all sufficiently large integers by **at most** $`h`$ summands either.

## Prior work and what is new

This answers [Erdős and Nathanson, *Partitions of bases into disjoint unions of bases*, J. Number Theory 29 (1988), 1–9, Part 3, Problem 3, p. 8](https://www.renyi.hu/~p_erdos/1988-25.pdf#page=8) negatively in every order $`h>2`$. The [abstract](https://www.renyi.hu/~p_erdos/1988-25.pdf#page=1) uses the **maximum** number $`f(m)`$ of disjoint representations. The [definitions and Theorems 4–5, pp. 5–6](https://www.renyi.hu/~p_erdos/1988-25.pdf#page=5), concern sums of exactly $`h`$ elements and use the wording “a maximal set”. Either interpretation works: every inclusion-maximal disjoint collection must intersect each representation in the family from assertion 1, and each of its members can meet at most $`h`$ of them. Hence even its size divided by $`\log m`$ tends to infinity. No constant depending on $`h`$ in the proposed logarithmic condition suffices. We make no claim of optimality of the exponent.

[Larsen and Larsen, Theorem 1](https://arxiv.org/pdf/2601.18507#page=1) constructed an order-two basis without a minimal subbasis and with a small positive logarithmic lower bound. We use the idea, going back to Erdős and Nathanson and developed there, of exceptional targets that test a subbasis on earlier elements. The positive theorem of [Erdős, Nathanson and Tetali (1995), Theorem 1](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1995-84.pdf#page=2) assumes additional uniform bounds on participation by each summand and on overlaps of solution sets for different targets.

The [catalogue version of Erdős #870](https://www.erdosproblems.com/870) asks about the **total** count using **at most** $`h`$ terms. [Turturean (June 2026), Theorem 1.1 and §§3–4](https://github.com/davidturturean/erdos-870/blob/a732dee/paper/erdos_870_paper.tex) gives a negative answer for every logarithmic constant. His sets lie in the union of the multiples of a fixed modulus greater than one and a finite set. Every target outside those multiples needs a summand from that finite set, so the disjoint count stays bounded along a subsequence.

[Koch (30 November 2026), version 2, Theorem 1](https://doi.org/10.5281/zenodo.24667305) gives even polynomially many representations by exactly $`h`$ distinct elements, with no minimal subbasis. In those examples the maximum disjoint count has a prescribed **finite** lower limit. The contribution here is that this disjoint count can instead be superlogarithmic for **every sufficiently large target**, still without a minimal exact-order subbasis.

## Method

We use two types of summands, $`hb`$ and $`hc+1`$ for $`b\in B`$, $`c\in C`$. The first set is dense in its residue class; the second contains short intervals. The targets $`hT+h-1`$ used for tests have only one possible type of exact representation: one $`B`$ and $`h-1`$ entries of $`C`$ in unscaled coordinates. This permits deleting all unintended representations by removing a sparse set of $`B`$ entries. Each test admits many disjoint representations, but using even one requires meeting a prescribed sample of earlier summands. We test density on local Bohr sets, not on all subsets. Fourier smoothing turns even a small forced density into every central sum of $`h`$ intervals; this uses $`h\ge3`$. Two separated choices for the $`C`$ interval evade the holes in $`B`$ except very near a test target. There we exclude old $`C`$ summands altogether, while planting disjoint representations of each nearby target. Thus any fixed $`C`$ summand in a subbasis is dispensable.

## 1. Local tests for sums of intervals

Fix $`h\ge3`$. For $`0<\delta<1`$ put

```math
 \tau=\delta^3/(10^8 h^4),\qquad D=\lceil\tau^{-2}\rceil.
```

For an integer interval $`I=[a-w,a+w]\cap\mathbb Z`$ with integral center and positive integral radius, set $`M=10hw+1`$ and $`v=\lfloor w/(10h)\rfloor`$. Use the following family of subsets of $`I`$:

* the central interval $`[a-v,a+v]\cap\mathbb Z`$;
* every set $`a+u+Z_\Gamma`$ for $`u\in\mathbb Z`$, $`|u|\le w/2`$, and $`\Gamma\subseteq\mathbb Z/M\mathbb Z`$ of size at most $`D`$, where

```math
 Z_\Gamma=\{z\in[-v,v]\cap\mathbb Z:\ \|z\xi/M\|_{\mathbb R/\mathbb Z}\le\tau
               \text{ for all }\xi\in\Gamma\}.
```

There are at most $`1+(2w+1)(M+1)^D`$ sets, by encoding a frequency list with blanks. Each set has size at least

```math
 (v+1)\lceil1/\tau\rceil^{-D}. \qquad\text{(1)}
```

Indeed, partition each circle coordinate into $`\lceil1/\tau\rceil`$ equal arcs and pigeonhole the images of $`0,\ldots,v`$ into the resulting boxes. Subtract a fixed member of a most populated box from its members. Say a subset of $`I`$ **passes at density $`\delta`$** if it has relative density at least $`\delta`$ in each of the local sets.

**Local lemma.** Let $`I_i`$ have centers $`a_i`$, common radius $`w`$, and passing subsets $`P_i`$ at density $`\delta`$, for $`1\le i\le h`$. There are $`\gg_h\delta^h w^{h-1}`$ ordered tuples from $`\prod_iP_i`$ summing to $`\sum_i a_i`$.

*Proof.* Write entries as their centers plus offsets. Choose the last $`h-3`$ offsets inside their central intervals, giving at least $`(\delta w/(10h))^{h-3}`$ choices. For each such choice the first three offsets must sum to some $`t`$ with $`|t|\le w/10`$.

On $`G=\mathbb Z/M\mathbb Z`$ use the indicator functions $`f_i`$ of $`P_i-a_i`$ for $`1\le i\le3`$, with normalized Fourier transform
$`\widehat f(\xi)=M^{-1}\sum_x f(x)e^{-2\pi i x\xi/M}`$.
Put $`\Gamma=\{\xi:|\widehat f_1(\xi)|>\tau\}`$; Parseval gives $`|\Gamma|\le D`$. Replace $`f_1`$ by the average $`g_1(x)`$ of $`f_1(x+z)`$ over $`z\in Z_\Gamma`$. Then

```math
 \|\widehat f_1-\widehat g_1\|_\infty\le 7\tau
```

by the phase bound $`2\pi\tau`$ on $`\Gamma`$ and the trivial $`2\tau`$ off it. Fourier inversion and Cauchy–Schwarz show that the weighted count of triples of sum $`t`$ changes by at most

```math
 M^2\cdot 7\tau \sum_\xi |\widehat f_2(\xi)\widehat f_3(\xi)|
 \le 7\tau M^2.
```

But $`g_1(x)\ge\delta`$ for $`|x|\le w/2`$. Taking the other two arguments in $`[-v,v]`$ gives a smoothed count at least $`\delta^3(w/(10h))^2`$, since $`|t|+2v\le w/2`$. The error is less than half this lower bound. Congruence modulo $`M`$ for the three original offsets is equality over the integers. Multiplying by the number of choices already made proves the lemma. $`\square`$

The lemma permits coinciding intervals. Fix a type for each slot, so that its entry $`x`$ maps to the actual summand $`hx`$ or $`hx+1`$. If $`\delta^h w`$ is sufficiently large in terms of $`h`$, the lemma gives $`\gg_h\delta^h w`$ representations with all their summands distinct, including across representations. Indeed, tuples with an equality between two actual summands number $`O_h(w^{h-2})`$ by identifying the two entries and using the sum equation. Each tuple selected greedily eliminates $`O_h(w^{h-2})`$ tuples sharing a summand by fixing one slot and using the same equation.

## 2. Scales and samples

Fix

```math
 p=h-1,\qquad d=2h-1,\qquad \lambda=\frac1{10^5 h^3}.
```

Start with a sufficiently large integer $`X_1`$, and put

```math
 X_{j+1}=\left\lceil\exp((\log X_j)^{4/3})\right\rceil,\quad
 P_j=\lceil X_j^{2/3}\rceil,\quad
 Y_j=\lfloor X_j^{1/4}\rfloor,\quad
 L_j=\lfloor X_{j-2}^{1/10}\rfloor,\quad
 w_j=\lfloor X_{j-2}^{1/20}\rfloor.
```

Use $`X_{-1}=X_0=X_1`$ for initialization. All estimates are for fixed $`h`$ and sufficiently large stages. Write $`X,Y,L,w`$ for the current stage's parameters, omitting subscripts. At stage $`j`$ include in $`C`$ two helper intervals of radius $`w`$ with centers

```math
 y_1=Y,\qquad y_2=dY.
```

All previous $`C`$ entries will be $`\le(10h+1)X_{j-1}=o(Y)`$, and $`w=o(L)`$. We start $`B`$ as all of $`\mathbb N`$ and remove entries at stage $`j`$ only in $`[X_j^{3/4},(10h+2)X_j]`$. No points of $`C`$ are ever removed.

At stages 1 through 4 add just the helpers. For $`j\ge5`$ take

```math
 \delta_j=\frac{\lambda}{10^4}(\log X)^{-1/30},\qquad
 \ell_j=\left\lceil4(\log X)^{31/30}\right\rceil.
```

Use the following local sets from §1, all with parameter $`\delta=\delta_j`$:

* those for every integer-centered interval of radius $`w_{j-2}`$ contained in $`B\cap[1,2P_{j-1}]`$;
* those for the two helper intervals of stage $`j-2`$ in $`C`$.

These intervals in $`B`$ are already final since $`2P_{j-1}<X_j^{3/4}`$. The logarithmic spacing was chosen for two inequalities. For $`s=\log X_j`$ we have $`\log X_{j-i}\sim s^{(3/4)^i}`$ for $`1\le i\le4`$, and $`D=O_h(s^{1/5})`$. The log of the number of local sets is

```math
 O_h\big((D+1)\log X_{j-1}\big)=O_h(s^{1/5+3/4})=o(s).
```

For each such set $`S`$, (1) gives

```math
 \log |S|\ \ge\ \log w_{j-2}-O_h(1+s^{1/5}\log s)
 \gg_h s^{(3/4)^4},
```

since $`\log w_{j-2}\sim s^{(3/4)^4}/20`$ and $`(3/4)^4>1/5`$. Also $`|S|\le 2w_{j-2}+1=X^{o(1)}`$.

For each $`S`$, choose $`\lceil X^\lambda\rceil`$ samples of $`\ell=\ell_j`$ **distinct** entries each so that every subset of $`S`$ meeting all samples has size at least $`\delta_j|S|`$. This is possible: a uniform sample without replacement avoids any particular subset of size $`<\delta_j |S|`$ with probability at least

```math
 (1-2\delta_j)^\ell\ge X^{-\lambda/10}
```

for large $`X`$, since $`\ell=o(|S|)`$ and $`4\delta_j\ell\le(\lambda/10)\log X`$. For independent samples the probability that some such subset meets all of them is at most
$`2^{|S|}\exp(-X^{9\lambda/10})<1`$. Choose a successful family separately for every $`S`$.

Each sample is to have its own integer test target $`T_\nu\in[10hX,(10h+1)X]`$ in the unscaled coordinates. Its entries are called $`b_i`$ for a $`B`$ sample, $`c_i`$ for a $`C`$ sample, with $`i`$ indexing entries within this particular sample. All entries are at most $`2P_{j-1}=o(Y)`$. Crucially, every tested $`c_i`$ lies in one of the stage $`j-2`$ helper intervals, so

```math
 c_i\ge Y_{j-2}-w_{j-2}>3L
```

for large $`X`$, since $`L=\lfloor X_{j-2}^{1/10}\rfloor`$. This permits us to prohibit very old $`C`$ entries even at a test for $`C`$.

## 3. Planting representations and removing holes

At each $`T_\nu`$ plant $`\ell`$ representations

```math
 b+c^{(1)}+\cdots+c^{(p)}=T_\nu.
```

Every variable named $`U`$ is fresh, independent even of the other $`U`$'s in the same representation. Entries called new are put into $`C`$; reserved entries must stay in $`B`$.

**For a $`B`$ sample,** use the tested $`b_i`$ with $`p`$ new $`C`$ entries

```math
  U_1,\ldots,U_{p-1},\qquad T_\nu-b_i-\sum_{a=1}^{p-1}U_a.
```

**For a $`C`$ sample,** use the tested $`c_i`$ with $`p-1`$ new $`C`$ entries $`U_1,\ldots,U_{p-1}`$ and the reserved $`B`$ entry

```math
  T_\nu-c_i-\sum_{a=1}^{p-1}U_a.
```

In addition, for each integer $`e`$ with $`1\le |e|\le L`$, plant $`\ell`$ representations for $`T_\nu+e`$, each with $`p`$ new $`C`$ entries $`U_1,\ldots,U_p`$ and reserved $`B`$ entry

```math
 T_\nu+e-\sum_{a=1}^p U_a.
```

There are no other additions to $`C`$ beyond the helpers. In these prescriptions choose

```math
 T_\nu\in[10hX,(10h+1)X],\qquad U_a\in[2X,3X].
```

All new non-helper $`C`$ entries and all reserved $`B`$ entries lie in $`[X,(10h+1)X]`$ for large $`X`$.

**Separation.** Call the $`T_\nu`$ and all $`U`$'s the free variables of the stage. Choose their integer values so that every nonzero integer linear form in them with coefficient $`\ell^1`$ norm at most $`10h^2`$ has absolute value greater than $`X^{4/5}`$. Indeed there are at most $`X^{2\lambda}`$ samples by §2 and at most $`p(2L+1)\ell=X^{o(1)}`$ additional variables per sample. The number of free variables is thus at most $`X^{3\lambda}`$. Independent uniform choices give failure probability $`O(X^{-1/5})`$ per form by fixing all but one variable. There are $`O_h(X^{30h^2\lambda})`$ forms, so the union bound suffices.

The **label** of an entry or expression is its formal linear part in these free variables, regarding earlier entries, helper entries, tested entries and shifts $`e`$ as constants. The free variables are formal independent basis vectors when comparing labels. Each $`C`$ entry has label zero if old or a helper, and otherwise $`U`$ or $`T_\nu-\sum_{a=1}^{p-1}U_a`$ as specified above. Each $`C`$ entry differs from its evaluated label by $`O_h(Y)`$, and each label has coefficient norm at most $`h`$. All uses below of separation involve at most two targets, $`2p`$ entries of $`C`$ and two reserved entries. Thus the relevant coefficient norms are at most $`10h^2`$, and the discarded constants and allowed errors are $`O_h(Y)=o(X^{4/5})`$. Consequently an equality up to $`O_h(Y)`$ requires equality of labels.

In particular, the targets are well separated and within each prescribed collection of $`\ell`$ representations all summands of each type are distinct: the tested entries are distinct and the fresh entries of each type have distinct nonzero labels. Different types give distinct actual summands modulo $`h`$.

Write $`C_{\le j}`$ for all $`C`$ entries through this stage, and $`\Sigma(\mathbf c)=\sum_{a=1}^p c^{(a)}`$ for a tuple from $`C_{\le j}^p`$, including tuples with repetitions. For each $`\nu`$ remove from $`B`$ every positive integer $`b`$ satisfying either of the following rules for some $`\mathbf c`$:

1. $`b+\Sigma(\mathbf c)=T_\nu`$ and this is not one of the prescribed exact representations for $`\nu`$, up to permuting the $`C`$ entries.
2. $`|b+\Sigma(\mathbf c)-T_\nu|\le L`$ and $`\min_a c^{(a)}\le L`$.

We verify that these rules work simultaneously.

**Small numbers are safe.** The label of $`T_\nu-\Sigma(\mathbf c)`$ vanishes only when $`\mathbf c`$ is exactly the $`p`$ fresh entries from one $`B`$ test representation at this $`\nu`$. Indeed exactly one dependent entry with label $`T_\nu-\sum_{a=1}^{p-1}U_a`$ is needed by comparing target coefficients. Canceling its negative coefficients requires each of the $`p-1`$ companion entries, filling all slots. In that case the residual is exactly $`b_i>0`$, not removed by that tuple under rule 1, and all its $`C`$ entries exceed $`L`$. In every other case any positive integer removed by that tuple has size at least $`X^{4/5}-O_h(Y)>X^{3/4}`$. It is at most $`(10h+1)X+L<(10h+2)X`$. This proves the claimed removal range and protects every tested $`b_i`$.

**Reserved numbers are safe.** For a reserved $`B`$ entry of label $`T_\nu-\sum_{a=1}^{p-1}U_a`$ from a $`C`$ test, either rule at $`T_\mu`$ requires

```math
 T_\mu-\mathrm{label}(\Sigma(\mathbf c))=T_\nu-\sum_{a=1}^{p-1}U_a.
```

Each of the indicated $`U`$'s occurs as a coefficient in just one $`C`$ entry, namely that entry $`U`$ itself. Thus those $`p-1`$ entries must occur. Then $`\mu=\nu`$ and the remaining entry has label zero, by comparing coefficients of the independent target variables. An exact equality requires the remaining entry to be $`c_i`$, hence is prescribed. Rule 2 would require the remaining entry to be at most $`L`$ and at distance at most $`L`$ from $`c_i>3L`$, impossible. For a reserved entry of label $`T_\nu-\sum_{a=1}^pU_a`$ at offset $`e\ne0`$, matching labels forces exactly the $`p`$ entries $`U_1,\ldots,U_p`$ and $`\mu=\nu`$. Their actual sum with the reserved entry is $`T_\nu+e`$, and all entries are larger than $`L`$. Neither rule applies. Earlier and later stages cannot affect the reserved numbers since the removal ranges are disjoint.

The number of holes made at stage $`j`$ is at most $`X^{1/30}`$ for large $`X`$. Indeed $`|C_{\le j}|\le X^{4\lambda}`$ by the bound on new variables, the helper sizes and $`(10h+1)X_{j-1}=X^{o(1)}`$. Multiply its $`p`$-th power by the number of targets and by $`2L+1`$, using $`(4p+3)\lambda<1/30`$. This completes the construction. All choices are finite, and all the stated estimates apply simultaneously from a sufficiently large $`X_1`$ onward.

At every test target $`T_\nu`$ the only representations by one $`B`$ and $`p`$ entries of $`C`$ are therefore exactly the planted ones. Within distance $`L`$ of $`T_\nu`$ no such representation uses any $`C`$ entry at most $`L`$, and all these integers have $`\ell`$ disjoint planted representations. Future $`C`$ entries exceed $`(10h+2)X`$ and cannot change these assertions.

For the at-most-$`h`$ convention we also note that $`\Sigma(\mathbf c)=T_\nu`$ alone is impossible. In fact $`|\Sigma(\mathbf c)-T_\nu|\le L`$ requires a vanishing label for the difference, which by the small-number argument forces the $`p`$ fresh entries of a $`B`$ test. Their sum is $`T_\nu-b_i`$ with $`b_i>0`$, and none of them is at most $`L`$.

## 4. Finding intact intervals

Assign every sufficiently large integer $`n`$ to the unique stage $`j`$ with

```math
 P_j\le n<P_{j+1}.
```

For its stage write $`X,Y,L,w,y_1,y_2`$ as above. All statements below are for sufficiently large $`j`$. For any $`0\le r\le p`$ we seek $`h`$ intervals of radius $`w`$ with their centers summing to $`n`$. We want $`h-r`$ intervals of type $`B`$, entirely in $`B`$ and in $`[1,2P_{j+1}]`$, and $`r`$ intervals of type $`C`$, chosen from the two current helpers. Intervals may be repeated.

For $`r<p`$ use the first helper $`r`$ times. Choose $`h-r-1\ge1`$ centers of type $`B`$ independently among the integers in $`[n/(4h),n/(2h)]`$ and take the last center to complete the sum to $`n`$. All these $`B`$ intervals are well inside $`[1,2P_{j+1}]`$ since $`Y=o(n)`$. No future hole can occur there, and at most $`X^{1/30}+(10h+2)X_{j-1}`$ holes have been made through this stage. Thus the number of forbidden centers is at most

```math
 (2w+1)(X^{1/30}+(10h+2)X_{j-1})=o(n).
```

A union bound on the freely chosen centers and the determined one gives a successful choice; fixing all but one free center, the last center varies injectively.

Now let $`r=p`$ and suppose $`n`$ is outside all the current test windows, that is, $`|n-T_\nu|>L`$ for every $`\nu`$. Try using a single helper $`p`$ times, with the $`B`$ interval centered at $`n-py_i`$, for $`i=1,2`$. Both candidate $`B`$ intervals are above all earlier holes and below all later holes. If both are spoiled, the two rules of §3 give

```math
 \begin{aligned}
 n&=T_\nu-\Sigma(\mathbf c)+pY+O(L+w),\\
 n&=T_\mu-\Sigma(\mathbf c')+pdY+O(L+w)
 \end{aligned}
```

where $`\mathbf c,\mathbf c'\in C_{\le j}^p`$.

Separation first gives equality of the labels of $`T_\nu-\Sigma(\mathbf c)`$ and $`T_\mu-\Sigma(\mathbf c')`$. After canceling them, the remaining non-negligible terms on the scale $`Y`$ can come only from the helpers. Indeed old entries and constants $`b_i`$ are $`o(Y)`$, and each helper entry is $`Y+o(Y)`$ or $`dY+o(Y)`$. Write $`\iota(c)`$ for $`1`$ or $`d`$ at the corresponding helper and $`0`$ otherwise. Dividing by $`Y`$ and using integrality gives

```math
 \sum_{a=1}^p\iota(c'^{(a)})-\sum_{a=1}^p\iota(c^{(a)})=p(d-1).
```

If the first sum were below $`pd`$, it would be at most $`pd-d+1<pd-p`$, impossible. Thus every entry of $`\mathbf c'`$ comes from the second helper, and the second sum equals $`p`$. As $`d>p`$, every entry of $`\mathbf c`$ comes from the first helper. Rule 2 is inapplicable because all these entries exceed $`L`$. Consequently the first hole is exactly $`T_\nu-\Sigma(\mathbf c)`$ and lies within $`w`$ of the first proposed center. Hence $`|n-T_\nu|\le(p+1)w<L`$, a contradiction. At least one choice works.

## 5. Disjoint representations and nonminimality

Set

```math
 A=\{hb:b\in B\}\cup\{hc+1:c\in C\}.
```

For $`m=hn+r`$ with $`0\le r<h`$ and $`P_j\le n<P_{j+1}`$, use $`h-r`$ entries from $`B`$ and $`r`$ from $`C`$ in unscaled coordinates. In all cases covered by §4, apply the local lemma to the full intervals, with density parameter $`\delta_{j+2}`$. This gives $`\gg_h\delta_{j+2}^h w_j`$ pairwise disjoint representations with all summands distinct. This suffices since

```math
 \log m=O_h(\log X_{j+1}),\qquad
 \delta_{j+2}^h w_j/(\log X_{j+1})^{31/30}\longrightarrow\infty:
```

indeed $`\log w_j\sim(\log X_{j+2})^{(3/4)^4}/20`$, whereas the other factors in the ratio are powers of logarithms. For the remaining case $`r=p`$, $`|n-T_\nu|\le L_j`$, the $`\ell_j`$ planted representations suffice since $`m=O_h(X_j)`$ and $`\ell_j=\lceil4(\log X_j)^{31/30}\rceil`$. This proves assertion 1.

Suppose $`A'\subseteq A`$ represents every sufficiently large integer by exactly $`h`$ elements, or alternatively by at most $`h`$ elements. Write $`B',C'`$ for its two sets of unscaled coordinates. Every sufficiently late $`hT_\nu+p`$ must be represented by $`A'`$. By reduction modulo $`h`$ this requires exactly $`p`$ entries of $`C'`$ and one entry of $`B'`$, except that the at-most convention could allow the $`p`$ entries of $`C'`$ alone. This last possibility was ruled out in §3. Hence by §3 each such representation uses a tested entry, so $`B'`$ or $`C'`$ as appropriate meets the corresponding sample. Consequently, by §2, for all sufficiently large $`j`$ the portions of $`B',C'`$ in **every** interval used in §4 pass all the local tests at density $`\delta_{j+2}`$: they were tested at stage $`j+2`$.

There must be a $`c_*\in C'`$ since residue $`p`$ must occur. We show that $`hc_*+1`$ can be deleted. In all cases where §4 provided intervals, apply the local lemma to the passing subsets. The resulting disjoint representations in $`A'`$ include one avoiding $`hc_*+1`$ once $`j`$ is large. In the remaining test windows of residue $`p`$, the representation in $`A'`$ exists by hypothesis, and **every** representation in $`A`$ of the stipulated length avoids $`hc_*+1`$ once $`L_j\ge c_*`$, by §3 including its last paragraph. Thus all sufficiently large integers are still represented after deletion. This proves both nonminimality claims.
