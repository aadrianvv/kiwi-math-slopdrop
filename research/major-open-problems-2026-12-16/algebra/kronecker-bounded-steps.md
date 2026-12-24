# Asymptotic universality of self-conjugate squares with bounded boundary steps

For a partition $D$ write $D'$ for the conjugate, $|D|$ for the number of boxes, and $d_i$ for its successive row lengths. Row multiplicities only count positive lengths. Row drops include the drop to zero. Write $D\sqcup E$ for the sorted union of rows and $D+E$ for the sorted union of columns (componentwise sum).

**Theorem.** For every fixed $b\ge1$ there is $N_0(b)$ such that if $D=D'\vdash N\ge N_0(b)$ has every row multiplicity at most $b$, then
$$
 g(D,D,\lambda)>0\qquad\text{for every }\lambda\vdash N.
$$
Equivalently one can bound the drops, since transposition exchanges these two bounds. This includes all sufficiently large staircase-like partitions of Li and all sufficiently large carets. It does not impose a Plancherel-typicality hypothesis, or exclude any target shape for these sources. The asymptotic qualification is essential to this statement: no finite verification for all smaller orders is asserted.

## 1. Inputs and scales

Work over $\mathbb C$. Say $D$ supplies $\nu$ if $g(D,D,\nu)>0$. We use the following inputs.

* By the usual semigroup property, if $D,E$ supply $\mu,\nu$ then $D\sqcup E$ supplies $\mu+\nu$ (transpose both source factors before and after the componentwise sum). $D'$ supplies exactly the same targets as $D$. For $D=D'$ we can also transpose the target.
* In the cyclic module of the polytabloid pair with the second filling reflected within each row, a cut at any strict drop supplies the induction of the two cyclic modules; cuts can be iterated. An equal-row block supplies the trivial type therein. See §1 of the companion [*A linear Durfee range for the caret tensor-square conjecture*](caret-linear.md) for the exact projection. In particular a partition all of whose equal-row packets have size at most $L$ supplies any target of its own size $n$ and height at most $n/L$ by Young's rule. We also use the **cyclic** universality of every staircase $\rho_j=(j,\ldots,1)$, [OpenAI, Theorem 3.1](https://mathcommunity.github.io/oai-math-revised/papers/A-Cyclic-Polytabloid-Proof-of-Saxls-Conjecture-September-24-2026/paper.pdf) or [Slonim, Lemma 1.2](https://arxiv.org/pdf/2612.02906#page=2).
* By §§1–2 of [*A uniform Kronecker support region for sources of bounded row multiplicity and gap*](kronecker-horn.md), a reflected band of $a\ge64$ rows of lengths at most $M$, spread $\Delta$, with $a^3\le M$, has a cyclic constituent of height $\le a^2$, width $\le64M/a+2a\Delta$. Given constituents of heights $\le A$ and widths $\le B$ with total size $n$, their outer induction includes every target of that size, width $W$ and height $H$ satisfying $3AW+2BH\le n$.

Let $m=\sqrt N$, $C=10(b+1)$, $s_0=100 C^2$, $B_0=s_0 b$, and $\epsilon=(1000 B_0 C)^{-2}$. All asymptotics below are for fixed $b$ as $m\to\infty$; all implied constants can depend on $b$. We round positive powers of $m$ down when used as integer counts. We use
$$
 L=\lfloor m^{.001}\rfloor,\quad u=\lfloor m^{.65}\rfloor,\quad
 v=\lfloor m^{.95}\rfloor,\quad h_0=\lfloor m^{.98}\rfloor,\quad
 W_0=\lfloor m^{1.02}\rfloor,\quad H_1=\lfloor m^{1.04}\rfloor .
$$
The width and height of $D$ are at most $Cm$: $t$ rows of multiplicity at most $b$ require at least $t(t+1)/(2b)$ boxes, and transpose.

## 2. Two supply statements

**Regular packets.** Let $E$ have row lengths at most $Cm$, size $n\le N$ with $n\gg m^{1.999}$ (meaning a positive constant times that power), bounded row multiplicities $O(1)$, and drops $O(L)$. Then $E$ supplies any target $\xi$ of size $n$ satisfying either

1. height at most $h_0$, or
2. height at most $H_1$ and containing a $v\times v$ square.

The first follows from the equal-row packet bound $O(m)$ and $1.999-.98>1$. For the second let $w_0=\lfloor m^{1.3}\rfloor$. We may arrange a cut into some initial equal-row packets and the remaining source bands, paired with a subdiagram $\beta\subseteq\xi$ of width at most $3w_0$ and size at least $v^2$, so that any occurrence of $\beta$ from the remaining bands induces with the trivial types of the initial packets to contain $\xi$.

Indeed if $\xi_1\le 2w_0$ take $\beta=\xi$ and no initial packets. Otherwise write $T(w)=\sum_i(\xi_i-w)_+$, $t(w)=\#\{i:\xi_i>w\}$, and bound every equal-row packet size by $K m$ with $K$ fixed. For some integer $w\in[w_0,2w_0)$,
$$
 T(w)\ge 4Km\,t(w).
$$
If not, $T(w+1)=T(w)-t(w)<(1-1/(4Km))T(w)$ throughout, giving $T(2w_0)<1$. Take the longest prefix of whole equal-row packets of size $P\le T(w)$. The truncated diagram of width $w$ contains the square; enlarge it inside $\xi$ by the remaining $T(w)-P<Km$ boxes, to get $\beta$ of size $n-P$ and width at most $3w_0$. The skew diagram $\xi/\beta$ has at most $t(w)$ rows and $P\ge Km\,t(w)$ boxes. Its skew character has a constituent, and every such constituent has height at most $t(w)$, e.g. by the lattice-word tableau rule, since entries in the $i$th row cannot exceed $i$. Thus its partition dominates the packet sizes, and Young's rule and skew reciprocity give the claimed induction.

Group the remaining rows greedily into bands of at least $\lfloor m^{.18}\rfloor$ rows, never breaking a tie, appending a final undersized remainder to the preceding band. There are enough rows since $|\beta|\ge v^2$ and lengths are at most $Cm$. Each band has height $a\asymp m^{.18}$ and spread $O(aL)$. Applying the narrow constituent bound with $M=\lceil Cm\rceil$ gives types of height $O(m^{.36})$ and width $O(m^{.82})$. Their Horn test against $\beta$ costs
$$
 O(m^{.36+1.3}+m^{.82+1.04})=o(v^2).
$$
All cuts are at strict drops, so the cyclic induction proves the regular-packet statement.

**Last staircase.** Suppose $J\asymp m$, $J\le Cm$, and $P$ consists of $\rho_{J-2u}$ and any $u$ distinct extra rows from the top $2u$ lengths of $\rho_J$. Then $P$ supplies any target of the same size

* containing a $v\times v$ square, or
* having $\gg N$ boxes in columns of height at most $h_0$.

For the square case group the extra rows into bands of heights $a\asymp m^{.08}$ as above. The spread is $\le2u$, so the narrow types have widths $O(m^{.92}+m^{.73})<v$, and their heights sum to $O(u m^{.08})<v$. Stack their rows by sorted union, which occurs in their induction by transposed highest weight. The resulting diagram sits inside the target. For the other case, the first $i\le h_0$ rows of the target contain at least $Ji$ boxes by averaging the short columns, since $J h_0=o(N)$. Fill the first as many boxes as the total of the extra rows in row order. This subdiagram dominates the extra-row list, since each length is at most $J$ and $u\le h_0$, so is supplied by the cyclic cut into trivial types. In either case the skew remainder has a constituent of size $|\rho_{J-2u}|$; the staircase supplies every such type in its cyclic module. Induce across the strict drop.

## 3. Short-column arithmetic and a self-conjugate cut

The following subset-sum consequence follows directly from [Bringmann–Wellnitz, Theorems 4.1 and 4.3](https://arxiv.org/pdf/2010.09096#page=10). For any multiset $X$ of positive integers at most $h_0$, total $S\asymp N$, there is $1\le d\le h_0$ such that every multiple of $d$ between $S/4$ and $S/2$ is attainable. Indeed with $n=|X|$ counting multiplicities, $\mu$ the maximum multiplicity and $M$ the largest entry, $n^2/(\mu M)\ge n/M\gg m^{.04}$, more than the polylogarithmic density required. The lower threshold $(4+2C_\lambda)\mu MS/n^2$ in their Theorem 4.3 is $o(S)$ since $C_\lambda=O(\log(2\mu))$. Their proof takes the divisor from Theorem 4.1; at least $3n/4$ items are divisible by it, so $d\le M$. The zero residue always occurs.

Suppose we are given target columns of heights at most $h_0$ of total weight $A$, where $2\epsilon N\le A\le N/2$. We can use some of these columns in two packets supplied by removing rows and then columns from $D$, leaving

* between $0$ and $2\epsilon N$ of this weight unused;
* a self-conjugate source $D_1$ of size at least $N/2$, sides $\le Cm$, and multiplicities and drops $\le B_0$.

Here are the exact choices. If $r_D$ is the Durfee size of $D$, take indices $i_1<i_2<\cdots<i_l$ up through $r_D$ **excluding all multiples of $s_0$**, and set
$$
 F(a)=2\sum_{j=1}^a d_{i_j}-a^2,\qquad 0\le a\le l.
$$
This counts the union of those $a$ rows and corresponding columns, is increasing with increments at most $2Cm$, and reaches at least $.98N$: taking all Durfee indices would give $N$, and the exclusions cost at most $2Cm\cdot Cm/s_0$. Put $\eta=\epsilon/(1000 C^2)$. Reserve two disjoint identical multisets of target columns each of weight $S=\eta N+o(N)$: pair equal heights, losing at most $h_0^2=o(N)$ weight, and take pairs up to this threshold. Obtain the divisor $d$ for this common seed by the preceding paragraph.

Choose the largest multiple $a$ of $d$ at most $l$ with $F(a)\le A-\epsilon N$. Then $F(a)=A-\epsilon N+o(N)$ since $d=o(m)$, and for large $m$
$$
 a\ge\epsilon m/(4C),\qquad r_D-a\ge l-a\ge m/(5C).
$$
Among $i_1,\ldots,i_{a+d-1}$, choose $a$ indices $I$ so that $\sum_{i\in I}d_i\equiv0\bmod d$. This follows by successively extracting $a/d$ zero-sum groups of size $d$ by the Erdős–Ginzburg–Ziv theorem, since the last extraction still starts with $2d-1$ elements.

Remove those rows, of total weight $R=\sum_{i\in I}d_i$, and then the corresponding columns of the remaining shape, of weight $Q=R-a^2$: all selected intersections belong to the Durfee square. Both weights are multiples of $d$, their sum is $A-\epsilon N+o(N)$ since at most $d-1$ choices changed, and $R\ge Q\ge a(r_D-a)\ge 50\eta N$. The remaining shape $D_1$ is self-conjugate. Between consecutive retained row indices at most $s_0-1$ were skipped. Deleting the columns acts on retained lengths by a nondecreasing $1$-Lipschitz integer map taking zero to zero, so drops including the last are at most $s_0 b$. By symmetry this bounds multiplicities too.

To realize $R,Q$, group the nonreserved target columns into blocks of at most $d$ columns of total weight divisible by $d$, until fewer than $d$ remain (among $d$ consecutive terms two partial sums, including zero, agree modulo $d$). Each block and the remainder weigh at most $dh_0=o(N)$. For each desired weight in succession take blocks until the deficit first falls to at most $S/2$. There is enough mass since $R+Q=A-\epsilon N+o(N)$ and $2S<\epsilon N/2$; the deficit is at least $S/4$ and divisible by $d$, so fill it from its own seed. Each removed source packet has bounded row multiplicities (the second, transposed packet has lengths $d_i-a$), side lengths $\le Cm$, and weight $\gg N$. Hence each supplies its columns by the equal-row bound and $h_0=o(m)$. The paired removal is compatible with the semigroup rule: after removing the first packet transpose both remaining sources, remove the second by row union and transpose back.

## 4. Preparing the target

Let $r$ be the Durfee size of $\lambda$. Set the cutoff $w=r$ if $r\le h_0$, and $w=W_0$ otherwise. We can transpose $\lambda$ initially so the weight $A$ of the columns with indices $j>w$ is at most $N/2$: the analogous two tails are disjoint since $w\ge r$. Each of these columns has height at most $h_0$ (for $W_0$ use $N/(W_0+1)<m^{.98}$).

If $A\ge2\epsilon N$ apply §3; otherwise do nothing, setting $D_1=D$. Transpose the remaining target, allowed because $D_1$ is self-conjugate, and call it $\nu$. Thus $n_1=|\nu|=|D_1|\ge N/2$, and the following alternatives hold.

* **Short case** $r\le h_0$. All but at most $3\epsilon N$ boxes of $\nu$ are in columns of height at most $h_0$. Indeed the first $r$ rows before this last transposition contained at most $r^2+2\epsilon N$ boxes after the removal.
* **Square case** $r>h_0$. All but at most $3\epsilon N$ boxes of $\nu$ are in columns of height at most $H_1$. Indeed the rows before the last transposition with length $z>H_1$ contribute at most $(1-W_0/H_1)^{-1}$ times their weight beyond $W_0$. The Durfee square is unchanged, so $\nu$ has at least $r-N/H_1\gg m^{.98}$ columns of heights in $[h_0,H_1]$.

Call the columns meeting the respective upper bound **available**. No further transposition of a target is needed.

## 5. Three adjustable packets and a staircase

Here is the source construction. A list with $\asymp m$ distinct positive lengths at most $Cm$ and bounded drops will be indexed by **increasing distinct lengths** $x_1<\cdots<x_j$. The following selection details are useful to track both the congruence and the regularity of all removed packets.

**First removal.** Apply this to $D_1$: there are at least $m/(2CB_0)$ distinct lengths by its width and drop bounds. Let $s\le B_0$ be a difference between neighboring lengths occurring $\gg m$ times. A residue modulo $s$ is called rare if fewer than $100(B_0+1)^3$ distinct lengths have that residue. At every rare length leave all copies untouched. At every other length put all copies except one in the first packet $E_1$. We will move some of the last copies too.

For each nonrare residue reserve $s-1$ indices of that residue as switches, pairwise separated by at least four indices across all switches. This is possible greedily by the chosen constant. Divide the index list into intervals of $L$ indices and a possible shorter last interval. In the middle half of each full interval choose one index of nonrare residue away from switches (distance at least four), and obligatorily move its last copy. This is possible since the number of exceptions and switches is bounded. Call these obligatory deletions the skeleton.

Use two kinds of disjoint donor pairs of indices. They avoid rare indices, switches and skeleton indices, with at least four indices' distance between different pairs and from the switches and skeleton. Distances here refer to the endpoints; a pair need not enclose an empty interval.

1. Choose $u$ pairs of consecutive indices with length difference $s$. Only $O(m/L+u+1)=o(m)$ of the candidate pairs are ever excluded by the separation requirements.
2. Choose $u$ further pairs with both lengths in the same residue modulo $s$ and length differences between $m^{.55}$ and $K m^{.55}$ for some fixed $K$. At each choice $\gg m$ admissible distinct lengths remain. Partition $[1,Cm]$ into intervals of length $K m^{.55}$. With $K$ sufficiently large, by averaging some interval has more than $s(m^{.55}+1)$ admissible lengths, so two of one residue are far enough apart. Their index separation also tends to infinity by bounded drops.

From each pair move exactly one last copy, initially the smaller. Fix a choice of switches to move so the weight $e_1$ now in $E_1$ is divisible by $s$. Indeed its pre-correction residue belongs to the subgroup generated by the nonrare residues, and any combination uses coefficients $0,\ldots,s-1$ modulo $s$. The small pairs now supply every increment $0,s,\ldots,us$, and changing the large pairs in any fixed prefix order shifts this range by steps divisible by $s$ and at most $us$. Hence all multiples of $s$ from $e_1$ to at least $e_1+c m^{1.20}$ are attainable for some constant $c>0$ (restrict to multiples in that interval).

Write $D_1=E_1\sqcup T$. In every realization $E_1$ has bounded multiplicities, drops $O(L)$ by its skeleton, and size $\gg m^{1.999}$: in the upper half of the index list there are $\gg m/L$ skeleton lengths $\gg m$. The lengths entirely removed are pairwise nonadjacent, so $T$ has bounded drops (including to zero), and all but $O(1)$ of its distinct lengths occur once. Only $o(m)$ distinct lengths were removed entirely.

**Second removal.** In $T'$ all row lengths from $1$ to $\ell(T)$ occur except $O(1)$ missing values. Indeed the distinct lengths of $T'$ are the cumulative multiplicities of $T$ from the top. Their multiplicities in $T'$ are the corresponding drops of $T$, hence bounded. Moreover the **repeated** lengths of $T'$ form an $O(L)$-dense list in $[1,\ell(T)]$: each interior skeleton omission in $T$ leaves neighboring retained distinct lengths separated by at least two. Their gap yields a repeated length in $T'$. The distances between these cumulative counts and to either endpoint are $O(L)$ since multiplicities are bounded and the skeleton in the original index list occurs every $O(L)$ positions.

Remove to $E_2$ all extra copies in $T'$, keeping one per distinct length. Apply the same skeleton and donor-pair procedure to these retained copies with $s=1$, no rare residues or switches: there are $\gg m$ consecutive differences one since only $O(1)$ values are missing. Thus all integer weights from some $e_2$ to $e_2+c' m^{1.20}$ are attainable. In
$$T'=E_2\sqcup U,$$
$E_2$ again meets the regular-packet source conditions of §2 (already the repeated lengths are $O(L)$-dense). $U$ is distinct with bounded drops and a new skeleton of omissions. As before only $o(m)$ distinct lengths were deleted.

**Third removal.** With $J=\ell(U)$, $U'$ therefore contains all lengths $1,\ldots,J$ with bounded multiplicities; its repeated lengths are $O(L)$-dense by the new skeleton. Put all extra copies in $E_3$, plus any $u$ of the top $2u$ retained lengths. The resulting integer weight runs through an interval $[e_3,e_3+u^2]$: starting with the $u$ smallest in that range, add any nondecreasing list of $u$ increments from $0$ to $u$, whose sum can be prescribed by balancing. Thus
$$ U'=E_3\sqcup P, $$
where $E_3$ meets the regular-packet source conditions, and $P$ meets the last-staircase source conditions of §2.

These are successive choices: later intervals can depend on earlier selections. Uniformly for every selection,
$$
 J\ge m/(4CB_0),\qquad |P|\ge |\rho_{J-2u}|\ge 100\epsilon N
$$
for large $m$, since $D_1$ started with at least $m/(2CB_0)$ distinct lengths and the losses total $o(m)$. Sides never increase under row deletion and transposition beyond the original bound $Cm$.

## 6. Matching the choices

Only $E_1$ needs the modulus $s$, known before any matching. In the square case reserve four disjoint sets of $v$ columns each of height in $[h_0,H_1]$, one per $E_i$ and one for $P$. For the first reservation take between $v$ and $v+s-1$ columns instead, consisting of groups of $s$ columns of a common height residue modulo $s$, so its weight is divisible by $s$. This is possible by §4, since grouping loses at most $s^2$ columns. Each reservation weighs $O(m^{1.99})=o(m^{1.999})$ and forces a $v\times v$ square. In the short case make no reservations.

At the first choice, group the unreserved available columns by their heights modulo $s$, into blocks of $s$ of a common residue, setting aside fewer than $s^2$ columns temporarily. Add blocks to the first reservation until its weight reaches or passes $e_1$. This starts below the threshold by §5. It overshoots by at most $s H_1=o(m^{1.20})$ and hits a multiple of $s$, so the resulting target packet can be matched **exactly** to $E_1$. Fix that choice. At the second and third choices use the remaining available columns singly, including those set aside, filling each reservation to the first weight at least $e_2$ or $e_3$ respectively after they are known. Each overshoot is at most $H_1$, within the guaranteed interval. At every step there is enough total weight: the threshold plus earlier packet weights leaves at least $100\epsilon N$ out of $n_1$ by the uniform lower bound for $P$, whereas the unavailable weight is at most $3\epsilon N$ and all reservations and temporary losses are $o(N)$.

Each $E_i$ supplies the matching packet by §2. All leftover columns have weight $|P|$; in the square case they include its reservation, while in the short case at least $97\epsilon N$ of their weight is in short columns. Thus $P$ supplies this remainder by §2. The semigroup and simultaneous source transpositions applied to
$$
 D_1=E_1\sqcup T,\qquad T'=E_2\sqcup U,\qquad U'=E_3\sqcup P
$$
now prove that $D_1$ supplies $\nu$. Undoing the last target transposition, the paired removal if used, and the optional initial transposition proves the theorem.

## 7. Named consequences and scope

[Li’s Conjecture 1 in §5.5](https://arxiv.org/pdf/1811.10967#page=23) asks for universal tensor-square support for every staircase-like partition outside three small degrees. His staircase-like shapes have uniformly bounded multiplicities, so the theorem proves the full target range for every sufficiently large source in that family. It does not settle the remaining degrees. The [September 2026 universal-square theorem](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/) already gives existence of a universal square in each degree outside the three exceptions. Our conclusion is about **every** source in a specified class, not a first existence result. For a fixed integer $t$, all sufficiently large self-conjugate $t$-cores are in the class: $t$ identical rows would give a rightmost hook of length $t$. By [Baldwin–Depweg–Ford–Kunin–Sze, Theorem 1](https://doi.org/10.1016/j.jalgebra.2005.09.017), self-conjugate $11$-cores exist in every degree above 2. Thus the universal square can be chosen from this fixed prime core family in every sufficiently large degree.
