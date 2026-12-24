# A uniformly random self-conjugate partition has universal tensor square

**Theorem.** For a uniform self-conjugate partition $D$ of $N$, with probability at least $1-\exp(-N^\delta)$ for some absolute $\delta>0$ and all sufficiently large $N$,
$$
  g(D,D,\lambda)>0\qquad\text{simultaneously for all }\lambda\vdash N.
$$
This answers [Pak–Panova–Vallejo, Open Problem 8.4](https://arxiv.org/pdf/1304.0738v2#page=15) in the affirmative. In particular the number of universal ordinary irreducible tensor squares, counted by source labels, is asymptotic to the number of self-conjugate partitions, since containing sign requires self-conjugacy.

The key is the following deterministic sufficient condition. For a diagram $D$ with row lengths $d_i$ (extended by zeros), set
$$
 \Gamma(D)=\max_i i(d_i-d_{i+1}).
$$
Equivalently this is the maximum size of a packet of equal rows in the transpose $D'$. Write $m=\sqrt N$.

**Deterministic theorem.** Along any sequence $D=D'\vdash N$, $N\to\infty$, satisfying $\Gamma(D)\le m^{1+o(1)}$, every sufficiently late diagram has universal square.

This includes, but is not limited to, fixed bounded boundary steps. For example, when multiplicities are bounded so are drops by self-conjugacy; both sides then are $O(m)$ by counting rows of each length. In particular it applies asymptotically to the caret conjecture and Li's staircase-like family. It makes no claim to a finite verification for these families.

Write $D\sqcup E$ for the sorted union of rows and $D+E$ for the sorted union of columns (componentwise sum). All exponent margins in the deterministic proof are fixed. Subpower factors, denoted $m^{o(1)}$, may change at each use; for example $m^{1-o(1)}$ in a lower bound means at least $m^{1-\zeta}$ eventually for each fixed $\zeta>0$. Integer counts given by powers are rounded down unless otherwise indicated. Zero-length rows and columns are discarded.

## 1. Representation inputs and flexible cuts

Work over $\mathbb C$. Say $D$ supplies $\nu$ if $g(D,D,\nu)>0$.

* By the usual semigroup property, if $D,E$ supply $\mu,\nu$ then $D\sqcup E$ supplies $\mu+\nu$ (transpose both source factors before and after the componentwise sum). $D'$ supplies exactly the same targets as $D$. For $D=D'$ we can also transpose the target.
* The **cyclic** module of the polytabloid pair with the second filling reflected within each row supplies every type for each staircase $\rho_j=(j,\ldots,1)$, by [OpenAI, Theorem 3.1](https://mathcommunity.github.io/oai-math-revised/papers/A-Cyclic-Polytabloid-Proof-of-Saxls-Conjecture-September-24-2026/paper.pdf) or [Slonim, Lemma 1.2](https://arxiv.org/pdf/2612.02906#page=2).
* By §1 of the companion [*A uniform Kronecker support region for sources of bounded row multiplicity and gap*](kronecker-horn.md), given constituents of heights $\le A$ and widths $\le B$ with total size $n$, their outer induction includes every target of that size, width $W$ and height $H$ satisfying $3AW+2BH\le n$. We use also the elementary determinant contraction formula (3) and sphere-average computation of §2 there, recalled below.

Take a partition, break its rows into consecutive bands at strict drops, and take two fillings by distinct labels with the same label sets in corresponding bands. Within each band having smallest and largest lengths $d_{\min}, d_{\max}$ suppose that the sum of the two column indices of every label belongs to
$$ [d_{\min}+1,d_{\max}+1]. \tag{1}$$
Reflection within rows has this property. So does matching the two sorted lists of column indices **antitonically**, that is, pairing smallest with largest and so on. Indeed interchanging any two concordantly ordered assignments moves both sums between the former extreme sums of that pair, so one can sort to the opposite order without leaving the interval.

Under (1), the ordinary square contains the induction of the bandwise **cyclic** modules for these pairings. To see this, project the tabloid-pair basis to zero unless each band contains the same label set in both layers. In terms surviving the two column alternations, the sum of the two original column indices over the common top band set must equal its original value because each layer only permutes inside its columns. By (1) and the strict drop this uniquely maximizes the sum over sets of that cardinality, so it must be the original label set. Repeat for successive bands. The projection commutes with the diagonal permutation action and the surviving alternations factor into the bands. For a fixed tuple of band label sets the stabilizer span is the tensor product of the band cyclic modules (one band at a time); translates with different tuples have disjoint support, giving the induction. This is the strict-drop projection argument for reflected polytabloids, with just the ordering condition made explicit.

An equal-row block supplies the trivial type in its reflected cyclic module, since reflection permutes identical-height columns and the real self-pair contracts nontrivially. In particular, by cutting at every strict drop and using Young's rule a source of size $n$ whose equal-row packets have size at most $J$ supplies any target of that size and height $\le n/J$, by dominance.

## 2. Narrow constituents with uneven rows

Put $a_0=\lfloor m^{.38}\rfloor$, $k=\lfloor m^{.18}\rfloor$, $l=\lfloor m^{.84}\rfloor$. Consider a band of $a_0\le a\le3a_0$ rows, each length between $m^{.82}$ and $m^{1.007}$, such that the drops at internal indices obey
$$ j(d_j-d_{j+1})\le m^{1.007}\quad (1\le j<a), $$
where here indices are local to the band. With the antitone pairing its cyclic module supplies some type of height $\le a^2$ and width $\le 3l$.

Realize each normalized column-alternating polytabloid in the row-letter tensor space: a tabloid is the word of row numbers indexed by the labels, and its alternation is the product over columns of normalized alternating tensors on the first letters up to each column's height. For the paired tensor $v$ the dimension per site is $a^2$, which gives the height bound by Schur–Weyl duality.

Call a column low if its height is $<k$. The total number of low sites in either layer is
$$
 \sum_{j<k} j(d_j-d_{j+1})\le k m^{1.007}\le m^{1.187}.
$$
By the antitone matching these sites are paired to sites of the first $\lceil m^{1.187}/a\rceil=O(m^{.807})$ columns in the other layer, which are all full height, since the shortest length is at least $m^{.82}$. Split the sites into three classes: low in the first layer, low in the second, and high in both.

For each class $F$, let
$$
 S_F(v)=\sum_{U\subseteq F,\ |U|=l}\langle v,\Pi_U v\rangle
$$
where $\Pi_U$ is the orthogonal average over permutations of $U$. By Cauchy–Schwarz over $U$ and permutations, $S_F(v)$ is bounded by the geometric mean of the same quantities with respectively the first layer paired to itself and the second layer paired to itself: each matrix coefficient factors into two real coefficients. For any one such aligned expression we have the trivial bound $\binom{|F|}{l}$. If $F$ is covered in that layer by $B$ columns of heights at least $z$, we also have
$$
 S_F(\mathrm{aligned})\le\binom{a^2+l-1}l\binom{B+l-1}l z^{-l}
 \ \le\ \big(C_*(1+B/l)/z\big)^l, \tag{2}
$$
where $C_*$ is absolute since $a^2=o(l)$ (empty classes give zero).

For clarity, enlarge to all sites of the covering columns by positivity. For a class subset selecting $r_j$ sites of a height $t_j$ column, contracting those sites in the aligned determinant pair against a unit vector $x$ repeated $r_j$ times has squared norm at most
$$ t_j^{-r_j}/\binom{t_j}{r_j}. $$
This is formula (3) of the Horn companion, applied to the projection of $x$ to the first $t_j$ letters in both layers, of norm at most one. The symmetric projector is $\binom{a^2+l-1}l$ times the sphere average of the projection onto $x^{\otimes l}$. Multiplying over independent columns cancels the $\binom{t_j}{r_j}$ choices of positions. There are at most $\binom{B+l-1}l$ profiles. This proves (2).

For the high-high class both aligned bounds in (2) have $B\le m^{1.007}$, $z=k$, hence are $\le (O(m^{-.013}))^l$. For a low class the opposite layer has $B=O(m^{.807})$, $z=a$, giving $(O(m^{-.38}))^l$, and the trivial bound on the low layer is $(O(m^{.347}))^l$. Their geometric mean tends to zero as well.

The sum of the three class operators $\sum_F\sum_U\Pi_U$ is central and positive in the product of the three site permutation groups. On any product type having one width at least $l$ its scalar is at least one: by ordinary branching a unit vector is fixed by permutations of one such $U$. The expectation at $v$ is $o(1)$, so some product type with all three widths $<l$ occurs in its span. In some full-group constituent of the cyclic module that type must therefore occur upon restriction. The Littlewood–Richardson rule bounds its full width by the sum of the three widths. This proves the claimed narrow type.

## 3. Two supply statements

Use the constants
$$ L=\lfloor m^{.001}\rfloor,\quad u=\lfloor m^{.65}\rfloor,\quad
 v=\lfloor m^{.95}\rfloor,\quad h_0=\lfloor m^{.98}\rfloor,\quad
 W_0=\lfloor m^{1.02}\rfloor,\quad H_1=\lfloor m^{1.04}\rfloor. $$

**Regular packets.** Suppose a source $E$ has

* size $m^{1.994}\le n\le N$ and sides $\le m^{1+o(1)}$;
* row multiplicity $\le m^{.01}$ and $i(d_i-d_{i+1})\le m^{1.007}$ for its **internal** row drops (no bound needed at the last drop to zero).

Then $E$ supplies any target $\xi$ of size $n$ satisfying either

1. height at most $h_0$, or
2. height at most $H_1$ and containing a $v\times v$ square.

The first follows from the equal-row packet bound $m^{1.01+o(1)}$ and $1.994-.98>1.01$. For the second let $w_0=\lfloor m^{1.08}\rfloor$. We may arrange a cut into some initial equal-row packets and the remaining bands, paired with a subdiagram $\beta\subseteq\xi$ of width at most $3w_0$ and size at least $v^2$, so that any occurrence of $\beta$ from the remaining bands induces with the trivial types of the initial packets to contain $\xi$.

Indeed if $\xi_1\le 2w_0$ take $\beta=\xi$ and no initial packets. Otherwise write $T(w)=\sum_i(\xi_i-w)_+$, $t(w)=\#\{i:\xi_i>w\}$, and bound every equal-row packet size by $K=m^{1.011}$. For some integer $w\in[w_0,2w_0)$,
$$
 T(w)\ge 4K\,t(w).
$$
If not, $T(w+1)=T(w)-t(w)<(1-1/(4K))T(w)$ throughout, giving $T(2w_0)<1$. Take the longest prefix of whole equal-row packets of size $P\le T(w)$. The truncated diagram of width $w$ contains the square; enlarge it inside $\xi$ by the remaining $T(w)-P<K$ boxes, to get $\beta$ of size $n-P$ and width at most $3w_0$. The skew diagram $\xi/\beta$ has at most $t(w)$ rows and $P\ge K\,t(w)$ boxes. Its skew character has a constituent, and every such constituent has height at most $t(w)$ by the lattice-word tableau rule. Thus it dominates the packet sizes, and Young's rule and skew reciprocity give the claimed induction.

Among the remaining rows of $E$, group the ones of length at least $m^{.82}$ greedily into bands of at least $a_0$ rows, never breaking a tie, appending a final undersized remainder to the preceding band. There are enough: shorter rows contribute at most $m^{1.82+o(1)}=o(v^2)$ boxes, and the longer ones have length at most $m^{1+o(1)}$. Thus each such band has height between $a_0$ and $3a_0$; its local internal drop bounds hold since its local indices do not exceed the corresponding global indices. Use §2 on these bands. On remaining short equal-row packets take the trivial type of width $\le m^{.83}$. All these constituents have heights $O(m^{.76})$ and widths $O(m^{.84})$. Their Horn test against $\beta$ costs
$$
 O(m^{.76+1.08}+m^{.84+1.04})=o(v^2).
$$
Use (1) at all strict cuts, including the initial packets, to prove the regular-packet statement.

**Last staircase.** Suppose $J=m^{1+o(1)}$ (here also bounded below by $m^{1-o(1)}$), and $P$ consists of $\rho_{J-2u}$ and any $u$ distinct extra rows from the top $2u$ lengths of $\rho_J$. Then $P$ supplies any target of the same size

* containing a $v\times v$ square, or
* having $\ge m^{2-o(1)}$ boxes in columns of height at most $h_0$.

For the square case group the extra rows into bands of heights $a\asymp m^{.08}$ as above and use **row reflections**. Their spreads are $\le2u$, so the narrow constituent bound of §2 of the Horn companion, with $a^3\le J$, gives cyclic types of widths $\le64J/a+4au<v$ and heights $\le a^2$ whose sum is $O(u m^{.08})<v$. Stack their rows by sorted union, which occurs in their induction by transposed highest weight. The resulting diagram sits inside the target. For the other case, the first $i\le h_0$ rows of the target contain at least $Ji$ boxes by averaging the short columns, since $J h_0\le m^{1.98+o(1)}$. Fill the first as many boxes as the total of the extra rows in row order. This subdiagram dominates the extra-row list, since each length is at most $J$ and $u\le h_0$, so is supplied by the cyclic cut into trivial types. In either case the skew remainder has a constituent of size $|\rho_{J-2u}|$; the staircase supplies every such type by the cyclic theorem. Induce across the strict drop.

## 4. Preparing the target by a conjugate pair of cuts

Let $D$ satisfy the deterministic hypothesis. Choose $\rho=m^{o(1)}$ tending to infinity so that $\rho\ge\log m$ and $\Gamma(D)\le m\rho$. Put $C=10\rho^3$, $s_0=\lceil 100 C^2\rceil$, $B_0=s_0\rho$, and $\epsilon=(1000 B_0 C)^{-2}$. The width of $D$ is at most $Cm$ by summing $m\rho/i$ over the row indices $i\le N$; likewise its height by self-conjugacy.

The following consequence follows from [Bringmann–Wellnitz, Theorems 4.1 and 4.3](https://arxiv.org/pdf/2010.09096#page=10). For any multiset $X$ of positive integers at most $h_0$, total $m^{2-o(1)}\le S\le N$, there is $1\le d\le h_0$ such that every multiple of $d$ between $S/4$ and $S/2$ is attainable as a subset sum. Indeed with $n=|X|$ counting multiplicities, $\mu$ the maximum multiplicity and $M$ the largest entry, $n^2/(\mu M)\ge n/M\ge m^{.04-o(1)}$, more than the polylogarithmic density required. The lower threshold $(4+2C_\lambda)\mu MS/n^2$ in their Theorem 4.3 is $o(S)$ since $C_\lambda=O(\log(2\mu))$. Their proof takes the divisor from Theorem 4.1; at least $3n/4$ items are divisible by it, so $d\le M$. The zero residue always occurs.

Let $r$ be the Durfee size of $\lambda$. Set the cutoff $w=r$ if $r\le h_0$, and $w=W_0$ otherwise. We can transpose $\lambda$ initially so the weight $A$ of the columns with indices $j>w$ is at most $N/2$: the analogous two tails are disjoint since $w\ge r$. Each of these columns has height at most $h_0$ (for $W_0$ use $N/(W_0+1)<m^{.98}$).

If $A<2\epsilon N$, set $D_1=D$ and do nothing. Otherwise we shall use some of these columns in two packets supplied by removing rows and then columns from $D$, leaving

* between $0$ and $2\epsilon N$ of this weight unused;
* a self-conjugate source $D_1$ of size at least $N/2$, sides $\le Cm$, and $\Gamma(D_1)\le B_0m$.

Here are the exact choices. If $r_D$ is the Durfee size of $D$, take indices $i_1<i_2<\cdots<i_l$ up through $r_D$ **excluding all multiples of $s_0$**, and set
$$
 F(a)=2\sum_{j=1}^a d_{i_j}-a^2,\qquad 0\le a\le l.
$$
This counts the union of those $a$ rows and corresponding columns, is increasing with increments at most $2Cm$, and reaches at least $.98N$: taking all Durfee indices would give $N$, and the exclusions cost at most $2Cm\cdot Cm/s_0$. Put $\eta=\epsilon/(1000 C^2)$. Reserve two disjoint identical multisets of target columns each of weight $S=\eta N+O(h_0)$: pair equal heights, losing at most $h_0^2=o(\eta N)$ weight, and take pairs up to this threshold. Obtain the divisor $d$ for this common seed by the preceding paragraph.

Choose the largest multiple $a$ of $d$ at most $l$ with $F(a)\le A-\epsilon N$. Then $F(a)=A-\epsilon N+O(Cmd)=A-\epsilon N+o(\eta N)$, and for large $m$
$$
 a\ge\epsilon m/(4C),\qquad r_D-a\ge l-a\ge m/(5C).
$$
Among $i_1,\ldots,i_{a+d-1}$, choose $a$ indices $I$ so that $\sum_{i\in I}d_i\equiv0\bmod d$. This follows by successively extracting $a/d$ zero-sum groups of size $d$ by the Erdős–Ginzburg–Ziv theorem, since the last extraction still starts with $2d-1$ elements.

Remove those rows, of total weight $R=\sum_{i\in I}d_i$, and then the corresponding columns of the remaining shape, of weight $Q=R-a^2$: all selected intersections belong to the Durfee square. Both weights are multiples of $d$, their sum is $A-\epsilon N+o(\eta N)$ since at most $d-1$ choices changed, and $R\ge Q\ge a(r_D-a)\ge 50\eta N$. The remaining shape $D_1$ is self-conjugate. Between consecutive retained row indices at most $s_0-1$ were skipped. Deleting the columns acts on retained lengths by a nondecreasing $1$-Lipschitz integer map taking zero to zero, so the drop at retained index $i$ is at most the sum of at most $s_0$ old drops at indices at least $i$. Thus $\Gamma(D_1)\le s_0m\rho$.

To realize $R,Q$, group the nonreserved target columns into blocks of at most $d$ columns of total weight divisible by $d$, until fewer than $d$ remain (among $d$ consecutive terms two partial sums, including zero, agree modulo $d$). Each block and the remainder weigh at most $dh_0=o(\eta N)$. For each desired weight in succession take blocks until the deficit first falls to at most $S/2$. There is enough mass since $R+Q=A-\epsilon N+o(\eta N)$ and $2S<\epsilon N/2$; the deficit is at least $S/4$ and divisible by $d$, so fill it from its own seed. Each removed source packet has every equal-row packet of size at most $\Gamma(D)\le m\rho$ (the second, transposed packet has lengths $d_i-a$), and total weight at least $50\eta N=m^{2-o(1)}$. Hence each supplies its columns by the equal-row bound, since $m\rho h_0=o(\eta N)$. The paired removal is compatible with the semigroup rule: after removing the first packet transpose both remaining sources, remove the second by row union and transpose back.

Transpose the remaining target, allowed because $D_1$ is self-conjugate, and call it $\nu$. Thus $n_1=|\nu|=|D_1|\ge N/2$, and the following alternatives hold.

* **Short case** $r\le h_0$. All but at most $3\epsilon N$ boxes of $\nu$ are in columns of height at most $h_0$. Indeed the first $r$ rows before this last transposition contained at most $r^2+2\epsilon N$ boxes after the removal.
* **Square case** $r>h_0$. All but at most $3\epsilon N$ boxes of $\nu$ are in columns of height at most $H_1$. Indeed the rows before the last transposition with length $z>H_1$ contribute at most $(1-W_0/H_1)^{-1}$ times their weight beyond $W_0$. The Durfee square is unchanged, so $\nu$ has at least $r-N/H_1\gg m^{.98}$ columns of heights in $[h_0,H_1]$.

Call the columns meeting the respective upper bound **available**. No further transposition of a target is needed.

## 5. Four adjustable packets and a staircase

Here is the arithmetic used repeatedly. Consider an increasing list $x_1<\cdots<x_j$ of distinct positive lengths with multiplicities, $j\ge m^{.998-o(1)}$, all lengths $\le m^{1+o(1)}$. Suppose some difference $s=m^{o(1)}$ between neighboring lengths occurs at least $m^{.998-o(1)}$ times, with the exponent lower bound understood along the sequence. (Below we verify a slightly sharper comparison to the skeleton cost.) In each application choose a subset of the copies to remove as follows.

* A residue modulo $s$ is rare if fewer than $100(s+1)^3$ **distinct lengths** have that residue. At every rare length remove as many groups of $s$ copies as possible subject to retaining at least one, so between $1$ and $s$ copies remain. At every other length initially remove all but one copy. Only $m^{o(1)}$ lengths are exceptional.
* For each nonrare residue reserve $s-1$ indices of that residue as switches, pairwise separated by at least four indices across all switches. This is possible greedily by the chosen constant. Divide the index list into intervals of $L$ indices and a possible shorter last interval. In the middle half of each full interval choose one index of nonrare residue away from switches (distance at least four), and obligatorily remove its last copy. This is possible since the number of exceptions and switches is $m^{o(1)}=o(L)$. Call these obligatory deletions the skeleton.
* Use two kinds of disjoint donor pairs of indices. They avoid rare indices, switches and skeleton indices, with at least four indices' distance between different pairs and from the switches and skeleton. Distances here refer to the endpoints; a pair need not enclose an empty interval.
  1. Choose $u$ pairs of consecutive indices with length difference $s$. We take $s$ with at least $j/m^{o(1)}$ occurrences in each application. Only $O(j/L+u)+m^{o(1)}$ of the candidates are ever excluded by separation.
  2. Choose $u$ further pairs with both lengths in the same residue modulo $s$ and length differences between $m^{.55}$ and $m^{.60}$. At each choice at least $j/2$ distinct lengths remain admissible. Partition $[1,m^{1+o(1)}]$ up to the largest length into intervals of length $m^{.60}$. Some interval has at least $m^{.598-o(1)}$ admissible lengths, so contains more than $m^{.55}+1$ of one residue. Its first and last such lengths are sufficiently separated.
* From each pair remove exactly one last copy, initially the smaller. Fix switches to remove so the weight $e$ now removed is divisible by $s$. Indeed its pre-correction residue belongs to the subgroup generated by the nonrare residues, and any combination uses coefficients $0,\ldots,s-1$ modulo $s$. The small pairs supply every increment $0,s,\ldots,us$, and changing the large pairs in any fixed prefix order shifts this range by steps divisible by $s$ and at most $us$. Hence all multiples of $s$ from $e$ through $e+\tfrac12 m^{1.20}$ are attainable.

The removed lengths occur at least once per full skeleton interval, so the distance in distinct indices to a removed length is $O(L)$. The lengths **entirely** removed are pairwise nonadjacent, at most $O(j/L+u)+m^{o(1)}=o(j)$ in number. All but $m^{o(1)}$ retained lengths have a single copy, and each exceptional retained length has at most $s$ copies.

**First two removals.** Split the length list of $D_1$ into high lengths $\ge m^{.998}$ and low lengths $<m^{.998}$. Apply the preceding construction separately to these two lists. Write
$$ D_1=E_1\sqcup E_2\sqcup T, $$
where $E_1,E_2$ are the high and low removals respectively. We verify the inputs.

* The total number of distinct lengths is at least $N/(2B_0m)$, by the equal-row packet bound $\Gamma(D_1)\le B_0m$ and self-conjugacy. Thus there are $m^{1-o(1)}$ high lengths. Their average gap is at most $m^{o(1)}$, so some gap $s=m^{o(1)}$ occurs at least the number of these lengths divided by a subpower (use the half with gaps at most twice the average).
* The Durfee size of $D_1$ is at least $m/(4C)$, by the union of the Durfee rows and columns. Every drop with **lower** length less than $m^{.998}$, including the drop to zero, therefore occurs at an index $\ge m/(4C)$, and is $\le4CB_0=m^{o(1)}$. So there are at least $m^{.998-o(1)}$ low lengths and the same frequent-gap argument applies.
* Both removed weights are at least $m^{1.995-o(1)}>m^{1.994}$ by the skeleton: each list has at least $m^{.998-o(1)}$ indices, and its upper half by index has lengths at least half the list size. Sides of every packet throughout the construction are at most $Cm$.

$E_1$ satisfies §3's regular-packet conditions. Indeed multiplicities on high lengths are at most $B_0m/m^{.998}\le m^{.002+o(1)}$. At a drop after row $i$ inside $E_1$, between the two lengths there are at most $O(L)$ drops of $D_1$, each at an index at least $i$. Thus the internal rank times drop is at most $O(L) B_0 m\le m^{1.007}$. The final drop to zero need not obey that bound.

$E_2'$ satisfies the same conditions. The gaps among removed low lengths, including the one to zero, are at most $O(L)m^{o(1)}$ by the low-length drop estimate, so these bound its multiplicities. Also $\Gamma(E_2')$ is the largest equal-row packet size in $E_2$, hence at most $B_0m$.

**Third removal.** The lengths retained in $T$ are distinct except for $m^{o(1)}$ exceptions, each having subpower multiplicity. There were at most two consecutive fully deleted lengths, allowing for the join of the lists. Thus $\Gamma(T)\le3 B_0m$ by summing at most three drops at indices no smaller than the new index; this includes the last drop.

In $T'$ all row lengths from $1$ to $\ell(T)$ occur except $m^{o(1)}$ missing values: the distinct lengths of $T'$ are the cumulative multiplicities of $T$ from the top. Apply the construction to $T'$ with $s=1$, since all but a subpower number of adjacent differences are one. Thus there are no rare residues or switches, and every retained length has just one copy. Write $T'=E_3\sqcup U$. The same skeleton estimate gives $|E_3|\ge m^{1.995-o(1)}$. The gaps among the removed lengths including the drop to zero are $O(L)+m^{o(1)}$, so $E_3'$ has multiplicities below $m^{.01}$. Its $\Gamma$ is at most $\Gamma(T)$ by the equal-row packet interpretation. Thus $E_3'$ meets §3's regular conditions.

**Fourth removal.** $U$ is distinct with all gaps including the last at most $m^{o(1)}$, since $T'$ lacked only a subpower number of lengths and complete deletions were nonadjacent. With $J=\ell(U)$, $U'$ therefore contains all lengths $1,\ldots,J$ with multiplicities $m^{o(1)}$. Its repeated lengths are $O(L)$-dense there: each interior skeleton omission in $T'$ leaves a gap at least two between neighboring retained lengths, hence a repeated length in $U'$. Distances between the cumulative counts of retained lengths at these gaps, and to either endpoint, are $O(L)$ since each full interval of $L$ indices had such an omission.

Put all extra copies in $E_4$, plus any $u$ of the top $2u$ retained lengths. The resulting integer weight runs through an interval $[e_4,e_4+u^2]$: starting with the $u$ smallest in that range, add any nondecreasing list of $u$ increments from $0$ to $u$, whose sum can be prescribed by balancing. Thus
$$ U'=E_4\sqcup P, $$
where $E_4$ meets §3's regular-packet conditions (multiplicities subpower, drops $O(L)$, weight at least $m^{1.999-o(1)}$ by the repeated lengths), and $P$ meets the last-staircase conditions.

These are successive choices: later intervals can depend on earlier selections. Uniformly for every selection,
$$
 J\ge m/(4B_0),\qquad |P|\ge |\rho_{J-2u}|\ge100\epsilon N,
$$
since $D_1$ started with at least $m/(2 B_0)$ distinct lengths, $T'$ has as many distinct lengths as $T$, and the losses in each list are a vanishing fraction.

## 6. Matching the choices

Only $E_1,E_2$ need the respective moduli $s_1,s_2$, known before any matching. In the square case reserve five disjoint sets of $v$ columns each of height in $[h_0,H_1]$, one per $E_i$ and one for $P$. For each of the first two reservations take between $v$ and $v+s_i-1$ columns instead, consisting of groups of $s_i$ columns of a common height residue modulo $s_i$, so its weight is divisible by $s_i$. This is possible by §4, since grouping loses at most $s_i^2$ columns. Each reservation weighs $O(m^{1.99})=o(m^{1.994})$ and forces a $v\times v$ square. In the short case make no reservations.

At each of the first two choices group the still unassigned, unreserved available columns by their heights modulo the applicable $s_i$, into blocks of $s_i$ of a common residue, setting aside fewer than $s_i^2$ columns temporarily. Add blocks to the packet's reservation until its weight reaches or passes the lower endpoint $e_i$. This starts below the threshold by §5. It overshoots by at most $s_i H_1=o(m^{1.20})$ and hits a multiple of $s_i$, so the resulting target packet can be matched **exactly** to $E_i$. Fix that choice and release any temporarily excluded columns. At the third and fourth choices use remaining available columns singly, filling each reservation to the first weight at least $e_3$ or $e_4$ respectively after they are known. Each overshoot is at most $H_1$, within the guaranteed interval. At every step there is enough total weight: the threshold plus earlier packet weights leaves at least $100\epsilon N$ out of $n_1$ by the uniform lower bound for $P$, whereas the unavailable weight is at most $3\epsilon N$ and all reservations and temporary losses are $o(\epsilon N)$.

Each $E_i$ supplies the matching packet by §3 (use $E_2'$ and $E_3'$ and transpose both sources back). All leftover columns have weight $|P|$; in the square case they include its reservation, while in the short case at least $97\epsilon N$ of their weight is in short columns. Thus $P$ supplies this remainder by §3. The semigroup and simultaneous source transpositions applied to
$$
 D_1=E_1\sqcup E_2\sqcup T,\qquad T'=E_3\sqcup U,\qquad U'=E_4\sqcup P
$$
now prove that $D_1$ supplies $\nu$. Undoing the last target transposition, the paired removal if used, and the optional initial transposition proves the deterministic theorem.

## 7. Random self-conjugates

By the sequential deterministic theorem there is a fixed $\kappa>0$ such that all sufficiently large $D=D'\vdash N$ with $\Gamma(D)\le m^{1+\kappa}$ have universal square. Indeed otherwise take progressively larger counterexamples with exponents $1+1/j$.

A self-conjugate partition corresponds by its Frobenius arm lengths to a subset of nonnegative integers of weight $N$ with weights $2j+1$. Choose independent Bernoulli variables $X_j$ with parameters
$$
 p_j=\frac{1}{1+\exp(\alpha(2j+1)/m)},\qquad \alpha=\pi/\sqrt{24}.
$$
Their occupied set is finite almost surely and, given $S=\sum_j(2j+1)X_j=N$, is uniform among the required sets.

We record why $\Pr(S=N)\asymp m^{-3/2}$. By integral comparison,
$$
 \mathbb E S=m^2+O(m),\qquad
 \sigma^2=\operatorname{Var}S\sim (2/\alpha)m^3.
$$
Indeed use $m$ times the mesh-$1/m$ midpoint integral, scaling the weights by $m$, with $\int_0^\infty y/(1+e^y)\,dy=\pi^2/12$; the variance integral follows by integration by parts. The scaled integrands have integrable first derivatives. The sum of centered absolute third moments is $O(m^4)$, so the centered characteristic function at frequency $t/\sigma$ tends to $\exp(-t^2/2)$ for fixed $t$ by the usual Taylor expansion. On $[-\pi,\pi]$ the modulus at frequency $\theta$ is bounded above by
$$
 \exp\left(-c\sum_{j=0}^{M-1}\sin^2((2j+1)\theta/2)\right),\qquad M=\lfloor m\rfloor,
$$
by the first $M$ Bernoulli factors. The sum is $\gg M^3\theta^2$ for $|\theta|\le 2/M$, using the first quarter of the indices. It is $\gg M$ when within $2/M$ of either endpoint by the same indices and oddness. Else it is $M/2-\sin(2M\theta)/(4\sin\theta)\gg M$. Fourier inversion and dominated convergence on the central scale now give $\Pr(S=N)\sim 1/(\sqrt{2\pi}\sigma)$, since $(N-\mathbb E S)/\sigma\to0$.

Fix $0<\zeta<\min(\kappa/4,1/10)$, put $R=\lceil m^\zeta\rceil$. With probability at least $1-\exp(-cR)$ before conditioning, for some constant $c>0$, all of the following hold.

1. No occupied index exceeds $mR$, by the geometric tail bound. There are no $R$ consecutive occupied indices (each $p_j\le1/2$, and use the preceding cutoff), and some index below $R$ is occupied.
2. For every integer $0\le j\le mR$, the number $Y_j=\sum_{l\ge j} X_l$ satisfies $Y_j\le C_1 m p_j+R$ for a fixed $C_1$. Indeed $\mathbb E Y_j=O(m p_j)$ by the geometric bound, and $\mathbb E e^{Y_j}\le\exp((e-1)\mathbb E Y_j)$, so use Markov and a union bound.
3. For each such $j$, the consecutive vacant run immediately below $j$ (truncated at zero) has length at most $2R/p_j$. The failure probability at $j$ is at most $\exp(-R)$ for large $m$, by independence and the fact that lower indices have probability at least $p_j$.

A polynomial number of tests costs only a change in $c$. Write the occupied arms as $a_1>\cdots>a_d$. For $i<d$ the row drops are $a_i-a_{i+1}-1$. At $j=a_i$ we have $i=Y_j$. If $i\le2R$, the product of $i$ and this drop is $O(mR^2)$ even by the maximum index bound. If $i>2R$, then $p_j\ge i/(2C_1 m)$, and the vacant-run estimate gives product $O(mR)$. The first $d$ row lengths $a_i+i$ have multiplicity at most $R$ by the occupied-run bound. Below the Durfee square, row $j>d$ has length $\#\{i\le d:a_i+i\ge j\}$, so subsequent drops are at most $R$. The transition drop at $d$ is at most $a_d+R\le2R$. Since the height equals $a_1+1\le mR+1$, altogether $\Gamma(D)=O(mR^2)\le m^{1+\kappa}$ eventually. Conditioning costs only a polynomial factor by the local estimate. The resulting failure probability is at most $\exp(-N^\delta)$ for any fixed $0<\delta<\zeta/2$ and all sufficiently large $N$. This proves the theorem.

## 8. Prior scope

The question here is the stronger [Open Problem 8.4 in the authors’ final manuscript](https://www.math.ucla.edu/~pak/papers/Saxl18.pdf#page=16), not Open Problem 8.6 about the proportion of target partitions. The earlier full [staircase theorem](https://mathcommunity.github.io/oai-math-revised/papers/A-Cyclic-Polytabloid-Proof-of-Saxls-Conjecture-September-24-2026/) is an input. The [September 2026 existence theorem](https://mathcommunity.github.io/oai-math-revised/papers/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026/) supplies one source in every nonexceptional degree, rather than a random source. The deterministic side-product window in [Nwabuisi, Theorem 1.2](https://hexagonmath.org/pdf/2612.02414v1#page=4) already covers a density-one proportion of pairs of uniform self-conjugate sources and uniform targets, by the usual longest-side scale. The full assertion above instead covers **all** targets simultaneously with high probability over the uniform self-conjugate source. The paper’s separate all-target windows for Plancherel-typical inputs do not assert this uniform-source law. No first density-one statement for arbitrary triples, modular positivity, or symmetric/exterior splitting is claimed here.
