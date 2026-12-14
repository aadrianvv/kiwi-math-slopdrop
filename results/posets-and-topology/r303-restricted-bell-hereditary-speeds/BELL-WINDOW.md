# The entire polynomial window above the restricted Bell jump

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r303.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Companion to [The exact jump to restricted Bell numbers](PROOF.md). We classify hereditary labelled speeds up to every polynomial factor above the minimum, then prove a sharp gap on the log scale. This gives jumps *inside* the penultimate range in the vicinity of its lower end, related to [Laskowski–Terry, Question 1.7](https://arxiv.org/pdf/1803.10575#page=4). No finite-forbidden-list assumption is needed. The assertion concerns this window, not the whole range of that question.

Use the notation of the companion paper: maximum relation arity $r\ge2$ in a fixed finite relational language, possibly with constants, labelled hereditary speed $f(n)$, $\lambda e^\lambda=n$, $b_r(n)$ the number of partitions into singletons and blocks of size at least $r$, and
$$
 B(z)=\sum_{n\ge0}b_r(n)\frac{z^n}{n!}
   =\exp\left(e^z-1-\sum_{i=2}^{r-1}\frac{z^i}{i!}\right).
$$

**Theorem.** Exactly one of the following holds.

1. For some $\delta>0$ and some finite sum $R(z)=\sum_{j=0}^J P_j(z)e^{jz}$ with rational polynomials $P_j$ (possibly the zero sum),
$$
 f(n)=n![z^n]B(z)R(z)+O(n^{(1-\delta)n}). \tag{1}
$$
In the nonzero case, taking $J$ maximal and $a=\deg P_J$,
$$
 f(n)\sim q\,b_r(n)(n/\lambda)^J\lambda^a \tag{2}
$$
with $q>0$ rational. In the zero case the speed is subcritical, meaning $\limsup\log(1+f(n))/(n\log n)<1$.
2. For all sufficiently large $n$,
$$
 f(n)\ \ge\ b_r(n)\exp\big(\lambda^2/2-O(\lambda)\big). \tag{3}
$$

The coefficient $1/2$ in (3) is sharp. All the pairs $J,a\ge0$ in (2) occur already with a single relation symbol of arity $r$ and no constants. In particular, bounded ratios to $b_r(n)$ in a constant-free language have **integer** limits; their nonzero limits count the different minimum classes contained in the property. There is also a structure statement: in case 1 with no constants, up to a hereditary subcritical remainder, the class consists of finitely many templates with a free partition part and a bounded number of other interchangeable vertex classes, as described below.

## 1. Inputs and notation

Work first without constants. We use two inputs.

* By the proof in the companion paper, any non-subcritical hereditary class either contains a minimum class, or satisfies (3). Indeed, in the pure-row case with $j<r$, (1) of that paper gives at least the gain $\exp(\lambda^{r-1}/(r-1)!-O(\lambda))$ over $b_r(n)$, with $r\ge3$. The other strict gains there are larger. The same coefficient estimate in that paper holds uniformly for $0\le c\le C\lambda^2$:
$$
 \frac{(n)_c b_r(n-c)}{b_r(n)}=(1+o(1))\lambda^c. \tag{4}
$$
The proof is unchanged, since the phase shift $c\theta$ is still $o(1)$ on the central arc.
* Call two vertices twins if their transposition is an automorphism, and adjoin equality. A hereditary class with unbounded numbers of twin classes has labelled count $d_m$ satisfying
$$
 d_m\ \ge\ m^{-K}\frac{m!}{2^{\lfloor m/2\rfloor}\lfloor m/2\rfloor!} \tag{5}
$$
for some fixed $K$ and all large $m$. To see this use [Laskowski–Terry, Definitions 2.1 and 2.3, Proposition 4.12, Theorem 4.13 and Proposition 4.26](https://arxiv.org/pdf/1803.10575). Being nonbasic is exactly the unbounded-twin-class hypothesis. The cases with exponent at least one suffice immediately. In the remaining nonbasic case a totally bounded auxiliary class has infinitely many components of some size $\ell\ge2$, with only polynomial loss under projection. As in their Lemma 3.4, retain $t=\lfloor (m-O(1))/\ell\rfloor$ whole components away from the constants, plus the constants and fewer than $\ell$ additional points. Permuting labels on the whole components gives at least $(t\ell)!/((\ell!)^t t!)$ copies. For $\ell=2$ this gives (5) with polynomial loss, and for $\ell>2$ it is more than enough.

A **free rule** $P$ is the data of a minimum class: fixed truth values on all argument equality patterns using fewer than $r$ distinct elements, and two distinct vectors $u,v$ of values of the arity-$r$ symbols on $r$ distinct arguments. Use $v$ on a common block, $u$ otherwise. Each vector is independent of the order of the arguments. There are finitely many rules.

A **decorated core** $D$ on a finite set $A$ specifies the rest of the data for adjoining the free rule to $A$. For each relation symbol, each nonempty selection of its argument positions to be filled with core points, and each equality pattern on the remaining free positions, record a relation on the designated core positions giving the truth value. Core coordinates may repeat. This is a fixed finite relational language. Thus interactions involving a core point are independent of the free partition. The resulting structures on $A\sqcup F$ use an arbitrary partition of $F$, always normalized by splitting blocks smaller than $r$ into singletons. A decorated core is **admissible** for $P$ if all these structures, for every finite $F$ and every such partition, belong to the given hereditary class. Admissibility is inherited by induced subcores.

A subset $U\subseteq A$ is **releasable** if one can choose a partition of $U$ so that replacing $D$ by $D|_{A\setminus U}$, treating $U$ as additional free vertices in those blocks separate from $F$, preserves every resulting structure. Release restricts to induced subcores by intersecting $U$ with them, and releases compose by using separate blocks. A vertex is **necessary** if no releasable set contains it; a core is **reduced** if all its vertices are necessary. One can always pass to a reduced core without losing the structure being represented. This is a definition of joint release: testing one vertex at a time would fail even on a free block.

## 2. Necessity has bounded certificates

**Lemma.** For some $s=s(r)$, if $x$ is necessary then it is necessary already on an induced subcore of size at most $s$ containing it.

Test a tuple of arguments drawn from the core and generic free placeholders (distinct placeholders stand for distinct points in separate blocks). A **change at $x$** means that replacing all occurrences of core point $x$ by a fresh generic free point changes a relation value. On $r$ distinct core vertices call their set a **clean edge** if, in every ordering, their vector is $v$ and replacing any one by a generic free point gives $u$. Let $G$ be the $r$-graph of clean edges. Flag $x$ if some change at $x$ occurs other than on an ordering of a clean edge. Edge status and any particular flag witness are preserved under restriction retaining the participating core points.

The releasable sets are exactly unions of components of $G$ avoiding flagged vertices and having only complete components, including isolated vertices. Indeed, if $x$ is released, every change at $x$ must come from $r$ distinct released points forming a common block. All of them must be released together, and substituting any one gives $u$ on every ordering. Thus there are no flags on released points, edges incident to them lie entirely within their released block, and all $r$-subsets of that block are clean edges. Conversely, for a union of unflagged complete components use the components as the released blocks. In a tuple meeting the union, compare its original value to the one obtained by replacing participating released points successively by distinct generic free placeholders, respecting repetitions. After the first replacement there can be no change, since a free position is present. The first replacement can change the value only on an entire clean edge, where the proposed partition restores $v$ rather than $u$. This comparison covers tuples with original free entries of any grouping: in a mixed tuple grouping does not matter, and where the final tuple is purely free and uses both new and old points they are in separate blocks.

Now consider the component of a necessary $x$. If it is complete, it contains a flagged point. Retain its flag witness and, if the point differs from $x$, a single connecting edge. Otherwise let $V$ be the union of edges through $x$ (the noncomplete component is nontrivial). If $V$ is not complete, cover a missing $r$-set by at most $r$ edges through $x$. On their union the component is already noncomplete. If $V$ is complete, there is an edge meeting it and going outside; take that edge and an edge through $x$ meeting it. Their union cannot be complete, since that would place an outside point in an edge through $x$. These witnesses prove the lemma, for example with $s=r^2+2r$.

## 3. Uniqueness with two surviving free blocks

Suppose a structure has two reduced representations, on cores $A,B$ with rules $P,Q$ respectively. Assume that outside $A\cup B$ there remain $r$ points from each of two different large free blocks of the first representation. Then the representations are identical, including their labelled decorated cores and their normalized partitions.

Indeed on this common free set the fixed equality patterns and the unordered pair $\{u,v\}$ agree. Orientation cannot reverse: take an $r$-set within one surviving block and one point of another. All $r$-sets replacing one member by that point would have to be common-block sets for the second representation, forcing the original $r$-set to be one too. Thus $P=Q$, and the surviving large blocks are also distinguished in the other partition.

We show that $U=A\setminus B$ is releasable in the first core, using the second partition restricted to $U$. On tuples of $U$ alone this is immediate. For a tuple meeting $U$ and $A\cap B$, any other positions not in $A$ can first be represented by common free points with the prescribed equalities, by the first mixed rule. The second mixed rule now permits replacing all $U$ entries by common free points too, preserving equalities. This gives exactly the value prescribed by the restricted first core. Finally consider tuples meeting $U$ and the original free set but not $A\cap B$. Use common free representatives for those original free positions. If there are $r$ distinct arguments, we can choose those representatives in a surviving block different in the second partition from the block of one selected $U$ point. The second rule gives $u$, as required for separate blocks. With fewer distinct arguments the fixed free pattern suffices. These comparisons cover every possible equality pattern on added free positions, since at most $r$ representatives are needed. Hence $U$ is releasable. Interchanging the representations proves the same for $B\setminus A$. Reducedness gives $A=B$. All decorations can now be read with common free representatives, and the common-block $r$-sets determine the normalized free partition.

Two ways to ensure this hypothesis will be used. When counting representations with the same core size $c$, it suffices to have at least $c+2$ large free blocks. If all decorated cores have at most $k$ twin classes, $k+2$ large free blocks suffice **regardless of the two core sizes**. Each twin class of the second decorated core consists of twins in the full structure, while points from different large blocks of the first free set cannot be twins: use $r-1$ companions from one block. Thus the second core can meet at most $k$ such blocks.

## 4. Many twin classes force the sharp large gap

For each rule $P$ let $\mathcal D_P$ be the hereditary closure of the admissible reduced decorated cores. Suppose some $\mathcal D_P$ has unbounded numbers of twin classes. Put $m=\lfloor\lambda^2\rfloor$. For each of its $d_m$ members on $[m]$, take a reduced admissible extension and inside it choose a minimal induced extension $Y$ in which all of $[m]$ are necessary. By the lemma, $c=|Y|\le sm$ (take the union of the witnesses). Also $Y$ is reduced: any nonempty release would miss $[m]$, whose necessity would persist after that release by composability, contradicting minimality.

There is a useful factorial gain when labelling the extension. Each $y\in Y\setminus[m]$ is essential for some $x\in[m]$, meaning that deleting $y$ makes $x$ no longer necessary. For each fixed $x$, all such essential $y$ belong to every certificate for $x$, hence number at most $s$. This is an invariant relation. The automorphism group fixing $[m]$ pointwise thus has all remaining orbits of size at most $s$, so has order at most $s^{c-m}$. For a common $c$ chosen by pigeonhole there are at least
$$
 \frac{d_m}{sm}\frac{(c-m)!}{s^{c-m}}
$$
different reduced admissible cores on $[c]$, since different induced data on $[m]$ cannot coincide.

Count these cores on arbitrary $c$-subsets of $[n]$. Requiring $c+2$ large free blocks loses only a vanishing fraction of the $b_r(n-c)$ partitions: the exclusions number at most $(c+2)^{n-c}$ by coloring all singleton points alike, and $c=O(\lambda^2)$. Section 3 now ensures there is no overcount even across different choices of the marked set. Thus by (4), writing $w=c-m$,
$$
 \frac{f(n)}{b_r(n)}
 \ \ge\ (1-o(1))\frac{d_m}{sm}\frac{\lambda^m}{m!}
       \frac{(\lambda/s)^w}{\binom{m+w}{w}}.
$$
The last factor is at least $(1-s/\lambda)^{m+1}=\exp(-O(\lambda))$ by the negative binomial series. By (5) and Stirling's formula the first factors give at least $\exp(\lambda^2/2-O(\log\lambda))$. This proves (3). The labelling gain here is important: simply paying a factorial for all the extra certificate points need not give this coefficient.

## 5. Bounded twin classes give finitely many templates

Suppose now that all $\mathcal D_P$ have at most $k$ twin classes, uniformly. Let $\mathcal A$ consist of all structures represented by a free rule with a decorated core from its $\mathcal D_P$. Thus $\mathcal A$ is hereditary and contained in $\mathcal H$. Equivalently it consists of all structures represented by **any** admissible core: reduce that core first. The same reduction shows that reduced representations suffice for counting $\mathcal A$.

To describe $\mathcal A$, use at most $k$ numbered groups for core points. For each decorated relation, its truth table records the groups and equalities of arguments. This suffices because every within-group permutation of a twin class is allowed. There are finitely many possible tables, filling in unavailable entries arbitrarily. For each, the multiplicity vectors giving members of $\mathcal D_P$ form a downward closed subset of $\mathbb N_0^k$. By Dickson's lemma this is a finite union of boxes with coordinate ranges $[0,b]$ or $[0,\infty)$. Indeed exclude the finitely many upper orthants of minimal forbidden vectors and distribute the resulting finite conjunction of disjunctions. Hence $\mathcal A$ is a finite union of templates of the following kind:

* a free rule on a partition part;
* finitely many additional optional individual slots and unbounded groups, the former obtained by expanding bounded coordinates;
* every tuple meeting these slots or groups evaluated by their roles and equalities, with free arguments contributing only their equality pattern.

An unbounded group consists of interchangeable points. All roles may be omitted. This description does not require the groups in an arbitrary representation to be maximal twin classes.

**Finite obstructions.** Each such template class has bounded-size witnesses of nonmembership. We give details, since selecting a bounded number of unbounded groups is not the same as selecting a bounded number of points.

Induct on the number of optional slots plus $r$ times the number of unbounded groups. The free class has bounded witnesses by Section 7 of the companion paper. In a nonmember $X$ choose such a bounded obstruction $W$ to the free class alone. In any attempted representation some $x\in W$ must have a nonfree role. Consider all these finitely many branches.

For an individual slot, pin $x$ in it and remove it, encoding all relations involving that point by extra symbols on the residual domain, including nullaries. The resulting membership problem has the same template form with one fewer slot: any relation involving the pinned point has free data determined by equality alone, and arity less than $r$ after substitution. Failure therefore has a bounded witness, which we lift by retaining $x$. Pinning several specified points below uses the same convention.

For an unbounded group $G$ occupied by fewer than $r$ points, replace $G$ by $r-1$ optional individual slots with that role. The measure decreases and $X$ still fails this restricted template, so keep a witness by induction. It remains to rule out $x$ lying in $G$ with at least $r$ occupants. Write $T$ for the twin class of $x$ in $X$, and retain a sample $T_0\subseteq T$ of size $\min(r,|T|)$ including $x$. Form the residual instance on $X\setminus T$ by pinning $T_0$ in role $G$ and removing $G$ as an available role. This instance must fail: success would let us add the rest of $T$ in role $G$, since every tuple uses at most $r$ points and the members of $T$ are interchangeable in $X$. By induction retain a bounded witness $Y$ in this residual instance. Keep $T_0$, $Y$, and, for every $y\in Y$, a tuple witnessing that $x,y$ are not twins in $X$, together with its points. Such a tuple changes truth under their transposition.

In any induced substructure retaining these points, $T_0$ remains in the twin class of $x$ while $Y$ remains outside. If $x$ were placed in $G$ with at least $r$ occupants, its **entire current twin class** could be placed in $G$: delete its members not already assigned to $G$, then copy the role using the $r$ existing occupants, since all tuples have arity at most $r$. No points of $Y$ can use $G$. This would solve the pinned instance on $Y$, a contradiction. This argument also covers an original twin class of size less than $r$ which enlarges after restriction.

Taking the union of the retained witnesses over all branches, including $W$, proves the induction. Taking unions for finitely many templates proves the assertion for $\mathcal A$ too. If $\mathcal A$ is empty use the empty obstruction.

## 6. The remainder

Every $X\in\mathcal H\setminus\mathcal A$ therefore contains a bounded induced obstruction to $\mathcal A$. For each of the finitely many obstruction types that can occur, order its points and pin them. The residual class obtained from members of $\mathcal H$ containing this ordered obstruction is hereditary in the finite language encoding all relations involving the pins as well as the original relations on free points. Its arity is still $r$.

If a residual class is not subcritical, Section 1 applies. A minimum class in this language would decode to an admissible decorated core on the pinned obstruction: only the original arity-$r$ relations can toggle, so every mixed tuple is governed by the decoration. This would place the obstruction itself in $\mathcal A$, impossible. The other alternative gives (3) for the residual class and hence for $\mathcal H$: fix labels for the bounded number of pins. Shifting order by a constant costs only $\exp(O(\lambda))$ by (4), and changes $\lambda^2$ by $o(1)$.

Otherwise all residual classes are subcritical. Counting the bounded pins costs at most a polynomial. Even the hereditary closure of $\mathcal H\setminus\mathcal A$ has speed $O(n^{(1-\delta)n})$ for some $\delta>0$: for any induced restriction keep the full pinned set temporarily, and the remaining chosen points give a residual member of size between $n-O(1)$ and $n$. There are finitely many choices of which pins survive and polynomially many ways to label them. This proves the claimed structure statement.

## 7. Exact main term and attainability

For each rule count all its admissible reduced decorated cores, equivalently the reduced members of $\mathcal D_P$, on a labelled set. Sum their exponential generating functions over rules to get $R(z)$. This is a finite sum of rational polynomials times $e^{jz}$ for nonnegative integers $j$, as follows.

Number the **actual** nonempty twin classes $1,\ldots,t$, $t\le k$. Record the decorated table on the realizable patterns only. For each fixed table the allowed multiplicities are determined by clipping each count at a fixed large cutoff $L$. In fact:

* realizability of patterns and whether distinct groups really are different twin classes are bounded tests, since failure of a transposition uses at most $r+2$ points;
* membership in $\mathcal D_P$ uses the finitely many boxes above, with unrealizable table entries filled canonically, say by zero;
* reducedness is determined by the bounded certificates in Section 2 for one representative of each group.

For the last point, an induced certificate for a representative still certifies necessity in the whole core by restriction of releases. One cutoff works for the finite collection of tables. For each accepted clipped vector use the product of factors
$$
 \frac{z^b}{b!}\quad(1\le b<L), \qquad
 e^z-\sum_{b=0}^{L-1}\frac{z^b}{b!}\quad\text{for a clipped coordinate }L,
$$
divided by $t!$ for the numbering of actual twin classes. This counts every labelled decorated core once, including the empty core with the empty product. It also shows positivity of the leading coefficient in the top exponential term whenever $R\ne0$: take the maximal number of unbounded coordinates in a contributing product.

The labelled convolution $n![z^n]B(z)R(z)$ counts representations. Requiring at least $k+2$ large free blocks makes them unique by Section 3. Other representations contribute only $\exp(O(n))$: the cores have at most exponentially many choices on their own labelled sets by the bounded group description, and the remaining partition with at most $k+1$ large blocks can be coded with $k+2$ colors. This proves (1) with the remainder in Section 6. With constants, repeat the stratum decomposition of Section 7 of the companion paper. Each stratum with $b$ distinct named points simply multiplies the residual main generating function by $z^b$. A stratum satisfying (3) still gives (3) for the full count; finitely many subcritical errors stay subcritical.

For nonzero $R$, the coefficient ratio to $b_r(n)$ is asymptotic to $R(\lambda)$. In the Cauchy integral proof of (4), $R(\lambda e^{\mathrm i\theta})/R(\lambda)=1+o(1)$ uniformly on $|\theta|\le n^{-2/5}$, by the finite polynomial-exponential expression with positive leading term. On the other arcs it is bounded by one in absolute value by the nonnegative Taylor coefficients. This gives (2). For bounded ratios without constants the only possible nonzero $R$ is constant, counting exactly the rules with admissible empty core. Different rules give different minimum classes by the two-block argument. In fact in this case $\mathcal A$ is just the union of those classes.

**Examples.** Use a single $r$-ary relation. Mark special points by the true constant tuples $(x,\ldots,x)$. On the unmarked part use the union of complete $r$-graphs on the partition blocks. All further tuples are false except as follows.

* To realize $J,a$, allow $J$ ordered unbounded groups of marked points followed by a group of at most $a$ marked points. For distinct marked $x,y$ set the relation on $(x,y,\ldots,y)$ precisely for strict increase of groups. This is hereditary. Assignments are counted with extra factor $e^{Jz}\sum_{i=0}^a z^i/i!$ in the generating function; requiring all $J$ groups nonempty and the final one full gives factor $(e^z-1)^J z^a/a!$ and gives distinct structures because the ordered nonempty groups are recovered. For $a=0$ omit the last group. Both estimates have (2) with $q=1/a!$.
* For the sharp large gap allow an arbitrary matching on the marked points, recording both directions of each pair on $(x,y,\ldots,y)$. Isolated marked points are allowed. The generating function is exactly $B(z)\exp(z+z^2/2)$. The same central-arc argument gives ratio asymptotic to $\exp(\lambda+\lambda^2/2)$: the extra exponent varies by $O(\lambda^2 n^{-2/5})$ there, and nonnegative coefficients bound the other arcs. Thus the leading coefficient in (3) cannot be increased.

## 8. The graph gap around the square-root factor

On the closing page of [Balogh, Bollobás and Weinreich, §7, p. 48](https://www.math.u-szeged.hu/~hajnal/seminars/kombszem/cikkek/szemi_enu.pdf#page=20) the scale $\sqrt n\,B_n$ arises in a question about jumps inside the penultimate range. The theorem gives a gap containing that scale. For every fixed hereditary class of simple graphs, one has
$$
 f(n)=O(B_n(\log n)^a)\quad\text{for some fixed integer }a\ge0,
 \qquad\text{or}\qquad
 f(n)=\Omega(B_n n/\log n).
$$
Indeed $r=2$ and $b_2(n)=B_n$. In case 1 a zero main term or $J=0$ gives the first bound, while $J\ge1$ gives the second. Case 2 is larger than either scale.

The orders on either side occur even for finite forbidden lists. Start with a disjoint union of cliques on the free vertices, then add a clique of universal vertices. Allow at most $a$ added vertices in the first example and any number in the second. If the graph is not complete, the free part has at least two cliques, so precisely the added points are universal and the representation is unique. Complete graphs contribute at most $2^n$ representations. The representation generating functions are therefore
$$
 B(z)\sum_{i=0}^a z^i/i!
 \quad\text{and}\quad B(z)e^z,
$$
respectively, giving ratios to $B_n$ asymptotic to $\lambda^a/a!$ and $n/\lambda$ by the coefficient estimate of Section 7.

To verify finite obstructions, in a noncomplete graph the nonuniversal vertices must induce a disjoint union of cliques. A violation is witnessed by an induced three-vertex path among them, retaining a nonneighbor for each of its vertices. If more than $a$ vertices are universal in a noncomplete graph, retain $a+1$ of them and a nonadjacent pair. In each case the retained graph still violates the condition. These are all possible failures, and complete graphs always belong.
