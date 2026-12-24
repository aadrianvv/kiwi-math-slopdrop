# The sharp next primitive orbit-growth gap

Research draft. Proposed proof, not externally verified. Depends on parts of the proposed [rate-two argument](PROOF.md) as specified below.

## 1. The gap

Write $b_n$ for the number of isomorphism types of rooted, non-plane, full binary trees with $n$ leaves; let $\beta=\lim b_n^{1/n}=2.483\ldots$. For a permutation group $G$ on a countably infinite set $M$, denote by $f_G(n)$ its number of orbits on **unordered** $n$-sets.

**Theorem.** Let $G$ be oligomorphic, primitive and closed. Unless it is highly homogeneous or permutation-isomorphic to one of
$$
\operatorname{Aut}(S(2)),\qquad \operatorname{Aut}^{\pm}(S(2)),
$$
there is a polynomial $p$ with
$$
 f_G(n)\ \ge\ \frac{\beta^n}{p(n)}
 \qquad(n\ge 1).
 \tag{1}
$$
Here $S(2)$ is the local order, and the superscript permits global edge reversal. The bound on the base in (1) is optimal. For nonclosed groups take the closure throughout.

This establishes, subject to the proof and its stated dependency, the next gap expected in [Simon's 2018 preprint, p. 1](https://arxiv.org/pdf/1810.06531#page=1), in his **polynomial-denominator** formulation, not just the exclusion of certain limits. See also [Bodor's 2023 SSAOS talk, final slide](https://www.math.sk/ssaos2023/slides/Talk_Bodor_Bertalan.pdf#page=56). The statement here is for primitive groups only. We do not classify the groups attaining the new threshold. Neither the binary-tree example nor its growth rate is new.

Write **P** for [*The primitive groups at exponential rate two* (fixed version)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/fae7c23bdab40dbeddd9210f72a8ab8cc6bddcd7/research/braunfeld-rate-two/PROOF.md). We use its finite-chart analysis and the first two steps of its infinite-chart analysis. The new obstacle is that a second orbit confined to very large parts of ordered compositions need not exceed a prescribed base above two. We instead bound the **whole profile of the supported group on a fibre** and use the resulting low-arity rigidity. For the Jordan-set step we give a direct counting argument, using the classical maximal-homogeneity/overlap method from [Neumann's lectures, §§46–48](https://arxiv.org/pdf/2307.11564#page=96); compare [Adeleke–Neumann on primitive Jordan sets](https://doi.org/10.1112/jlms/53.2.209). We do not need to deduce a growth estimate from a structural classification of Jordan groups.

### The numerical input

For clarity, $B(z)=\sum_{n\ge1}b_nz^n$ satisfies
$$
 B(z)=z+\tfrac12\big(B(z)^2+B(z^2)\big).
$$
This follows by taking the unordered pair of subtrees at the root. The plane tree series $C(t)=(1-\sqrt{1-4t})/2$ dominates $B(t)$ coefficientwise. Thus $D(z)=1-2z-B(z^2)$ is analytic on $|z|<1/2$. Its first positive zero $q$ is simple, and
$$
 t_0=\frac{161}{400}<q<0.45.
$$
Indeed $B(t_0^2)\le 1-\sqrt{1-2t_0^2-C(t_0^4)}<1-2t_0$ by direct substitution (use the small root at $t_0^2<1/4$); the other inequality uses just $b_1=1$. For the displayed decimal, put $R_0^-(t)=t,\ R_0^+(t)=C(t)$ and $R_{j+1}^\pm(t)=1-\sqrt{1-2t-R_j^\pm(t^2)}$. These bound $B(t)$ from below and above for $0\le t\le0.2$. Direct substitution gives $2z+R_2^-(z^2)>1$ for $z=1/2.483$ and $2z+R_2^+(z^2)<1$ for $z=1/2.484$. The triangle inequality, with equality requiring the linear term to be positive real, excludes other zeros on $|z|\le q$. Write $D(z)=(1-z/q)U(z)^2$ on a slightly bigger disk, with $U$ analytic and $U(q)>0$. It follows that
$$
 b_n\sim\frac{U(q)}{2\sqrt{\pi}}q^{-n}n^{-3/2},\qquad \beta=1/q.
$$
Indeed expand $B=1-U(z)(1-z/q)^{1/2}$ at zero, replacing $U(z)$ by $U(q)+(1-z/q)V(z)$; the binomial coefficients and Stirling give the displayed leading term and $O(q^{-n}n^{-5/2})$ for the remainder by convolution with the exponentially decreasing coefficients of $V(qz)$.

The standard example is the homogeneous structure on binary tree leaves. One may take the age of the finite trees above on their sets of leaves with the ternary relation distinguishing, for three distinct leaves, the pair whose common ancestor lies strictly below the three-way common ancestor. This recovers all clusters: the cluster spanned by $x,y$ consists of them and the other leaves $z$ for which $x,y$ are **not** that distinguished pair. Restriction suppresses unary vertices. This is an amalgamation class: a new leaf is attached by subdividing an edge, allowing the stem above the root; to amalgamate two one-leaf extensions attach both, in either succession along the edge if they use the same edge. The empty base is immediate; iterating one-point amalgamation gives ordinary amalgamation. Thus the Fraïssé limit is pair-transitive and has $f(n)=b_n$.

## 2. Smallness and charts

Call an oligomorphic action **small** if it does not satisfy (1) for any polynomial. We use some elementary rules.

* $f(n)$ is nondecreasing (Cameron–Pouzet; see [Simon, p. 1](https://arxiv.org/pdf/1810.06531#page=1)). To recall a proof, the map summing a real function on $k$-sets over all $k$-subsets of each $(k+1)$-set is injective on an infinite domain. Indeed for a kernel vector subtract the sums obtained by adjoining $x$ or $y$ to an arbitrary $k$-set avoiding them. The differences of its two restrictions with $x$ or $y$ inserted lie in the preceding kernel on the complement of $x,y$. Induct from $k=0$ to get invariance under each replacement and then vanishing. Restrict this equivariant injection to invariant functions. In particular $k$-set homogeneity implies all smaller set homogeneities, without an oligomorphicity requirement.
* Smallness passes to finite parameter stabilizers, as $f_{G_A}(n)\le O_A((n+1)^{|A|}) f_G(n+|A|)$ by marking the named tuple in the union as in P §2. It passes to finite-index subgroups as well. It passes from a stabilizer to its induced action on an invariant subset or quotient thereof, and to the closure of that action: for the quotient lift each set to a transversal. These rules apply with finitely many imaginary parameters by taking real representatives. All the actions so obtained remain oligomorphic.
* If arbitrary ordered compositions with $c_r$ possible labels for a part of size $r$ are distinguished on $n$-sets over a fixed finite tuple (possibly with one extra fixed final part), smallness implies
$$
 \sum_{r=1}^R c_r q^r\le 1
 \tag{2}
$$
for every $R$, provided $c_1\ge1$. Otherwise choose $\theta>\beta$ with $\sum_{r=1}^Rc_r\theta^{-r}>1$. The word counts using these sizes satisfy $w_n=\sum_{r=1}^R c_r w_{n-r}$ for $n\ge R$, with positive initial counts, so are at least a constant times $\theta^n$ by induction.

A chart, as in P, is a definable quotient of a transitive real orbit over finitely many real parameters onto an infinite linear order. Use the canonical language naming finite tuple orbits. In all applications, additional relations invariant over a fixed finite tuple are definable there by oligomorphicity.

**Finite-chart rule.** In a closed primitive small action, if no chart has infinite fibres then the action is highly homogeneous or one of the two local-order actions.

Here are the exact dependencies of this rule. In the non-highly homogeneous case P §§2–3 and §§5–9 apply with smallness replacing P (1), **without** its §4. In fact the stable obstruction in [Braunfeld, Theorems 3.8 and 5.3](https://arxiv.org/pdf/1910.04380v3#page=7) and the growth conclusion of [Braunfeld–Laskowski, corrected Theorem 5.3](https://math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf#page=24) use factorial lower bounds, impossible under smallness. Thus the same monadic NIP and endless indiscernible triviality inputs apply, as does Simon's existence of a chart. The last paragraph of P §4, ruling out infinitely many infinite fibres of any definable ordered surjection by passage to a single orbit, follows from the hypothesis here. The only growth contradictions in P §§5–9 are factorial and three dense colours giving $3^n$, again impossible, since $3>\beta$. This proves the rule. In particular a primitive small action homogeneous on triples and without infinite-fibre charts is highly homogeneous: cyclic and transitive triples are distinguished even under global reversal.

For $X\subset M$ write $G[X]$ for the group supported there, fixing $M\setminus X$ pointwise, also regarded as acting on $X$.

## 3. A supported pair-homogeneity obstruction

**Lemma 1.** In a primitive small action which is not highly homogeneous, there is no infinite set $F$, definable with finite parameters, with infinitely many pairwise disjoint translates, such that $G[F]$ is transitive on unordered pairs in $F$.

**Proof.** We spell out the Jordan-set argument. First $G$ has no nonidentity finitary element. Indeed, the real algebraic closure of a single point consists only of that point (P §2). Given a nonempty finite support, fix one point in it and move all others off it by Neumann's lemma. The commutator with the resulting conjugate is a single 3-cycle. Primitivity then implies high homogeneity, as in P §3.

Call an infinite set $X$ a $k$-region if $G[X]$ is transitive on its $k$-sets. Two regions, even just 1-regions, cannot meet in a nonempty finite set: move that set off itself within each of them by Neumann's lemma and take the commutator. It is nonidentity and finitary by the calculation in P §3. Two intersecting $k$-regions have a $k$-region as union: move the part of a $k$-set lying in the first into the infinite intersection, then use the second. In particular whenever there is any $k$-region, $G$ itself is $k$-set homogeneous. The incidence components of all its translates on points form an invariant equivalence, so any two finite sets are contained in a finite connected union of translates. Thus the possible $k$ are bounded.

We also need the stronger classical overlap observation for $k\ge2$ (compare [Neumann, Lemma 46.3 and the proof of Theorem 47.2](https://arxiv.org/pdf/2307.11564#page=96)). If two $k$-regions $X,Y$ meet and neither contains the other, their union is a $(k+1)$-region. Given a $(k+1)$-set in it, arrange that it meets both $X\setminus Y$ and $Y$. If it misses $X$, use transitivity on $Y$ to get a point into the overlap. Now if entirely in $X$, use pair homogeneity there to put one point in $X\setminus Y$ and another in the overlap. If not entirely in $X$, move a point of $X$ into $X\setminus Y$ by transitivity on $X$, leaving the point outside $X$ in $Y$. Now the $1$ to $k$ points in $Y$ can be moved to one fixed point of $Y\setminus X$ and all the others into the overlap. Finish by moving the $k$ points now in $X$ to a fixed $k$-set in $X$.

Suppose $F$ as in the lemma exists. We first get a parameter-definable coinfinite 2-region $U$ containing a **proper translate of itself**. Take $U=F$ if possible. Otherwise no two translates of $F$ are properly nested. Each translate meets only finitely many members of a fixed disjoint sequence of translates: except where its defining real tuple meets a member, the supported group on the member preserves the translate, forcing disjointness or containment of the member. This proves that every finite union of translates is coinfinite. Maximize $k\ge2$ among finite unions that are $k$-regions, and choose such a union $U$. Its translates are laminar (disjoint or nested), since a proper overlap would raise $k$ within this class of finite unions. If none were properly nested, these translates would partition $M$ contrary to primitivity. This gives $U$ in every case.

Next maximize $k$ among **all** $k$-regions contained in $U$. A witness $X$ can be chosen properly contained: if necessary transport $U$ to its proper translate in $U$. The orbit $\mathcal L$ of $X$ under the setwise stabilizer of $U$ is laminar by the stronger overlap observation. Its members cover every pair of $U$ in the sense that some member contains both points, and they separate every pair in the sense that some member contains exactly one. These statements use pair homogeneity of $G[U]$.

If $\mathcal L$ is a chain, its membership profiles linearly order $U$ with the members of $\mathcal L$ as initial segments. Explicitly put $x<y$ when some member contains $x$ but not $y$; chain and separation give a strict linear order. It is preserved by $G[U]$, and every member has transitive supported group. So $G[U]$ is highly homogeneous: match two increasing lists from the right, first by transitivity, then moving the current entry to its target by a supported group on an initial segment containing both and omitting the already matched suffix (separate the larger of current and target entries from the next matched entry). This contradicts bounded $k$.

Otherwise take two disjoint members. A member containing one point of each contains both entire members by laminarity, so each member contains two disjoint members by transport. Recursively realize any full rooted binary tree by putting the children in disjoint submembers and choosing one real point at each leaf. The nonempty traces of $\mathcal L$ on these points are exactly the clusters of the tree. Indeed any trace is compatible by nesting or disjointness with every cluster and if its least containing cluster is internal, it meets both children so contains them both. The traces are invariant as a family under the setwise stabilizer of $U$, so naming the finite defining parameters of $U$ gives at least $b_n$ set orbits. This violates smallness. $\square$

## 4. The fibre bound

Work now in a closed primitive small action $G$ which is not highly homogeneous. We allow a mild generalization of chart here:
$$
 \pi:D\to V
$$
is definable over a finite tuple $A$ of possibly imaginary parameters, with $D$ a subset of the real domain, $V$ an infinite ordered quotient transitive under $G_A$, and fibres infinite. We do **not** need transitivity on $D$. Consider a fibre $F=\pi^{-1}(v)$ for which $A$ has real representatives outside $F$, i.e. a finite tuple outside $F$ whose pointwise stabilizer fixes $A$. This always holds for the usual chart since its real base is disjoint from its domain.

**Lemma 2.** $H=G[F]$ is closed oligomorphic on $F$ and
$$
 \sum_{r\ge1} f_H(r) q^r\le1 .
 \tag{3}
$$
For each finite list of arities its tuple-orbit partitions there are already induced by fixing $A$, some finite tuple $C$ of real points outside $F$, and preserving $F$ setwise.

**Proof.** Steps 1 and 2 of P §4 still hold. We detail why. $V$ is densely ordered without endpoints by transitivity and oligomorphicity. Every definable subset over any additional finite tuple of reals is a finite union of convex sets: otherwise arbitrary composition words with two labels for every size occur by alternating the colours of the positions; $2q/(1-q)>1$. Thus on each open gap between the cuts fixed by these parameters and $A$, including end gaps, the stabilizer is transitive on positions. Here cuts are nonempty proper initial segments without greatest element, identified with the corresponding positions when the strict lower sets are realized.

As in P, adding one real $e$ to the parameters creates no cut except possibly $\pi(e)$ when $e\in D$. Indeed for a new cut in a gap, transport it as a function $s$ of the orbit of $e$ over the old parameters. Its range there is infinite. If the orbit misses the preimage of the gap, these new points provide an alternative singleton part ordered by the new cuts. If not, the orbit projects onto the whole gap by transitivity on **positions**. If $s(e)$ differs from $\pi(e)$, orient the order so that $s(e)>\pi(e)$, and at each singleton part put the next position below or above its $s$-cut, always strictly increasing the ordinary positions. Use representatives of that orbit throughout and append an extra final part. Both alternatives violate (2), since
$$
 \frac q{1-q}+q>1.
$$
This is the same bit readout as in P. There are no cuts over $A$ alone; induction gives that $v$ is inside a transitive gap after naming any finite real $C$ outside $F$.

Let $H_C$ denote the restrictions to $F$ of elements fixing $A,C$ and preserving $F$ setwise. Each $H_C$-orbit of $r$-sets can be used as a separate label for parts of size $r$ at positions in this gap. Transport the orbit to each such position; choices are independent, and labels are recovered under the stabilizer of $A,C$ because the position of a nonempty part is recovered from any one of its members. By (2) the truncated sum for $H_C$ is bounded by one, for every $C$ and every truncation.

In particular there are at most $r!q^{-r}$ orbits on injective $r$-tuples, uniformly in $C$. The partitions refine as $C$ increases; the maximum number of parts is attained, and one can take a common tuple for any finite list of arities. As in P §4 the stabilized partitions are exactly the orbits of $G[F]$. Indeed any matching allowed at length $r$ extends in either direction using a finite $C$ attaining the maximum at $r+1$; the resulting back-and-forth bijection of $F$, extended identically elsewhere, preserves every finite tuple orbit of $G$ and hence belongs to $G$. Conversely $G[F]\le H_C$ on $F$ by the representatives assumption. Closedness of this supported action is immediate. Stabilize through each truncation to obtain (3). $\square$

**Lemma 3.** $H$ is transitive, and it preserves either a perfect matching or a partition into two infinite classes. On subsets of at most six points, the only distinctions are, respectively, the number of complete pairs or the unordered pair of class counts.

**Proof.** Write $a_r=f_H(r)$. We have $a_1=1$ since $2t_0+t_0^2/(1-t_0)>1$. Also $a_2\ne1$ by Lemma 1, as $F$ is definable over finite parameters and the fibres give infinitely many disjoint translates. By monotonicity $a_2=a_3=2$: indeed
$$
 t_0+2t_0^2+\frac{3t_0^3}{1-t_0}>1 .
$$
Colour pairs by their two orbits; using infinite Ramsey name as edges a colour with an infinite independent set. There is a mixed triple, so triangles are impossible. If all degrees are one we have a perfect matching. Otherwise some triple has two edges, so no triple has just one. Nonadjacency with equality is then an equivalence, with exactly two classes by triangle-freeness, both infinite by transitivity. In either case $a_r\ge 1+\lfloor r/2\rfloor$. But
$$
 \frac{t_0}{1-t_0}+
 \frac{t_0^2}{(1-t_0)(1-t_0^2)}+t_0^6>1.
$$
The first two terms sum the lower bounds over all $r\ge1$, so (3) forces equality through size six. $\square$

## 5. Excluding the matching

We will use [Cameron's classification, as stated by Simon, p. 1](https://arxiv.org/pdf/1810.06531#page=1): on a countably infinite set a closed highly homogeneous group is the full symmetric group or one of the four order groups (preserve a dense linear or circular order, with or without allowing reversal). In particular every such group contains the full automorphism group of some dense linear order without endpoints.

Take $C$ sufficiently large outside $F$ that the matching is preserved by $H_C$ in Lemma 2; retain the right to enlarge $C$. Write $I$ for the set of blocks, each of size two. The closure $K_C$ of the induced action on $I$ is small by §2 and homogeneous on sets up to size six by the transversal case of Lemma 3. In particular it is primitive.

Suppose $K_C$ is not highly homogeneous. By the finite-chart rule it has an infinite-fibre chart with real block parameters $T$. Pull it back to the real points in $F$ above the block domain, taking **both** members of every pair. This is a chart in the generalized sense of §4. In fact take as base $A,C,v$ and the named blocks $T$ as imaginaries. Every block relation in the chart is invariant under the stabilizer of this base, hence definable. The order of positions is transitive under this stabilizer: the dense induced group can realize any prescribed finite block action, including fixing $T$. Here and below the ordered quotient itself can simply be presented by the definable comparison on its domain. Imaginary names for blocks and the ambient fibre can be taken with their defining parameters. For any chosen new fibre, the old $A,C$ have representatives outside $F$, the position $v$ can be represented by a point of $F$ over a different new position, and the blocks of $T$ are outside the transitive infinite block domain.

Let $E$ be this new fibre and $J\subset I$ the corresponding block fibre. Lemmas 2–3 apply to $E$. Its supported group preserves the old matching, as it fixes the exterior representatives and preserves $F$ setwise. Complete pairs and cross pairs in $E$ are already two distinct orbits in total, so all cross pairs are conjugate. On blocks this gives pair homogeneity supported on $J$, in $K_C$. But $J$ is definable over finite parameters **in the block action** and has disjoint translates there by the original block chart. Lemma 1 applied to $K_C$ is a contradiction.

Thus every sufficiently late $K_C$ is highly homogeneous. It follows that the block action of $H$ itself is highly homogeneous. Indeed to match $r$ blocks, stabilize the $H_C$ tuple orbits on $F$ through length $2r$ by Lemma 2, and use high homogeneity of $K_C$ and density. The block image $K$ of $H$ is closed: if induced permutations of the blocks converge to a permutation, choose a subsequence of lifts on which the two-point bijections on each block eventually agree. This gives a limiting permutation of $F$ in $H$. The same compactness argument shows that the image of any closed subset of $H$ is closed in $K$.

Label each two-point block by $0,1$ arbitrarily. The kernel $W$ of the block action is a closed linear subgroup of $\mathbb F_2^I$, invariant under permutations from $K$. It is proper because a single flip is a forbidden finitary element (§3). Thus there is a nonempty finite set on which every vector of $W$ has even sum: some finite projection is proper and has a nonzero annihilator. By high homogeneity this holds for all subsets of that size. Replacing one entry at a time shows that vectors in $W$ are constant.

For a finite set $T$ of blocks, on the subgroup fixing each block in $T$ individually, the **difference** of the flips on any two of them is a homomorphism to $\mathbb F_2$. It factors through the pointwise stabilizer $K_{(T)}$ because $W$ is constant on $T$. Its kernel there is closed by the preceding compactness argument, hence open by finite index.

We recall why every such homomorphism vanishes for $K=\operatorname{Sym}(I)$ and also for the four order groups when $|T|\ge3$. The pointwise stabilizer is a symmetric group on the remaining infinite set, or a finite product of full dense-linear-order groups on complementary intervals, with reversal impossible in the order cases. Each factor has no proper open normal subgroup. Such a subgroup would contain a finite point stabilizer. Given a finite partial map from the group, move a conjugate of that stabilizer's finite base away from the map (above all its arguments and values in the ordered case). The partial map can now be extended fixing that conjugate base. This gives density, and an open subgroup is closed. The product case follows one factor at a time.

In the order cases take six fixed blocks. Their setwise stabilizer induces at most $12$ permutations on them, and for each such permutation there are at most two actions on the choices of one point per block by the vanishing of the differences. But all $2^6$ choices must be conjugate by Lemma 3.

In the symmetric case use just two blocks. Because the relative flip vanishes on their pointwise block stabilizer, ordered point-pairs from distinct blocks have at least two orbits under $H$: changing a single lift cannot preserve the orbit. Unordered pairs of this kind are all conjugate, so there are exactly two ordered orbits interchanged by reversal. Either defines a tournament on each transversal. Changing the lift in one block reverses all incident edges. On three blocks this produces both cyclic and transitive triples (switch the middle vertex of a transitive triple, or any vertex of a cycle), contrary to Lemma 3. This excludes the matching.

## 6. Excluding two infinite classes

Write $F=P_0\sqcup P_1$ and let $H^+$ be the subgroup of $H$ preserving both classes, of index two. Its action on either class is homogeneous on subsets through size six by Lemma 3. We use the following observation.

**Lemma 4.** There is no generalized chart of §4 with domain contained in $P_0$, infinite fibres, and real representatives of the base outside a chosen fibre.

**Proof.** Otherwise with $E$ such a fibre, $G[E]$ acts transitively there by Lemma 3. Set $N=G[P_0]$. It is nontrivial, and is normal in $H^+$. Because $H^+$ acts primitively on $P_0$, $N$ is transitive there.

Give each unordered pair in $P_0$ its $N$-orbit label. For two points in $E$ and one in $P_0\setminus E$, the two edges from the latter have the same label. The partition of pairs into labels is $H^+$-invariant. Hence by triple homogeneity either every triple has just one edge label, or every triple has exactly two. The former makes $N$ pair homogeneous. To exclude the latter, in each triple distinguish the common endpoint of the two equally labelled edges. Enumerate an infinite subset and thin by Ramsey so that the distinguished endpoint is always in the same position. It cannot be the middle: for $a<b<c<d$ we would have the same labels on $ab,bc,cd$ and also on $ab,bd$, contradicting the inequality of $bc,bd$ in $b<c<d$. In the first- or last-position case disjoint edges have different labels on every quadruple of this subset, by comparing each edge to the edge joining their two distinguished extremes (equivalently, the label of an edge there depends injectively on its first, respectively last, endpoint). By four-set homogeneity no two disjoint edges anywhere have the same label. Since no triangle is monochromatic, any label on at least two edges has a unique star centre. This centre is fixed by $N$, a contradiction.

Thus $N$ is pair homogeneous. The class $P_0$ is definable over finite parameters in $M$: the partition on $F$ is preserved after fixing the finite exterior tuple from Lemma 2 for pairs, and one further point picks a class. Its translates include pairwise disjoint copies over the disjoint translates of $F$. Lemma 1 contradicts pair homogeneity. $\square$

Fix $S\subset P_1$ of size one or two. The subgroup of $H^+$ preserving $S$ setwise is homogeneous on four-sets of $P_0$: apply Lemma 3 to their unions with $S$, for which the two class counts are unequal. As before choose a sufficiently large finite exterior $C$ so $H_C$ preserves the two-class partition; take the subgroup preserving the classes and $S$ setwise and let $K_{C,S}$ be its induced action on $P_0$, closed up. This is primitive, homogeneous through four, and small. If not highly homogeneous it has an infinite-fibre chart by the finite-chart rule. Such a chart is a generalized chart in $M$ with domain in $P_0$, impossible by Lemma 4. Indeed as in §5 take the additional names for $F$, the class $P_0$, the unordered set $S$, and the chart parameters. Representatives outside a chosen fibre are available: any member of $P_1$ in $S$ specifies the ambient position and the opposite class once the exterior tuple is fixed; the chart parameters are outside the transitive domain. Transitivity on positions again follows from density on finite tuples.

Consequently the projection on $P_0$ of the setwise stabilizer of $S$ in $H^+$ is highly homogeneous. To see this for $r$-sets, stabilize through length $r+|S|$ by Lemma 2 and use a matching from the finite-exterior group carrying $S$ to itself as well as matching the two $r$-sets. The pointwise stabilizer has the same homogeneity: a normal subgroup of finite index in a highly homogeneous action remains highly homogeneous. For each $r$, Ramsey gives an infinite subset on which all $r$-sets have one subgroup orbit. Every $2r$-set can be mapped into this subset by the whole group, which permutes the subgroup orbits by normality.

For $b\in P_1$ let $K_b$ be the closure on $P_0$ of the $H^+$-stabilizer of $b$. All $K_b$ are highly homogeneous and conjugate. For $b\ne c$ their intersection contains a highly homogeneous group by the two-point case. We claim that all $K_b$ are equal.

Indeed they are either all full symmetric, or all of the same one of Cameron's four order types by conjugacy. Two of them contain the same full automorphism group of some dense linear order $<$ without endpoints by applying Cameron to the closure of their common highly homogeneous subgroup. There is only one group of each of the four types containing that linear order group. A preserved linear order or an oriented circular order must agree with $<$ or its circularization up to reversal, by considering increasing pairs or triples. For linear betweenness, the middle position on increasing triples is forced: choosing instead the first or last gives one of four points as middle on three triples, which is impossible. For circular separation, the pairing on increasing quadruples has to be the alternating pairing. Either other rule would make the first two or the first and last of five ordered points a separating pair against every pair of the other three, impossible in a circle. This proves the claim.

Finally the canonical structure on $F$ of $H^+$ is monadically NIP: its profile is bounded by $2q^{-n}$ by (3), so the growth theorem used in §2 applies. Order $P_0$ by a dense linear order without endpoints whose automorphism group lies in the common $K_b$. The sequence enumerating $P_0$ in this order is indiscernible over each individual $b\in P_1$, since the actual projection is dense in $K_b$. By [endless indiscernible triviality, corrected version](https://math.umd.edu/~laskow/Pubs/Corrigenda.pdf#page=1), it is indiscernible over $P_1$ together. Thus every increasing automorphism of $P_0$ extended by the identity on $P_1$ is in $H^+$: it preserves every finite tuple orbit, and $H^+$ is closed. This contradicts Lemma 1 applied to $P_0$.

We have excluded both alternatives of Lemma 3. There can be no infinite-fibre ordinary chart, and the finite-chart rule proves the theorem. $\square$
