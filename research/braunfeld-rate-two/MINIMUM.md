# The least unlabelled growth outside interpretations in the rationals

Research draft. Proposed proof, not externally verified. Uses parts of the proposed [rate-two proof](PROOF.md), not the further gap theorem.

## 1. Statement

For an $\omega$-categorical structure $M$ write $u_n(M)$ for the number of orbits of its automorphism group on unordered $n$-element subsets. Let $S(2)$ be the local order on a countable dense subset of a circle with no antipodal pairs, with directed edges by positive displacement less than a half-turn. Put
$$
 h_n=f_{\operatorname{Aut}^{\pm}(S(2))}(n),
$$
where $f_G$ counts unordered set orbits and the sign permits simultaneous edge reversal.

**Theorem.** If $M$ is not first-order interpretable in $(\mathbb Q;<)$, then $u_n(M)\ge h_n$ for every sufficiently large $n$.

This is [Bodirsky–Bodor–Marimon, *Taking model-complete cores*, Conjecture 4.45](https://arxiv.org/pdf/2512.21278v2#page=41) (**BBM**). Their Proposition 4.42 identifies the signed group with $\operatorname{Aut}(S;\mathrm{Betw})$ and Corollary 4.44 proves this example is not interpretable in $(\mathbb Q;<)$. We also show that, outside the interpretation class, equality for **all** sufficiently large $n$ characterizes the signed local-order action. The conclusion compares the exact integer orbit counts, not just the common exponential scale $2^n$ or a leading asymptotic. No primitivity or transitivity assumption is made.

[Bodor, *Structures with not too fast unlabelled growth*, Theorem 10.4](https://arxiv.org/pdf/2507.16985#page=47) already gives a $2^n/p(n)$ lower bound outside these interpretations, with an unspecified polynomial. We retain the small exponential base obstruction from [the proposed rate-two argument **P**](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/fae7c23bdab40dbeddd9210f72a8ab8cc6bddcd7/research/braunfeld-rate-two/PROOF.md), but have to allow highly homogeneous supported subsets, finite interalgebraicity classes and disconnected colour covers. The last possibility requires comparing periodic with antiperiodic binary words.

## 2. Order codings and two lifts

All groups below act on countable sets, with the topology of pointwise convergence; closure does not change finite tuple orbits. Write $A=\operatorname{Aut}(\mathbb Q;<)$ and $Q^{[d]}$ for strictly increasing $d$-tuples of rationals, with $Q^{[0]}$ a singleton. An **order coding** for a permutation group identifies its domain with a finite disjoint union of sets $Q^{[d]}$, with separate copy labels allowed, so that the diagonal action of $A$ is contained in the group. Such a coding of the automorphism group gives a first-order interpretation: tuple relations pull back to unions of finitely many order patterns, and finitely many copy labels can be represented by distinct equality patterns on auxiliary coordinates, ignored except for their patterns. The converse is [BBM, Lemma 4.25](https://arxiv.org/pdf/2512.21278v2#page=33).

We give the relevant finite-cover argument to account also for the use of auxiliary finite fibres below. Compare Bodor, Theorem 5.2, on finite covers of reducts of the rational order.

**Lemma 1 (finite labels).** Suppose $G$ acts oligomorphically on $X$, preserving a partition into finite blocks with block set $Y$. If the closure of its induced action on $Y$ admits an order coding, one may label each block by $1,\ldots,m$ for its size $m$ so that every transformation of the blocks by the coded $A$, carrying labels identically, is in the closure of $G$ on $X$. In particular this closure admits an order coding.

**Proof.** Block size is constant on each coded summand by density on finite tuples. Start with any labelling. For each increasing list of $r$ rationals, form the table of all blocks coded by subtuples of the list, listing all their members in label order, in fixed order of summands and subtuple positions. The $G$-orbit of the resulting tuple has only finitely many possibilities for each $r$.

We can choose the labels so that any two tables of the same list size are in the same orbit. Indeed, to satisfy all such conditions on a finite set $W$ of rationals, take an infinite subset of the rationals homogeneous in the initial table colours simultaneously for list sizes up to $|W|$, by Ramsey's theorem. Move $W$ increasingly into this subset. The induced map of the finitely many blocks on $W$ is realized by an actual element of $G$, since the map of the rationals extends to an element of $A$ and the induced action is dense in its closure. Pull the initial labels back by this element. Now use compactness of the product of the finite labelling sets; the conditions for individual pairs of tables are clopen. With these labels any coded order automorphism lifting by labels is approximated on every finite set by elements of $G$, by taking a list containing all relevant rational coordinates. $\square$

Write $G[X_0]$ for the group supported on $X_0$, i.e. fixing the complement pointwise, viewed also as acting on $X_0$. A group is **highly homogeneous** if it is transitive on subsets of each given finite size.

**Lemma 2 (independent highly homogeneous fibres).** Let $G$ be closed oligomorphic on $X$ and preserve a partition with block set $Y$. Suppose each block is a singleton or is infinite with $G[B]$ highly homogeneous on it. If the closure of the induced action on $Y$ admits an order coding then so does $G$.

**Proof.** For an infinite block the supported action is closed. By [Cameron's classification, recalled by Simon on p. 1](https://arxiv.org/pdf/1810.06531#page=1), it is symmetric or one of the four groups preserving a dense linear or circular order, with or without reversal. In suitable coordinates it contains $A$; cut the circle at a non-realized position for the circular cases. Each such reference group $H$ has finite index in its normalizer in the symmetric group. Indeed for the oriented orders a normalizing map can only preserve or reverse the order, by testing on increasing pairs or triples. For the unoriented orders, a transported linear betweenness or circular separation would be invariant under $A$ in the chosen coordinates. Linear betweenness must pick the middle of an increasing triple: otherwise one of four points would be middle on three triples. Circular separation must pair alternate positions on increasing quadruples: either other rule would, on five points, separate a fixed pair (first two, or first and last) against all three pairs of the other points, which is impossible. This proves the claim, including the trivial symmetric case.

Choose a reference copy on the rationals for each block orbit of infinite blocks. For every such block $B$ take the set of identifications $j:\mathbb Q\to B$ conjugating the reference group to $G[B]$, modulo precomposition by the reference group. This is a nonempty finite set by the normalizer assertion. These finite sets, with a singleton over each singleton block, form an auxiliary action of $G$ over $Y$: transport the identifications by postcomposition. It is oligomorphic since the base is and fibre sizes are uniformly bounded.

Use Lemma 1 on this auxiliary action, and in each infinite block choose a representative $j_B$ of the class with label one. Thus any coded block motion can be realized on any finite list of blocks by $g\in G$ with
$$
 j_{gB}^{-1} g j_B \in H
$$
on each listed infinite block, for its reference group $H$. Over such a coded $Q^{[d]}$ append one further rational coordinate strictly greater than the preceding ones (arbitrary for $d=0$). Identify the set of allowed last coordinates above each individual base tuple increasingly with $\mathbb Q$, then with its block by $j_B$. Retain singleton blocks unchanged. Under a diagonal element of $A$, the last-coordinate transport between two such fibres is increasing in their rational coordinates and so belongs to the reference group. On a finite list we can therefore correct $g$ independently on the target blocks using the corresponding supported groups to realize this exact transport. Closedness gives the full diagonal action as claimed. $\square$

## 3. Removing supported regions

We call a group action **eligible** here if it is closed oligomorphic and
$$
 f_G(n)<h_n \quad\text{for infinitely many }n.
 \tag{1}
$$
We prove that all eligible actions admit an order coding, by induction on the number of orbits of **ordered pairs including the diagonal**. Finite domains admit a coding immediately. For any invariant equivalence with a nonsingleton class, the closure of the action on its classes has strictly fewer pair orbits: the map on pairs is surjective and a same-class off-diagonal pair and a diagonal pair project to the same pair. Its $n$-set profile is no larger than the original one by lifting sets to transversals. Thus for infinite quotients eligibility passes to the quotient, and in all cases we may use a coding of the closed quotient action.

First collapse any nonsingleton classes of the equivalence of mutual real algebraicity,
$$
 x\sim y\quad\Longleftrightarrow\quad
 x\in\operatorname{acl}(y),\quad y\in\operatorname{acl}(x).
$$
Here real algebraicity means finite orbit under the point stabilizer. The classes are finite by oligomorphicity. If the reduction applies we are done by Lemma 1. So we may assume there are no distinct interalgebraic points. We do **not** assume that $\operatorname{acl}(x)$ consists only of $x$.

Suppose now that there is an infinite subset $F$ on which $G[F]$ is highly homogeneous. There is an invariant partition into such regions and singletons. Here are details avoiding any use of primitivity.

* If two such regions $F,E$ meet infinitely then $G[F\cup E]$ acts highly homogeneously there: the part of a finite set in $F$ can be moved into the intersection and then all points are in $E$.
* Suppose they meet in a nonempty finite set $T$. Take $g\in G[F]$, $h\in G[E]$ moving $T$ off itself. As in P §3, $u=ghg^{-1}h^{-1}$ acts on the triples $(t,gt,ht)$ by 3-cycles in that order, and is supported on their union $L$. Conjugate it by a map supported on $F\cup E$ so the new support meets $L$ in just one point $s\in gT$: move $L\cap F$ into $F\setminus E$ with the indicated intersection, then move $hT$ off $L$ inside $E$. The commutator of $u$ with that conjugate is a 3-cycle on $s,u(s)$ and a third point of $F\cup E$.
* Consider the hypergraph of the translates of this triple under $G[F\cup E]$. Its incidence component containing $s$ contains $u(s)\in E\setminus F$. Since the supported group of $F$ fixes $u(s)$ and moves $s$ transitively in $F$, the component contains all of $F$. Likewise it contains all of $E$. The conjugate cycles thus generate the finitary alternating group on the union by the elementary connected-triples argument in P §3. This again gives high homogeneity on the union.

The incidence components of **all** the infinite regions in question therefore have highly homogeneous supported groups: a finite list in a component is contained in a finite connected union of regions. This partition, with singleton blocks elsewhere, is invariant. By induction and Lemma 2 we are done in this case too.

Hence in addition to no nontrivial interalgebraicity, assume
$$
 \text{there is no infinite highly homogeneous supported region.}
 \tag{2}
$$

## 4. The chart argument without primitivity

Work with the canonical relational structure of $G$, whose tuple relations name the finite tuple orbits; its age has unlabelled growth $f_G$. In §5 we recall that $h_n\le 2^n$. Thus (1) prohibits a uniform lower bound $c^n$ for any $c>2$, even over fixed finite parameters. Indeed, naming a real tuple of length $a$ gives at most $O((n+1)^a)f_G(n+a)$ orbits on $n$-sets by the marking argument of P §2 and monotonicity of the profile. Apply this along the subsequence in (1) with index shifted down by $a$.

If the structure is stable then [Braunfeld, Theorem 3.8](https://arxiv.org/pdf/1910.04380v3#page=7) forces slower than exponential growth since the alternative is factorial. Hence it is interpretable in $(\mathbb Q;<)$ by Bodor's Theorem 10.4, giving an order coding by BBM Lemma 4.25. Otherwise the factorial bound in [Braunfeld–Laskowski, corrected Theorem 5.3](https://math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf#page=24) shows that we have monadic NIP. These are the same inputs as in P §2. As there, Simon's theorem supplies a **chart**, meaning a map $\pi:D\to V$ definable over a finite real tuple $A_0$, where $D$ is a single real orbit over $A_0$ and $V$ is an infinite ordered image. It is a dense linear order without endpoints. All cuts below are internal proper initial segments with no greatest element; points are identified with their strict lower cuts.

We list precisely which parts of P apply.

1. P §4 applies with (2) replacing its Lemma 1. In fact the only profile violations used there are a second label on every part of size $r$ in ordered compositions, for some **fixed** $r$, and stronger versions. These give a uniform base greater than two. To see this, truncate the part sizes at $R\ge r$ so $\sum_{i=1}^R 2^{-i}+2^{-r}>1$. Choose $\theta>2$ keeping the strict inequality with $2$ replaced by $\theta$. The recurrence for the word counts $w_n=\sum_{i=1}^R w_{n-i}+w_{n-r}$ for $n\ge R$ gives $w_n\ge c\theta^n$ by induction. P §4 Step 3 would give the excluded highly homogeneous supported region. Thus there are no infinite-fibre charts.
2. The construction of clean charts and the proof of Lemma 2 in P §5 apply verbatim: the growth contradictions are factorial and three dense colours; neither needs primitivity. In particular fix a clean chart over $A_0$. Every cut over $A_0 B$, for a finite tuple $B$, is over $A_0 b$ for some entry $b$ of $B$. Here “over” means fixed under the stabilizer of the parameters. For $v=\pi(x)$ the zone
$$
 Z(v)=\{b:v\text{ is over }A_0 b\}
$$
is finite by the first paragraph of P Lemma 3: each contributing orbit has a single-valued equivariant cut map to $V$, with finite fibres. We have $x\in Z(v)$ and $A_0\cap Z(v)=\varnothing$ by transitivity on $V$.

The remaining step of P Lemma 3 uses primitivity. We replace it as follows.

**Lemma 3.** Every $b\in Z(v)$ is interalgebraic with $x$. Thus $Z(v)=\{x\}$ in our reduced case.

**Proof.** Over the parameters $A_0$, the points $x,b$ are interalgebraic. Indeed $v$ is fixed over either one and the base; the fibre of $\pi$ and the zone are both finite. For $z=x$ or $b$, choose $g$ fixing the whole finite real set $C=\operatorname{acl}(z)\cap M$ pointwise and moving $(A_0\cup Z(v))\setminus C$ off itself. This uses Neumann's lemma, since no remaining point is algebraic over $C$ by transitivity of algebraicity. Denote the transported chart base and position by $A'=gA_0$ and $v'=gv$. We have
$$
 A_0\cap g Z(v)=\varnothing,\qquad Z(v)\cap gZ(v)\subset C,
$$
the former also on $C$ since the points there were fixed.

Writing $w$ for the other one of $x,b$, we have $v'$ fixed over $A' z$ and $z$ algebraic over $A_0 w$. Thus $v'$ is algebraic over $A'A_0 w$ and fixed there by linear order. By the cut statement in item 2 for the transported chart, one point among $A_0,w$ must lie in its zone $gZ(v)$. This forces $w\in gZ(v)$, hence $w\in C$. Applying the argument both ways proves the lemma. $\square$

3. P §6 now supplies a linearly ordered real chart $L$ with exactly two dense colours: the one-colour alternative would contradict (2). Every order and colour preserving automorphism there extends by the identity off $L$. The chart has precisely the cut and tuple descriptions of P §6. P §7 gives compatible matched open interval overlaps for all translates, with the same prohibition of a doubled end. Those proofs only use the chart descriptions and internal automorphisms, not primitivity.

Use just the incidence component of $L$ among the translates. The gluing argument of P §8 produces a connected Hausdorff second countable one-manifold $X$, a line or circle, containing the original real points of this component as a dense subset. In P §8 primitivity was only used to have one incidence component covering the whole domain, which we do not need. Any element of $G$ taking one real point of this component to another acts by a homeomorphism of $X$, because it must preserve the component. Consequently orbits of nonempty sets lying in this component are tested using its setwise stabilizer, **without naming any parameters**.

As in the first paragraph of P §9 we have a two-sheeted cover $Y\to X$ given by the chart colours, with one selected lift of each real point, dense upstairs. The component stabilizer acts on the cover and preserves the selection. This time the cover need not be connected.

## 5. Periodic versus antiperiodic words

We record the exact comparison used to finish. For $n\ge1$ consider binary words indexed by $\mathbb Z$ with
$$
 w(i+n)=w(i)+\epsilon \pmod 2,
 \qquad \epsilon\in\{0,1\}.
$$
Let $a_n^\epsilon$ count their classes modulo integer shifts, index reversal, and global complementation.

**Lemma 4.** $a_n^1=h_n$ and $a_n^0\ge a_n^1$.

**Proof.** Model the local order on a countable dense subset $D_*$ of $\mathbb R/2\mathbb Z$ without antipodal pairs. Project a finite subset onto $\mathbb R/\mathbb Z$ and list the projected points in increasing order on the full periodic lift to the line. At each position $t$ mark whether $t$ or $t+1$ modulo two is the selected lift. This gives an antiperiodic word. A signed tournament automorphism extends to an orientation-preserving or reversing homeomorphism commuting with the antipode, by the half-circle order argument of P §9 (reverse the target orientation in the reversing case). Hence its action preserves the word class.

Conversely every word occurs, since the two choices are dense in every open interval in the base in a local trivialization. Two subsets with equivalent words have a matching of their periodic lists, in one direction or the other, preserving the bits after choice of lifts (translate by one to complement). This matching extends across every intervening gap by back-and-forth on the two countable dense colours of projected points, repeating by periods of one. Indeed the bit convention swaps both the source and target colours at translation by one, so the repeated maps agree with the same bit rule. Completion gives a homeomorphism upstairs commuting with the antipode, carrying $D_*$ to itself and realizing the matching. This proves $a_n^1=h_n$, in particular $h_n\le2^n$.

For the inequality apply Burnside to the same finite abstract group for both actions: shifts modulo $2n$, reversal, and the independent bit flip. For a fixed shift and reversal choice the action on the first $n$ bits is a coordinate permutation with, say, $m$ cycles, possibly followed by a fixed vector of flips in the antiperiodic case. A choice of global complementation gives either zero fixed words or $2^m$, according as the net flips fail or succeed in summing to zero around each cycle. Both complement choices can succeed only if **every** cycle is even. For the periodic words one choice always succeeds and both succeed in exactly that all-even case. Thus after summing over the two complement choices every periodic fixed-point total dominates the corresponding antiperiodic one. $\square$

If $Y$ is connected then $X$ is a circle and $Y\to X$ is the standard double cover. The selected lifts are a model of the local order; the action preserves or reverses orientation and commutes with the deck involution. Thus the component alone gives at least $h_n$ orbits on $n$-sets for every $n\ge1$.

If $Y$ is disconnected then the two sheets are the two components and each maps homeomorphically onto $X$. The selection defines two dense colours globally, preserved up to a single common permutation. On a circle all periodic words are realized in cyclic order, and homeomorphisms preserve or reverse that order. On a line all words are realized in linear order, with no more identifications than for cyclic order. So the component gives at least $a_n^0\ge h_n$ orbits for every $n\ge1$.

Either case contradicts (1). The induction therefore yields the order coding for every eligible action. Applying it to $\operatorname{Aut}(M)$ proves the theorem. $\square$

## 6. Equality

**Corollary.** Outside the first-order interpretations in $(\mathbb Q;<)$, equality $u_n(M)=h_n$ for every sufficiently large $n$ holds exactly for the structures bidefinable with $(S;\mathrm{Betw})$.

**Proof.** Repeat the argument under eventual equality. The reductions in §3 are now impossible: if either quotient had an order coding we would be done by its lifting lemma, contrary to the assumption. Otherwise its closed group action, taken with its canonical relations, is also outside the interpretation class by BBM Lemma 4.25. By the theorem it contributes at least $h_n$ orbits on transversals for large $n$; an $n$-set with two points in the same block gives at least one more. (A finite quotient is always order coded.)

The growth exclusions of §4 still hold since they only used $f_G(n)\le 2^n$ along an unbounded set of indices. We obtain the same chart component and two-sheeted cover. All original points must be in that component: otherwise a mixed set meeting the component and its complement could not be mapped into one component, giving a further orbit. The disconnected cover is impossible: for even $n$, in the Burnside comparison of Lemma 4, a shift by $n/2$ without reversal gives a strictly larger periodic contribution. Its square in the antiperiodic case complements the word even if the shift is accompanied by complementation, so there are no fixed words for either choice.

Thus we are in the connected double cover case with all points in one component. Exactly the interpolation argument of P §9, using the supported colour-preserving automorphisms of the chart intervals, gives
$$
 \operatorname{Aut}(S(2))\le G\le \operatorname{Aut}^{\pm}(S(2)).
$$
The former group has profile asymptotic to $2^{n-1}/n$ and the latter to $2^{n-2}/n$, as recalled in BBM §4.3.3. Alternatively apply the count in Lemma 4 with and without reversals: the identity coordinate action with no bit flip gives the main term, while nonidentity rotations have at most $n/2$ cycles and reflections at most $n/2+1$. Thus $G$ must be the latter group. The converse follows from BBM Proposition 4.42 and Corollary 4.44. $\square$
