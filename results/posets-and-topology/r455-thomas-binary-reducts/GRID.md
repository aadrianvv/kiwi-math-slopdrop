# The dense-order core class and finite-rank NIP

Supporting manuscript: the prime calculus, palettes, core construction and named-array interfaces used in the Thomas proof have been internally reviewed. The broad GRID formulation is not a separate ranked claim here. The argument uses specific intermediate trace lemmas, not an established trace classification.

## 1. Statement

Write **BBM** for Bodirsky, Bodor and Marimon, [*Taking model-complete cores*, arXiv:2512.21278v2](https://arxiv.org/pdf/2512.21278v2). We use their relational conventions; interpretations may use a definable quotient and do not require parameters. Their [Question 6.2](https://arxiv.org/pdf/2512.21278v2#page=46) asks whether the last inclusion in Theorem 6.1 is an equality up to interdefinability. The stronger implication (3) $\Rightarrow$ (1) below is explicitly conjectured by Bodirsky–Bodor–Marimon in [Bodirsky’s Jerusalem seminar slides, 7 January 2026, p.16](https://pococop.karlin.mff.cuni.cz/Slides/2026_Bodirsky_Jerusalem.pdf#page=16). We propose an affirmative answer to both, with an intrinsic characterization.

**Theorem.** For a countably infinite $\omega$-categorical structure $M$ in a countable signature the following are equivalent.

1. $M$ is interdefinable with a model-complete core of a structure interpretable in $(\mathbb Q;<)$.
2. $M$ belongs to the class $\mathcal E$ of BBM: it is NIP and a first-order reduct of a binary finitely bounded homogeneous Ramsey structure.
3. $M$ is NIP and a first-order reduct of a homogeneous structure in a finite binary relational language.
4. $M$ is NIP, has finite thorn rank and finite order dimension on the home sort, and interprets no infinite group even with parameters.

In particular **every rosy finitely homogeneous NIP structure**, with no arity restriction on its finite language, satisfies (1). The proof of (4) $\Rightarrow$ (1) gives the model-complete core in the language of all tuple orbits. It does not give an interpretation of $M$ itself in the dense order; compare BBM Corollary 4.40.

### Structure of the proof

For (3) the ambient structure need not be NIP, and the reduct itself need not be homogeneous in a finite language. Thus pair coding in a binary NIP structure would not suffice. Instead:

* In the reduct's **own** algebraic closure lattice, each element has a bounded downset of primes. Each prime is rank one over its strict predecessors. The prime property will allow a serialization in which no next step is algebraic over the whole past.
* Every such step has finitely many order positions. In a small box there is a **bounded palette for tests of all arities at once**, provided their parameter cuts miss the box.
* We build finite arrays of candidates indexed by bounded-length words. At each step many unwanted candidates already exist and have put cuts into our intended box. We use a smaller box and the whole palette there. A finite grid of letters therefore supplies every requested nonalgebraic extension over **any selected past**, not just over a particular branch.
* Ramsey extraction now gives an array on the rational order which has both the extension property and a coherent diagram in the old structure, even on the unwanted candidates. Its real outputs, with duplicates identified, give the interpretation.

### Inputs and status

We use the following sources.

* **S**: Simon, [*NIP $\omega$-categorical structures: the rank 1 case*, v5](https://arxiv.org/pdf/1807.07102v5), in particular §§2–4, Theorem 6.5 and Lemma 7.1.
* **L**: Simon, [*Linear orders in NIP structures*, v3](https://arxiv.org/pdf/1807.07949v3), Theorem 5.13.
* **OS**: Onshuus–Simon, [*Dependent finitely homogeneous rosy structures*](https://arxiv.org/pdf/2107.02727), §§2.3, 3–5. The coordinatization, modularity and triviality mechanism below is adapted from their Theorems 3.3 and 4.1. We give the arguments we need beyond finite homogeneity, rather than assuming those theorems for arbitrary reducts.
* **[T]**: [*Trace coding binary homogeneous NIP structures by one dense order*](TRACE-LEMMAS.md), a **proposed proof dependency**, not established literature. We use the stable-profile argument of §2, density observation and cut lemma of §3, coordinate lemma of §4, and arguments of §§5 and 7. We specify how their hypotheses enter below and include the relevant intermediate arguments in the appendix. We do not use the final binary trace theorem, nor need a core theorem for binary NIP structures as a separate input.

## 2. Necessary conditions

(1) $\Rightarrow$ (2) is BBM Theorem 6.1, and (2) $\Rightarrow$ (3) is immediate. Suppose (3) with ambient structure $B$. By S Lemma 7.1, $B$ has finite rank. The rank of a real definable set cannot go up in the reduct: use S Definition 2.2 and Proposition 2.3, since any witnessing uniformly definable family with infinitely many distinct members and a fixed weak inconsistency bound is still such a family in $B$, and induct on the finite rank lower bound. We use the identification with thorn rank in S §2.4. [Macpherson's theorem](https://doi.org/10.2307/2275477) rules out infinite interpretable groups in $B$, hence in $M$. For parameters one may name finite real tuples, preserving finite homogeneity by adding their incidences and singleton predicates.

For order dimension use independent threshold rows as in S Definition 2.16. If the home sort has order dimension at least $n$, L Theorem 5.13 supplies $n$ linear quasi-orders, over a finite parameter tuple, on a subset of that sort, simultaneously realizing every finite pattern of $n$ linear orders. Lift parameters to real representatives. This universality persists on a single $B$-type over them: color by these finitely many types and apply the finite product Ramsey argument of [T] §2. Namely, order a large finite grid in $n$ ways, prioritizing the respective coordinates, and take a monochromatic subgrid large enough to realize every prescribed small pattern by using distinct coordinates. Take a recurring color. Thus on one $B$-type pairs must exhibit at least $2^n$ types over the parameters. Binary quantifier elimination bounds this number independently of the parameters, since only the cross-atoms of the two elements remain. This proves (4).

For the further assertion concerning rosy finitely homogeneous NIP structures, use OS Proposition 3.2 for finite rank, and Macpherson again. Order dimension is finite by quantifier elimination: with arities bounded by $d$, over $N$ real parameters each atomic template has $O((1+N)^d)$ instances, and each has polynomial shatter function by NIP. There are only finitely many templates, so the number of types of a singleton is bounded by a fixed polynomial. An array of $k$ threshold rows of length $N$ in fixed formulas uses $O_k(N)$ real parameters and gives at least $N^k$ types. Thus $k$ is bounded.

From now on assume only (4).

## 3. Rank-one tools

Work in imaginaries and write $\operatorname{acl}$ for algebraic closure there. All bases in the proof may be taken finite. We work in the countable model, passing to elementary extensions for types when convenient. In fixed finite lists of sorts there are only finitely many tuple orbits even over finite bases; invariant relations in these formats are definable. In particular the algebraic elements of a fixed sort over a fixed tuple format are uniformly finite. Use $r$ for finite rank as in S §2.4, with rank zero equivalent to algebraicity, additivity
$$
r(a b/C)=r(a/C b)+r(b/C)
$$
and $a\perp_C b$ meaning $r(a/Cb)=r(a/C)$. We use extension, transitivity and the intersection property (S Proposition 2.4 and Lemmas 2.5–2.8). All fixed tuples of imaginary sorts have finite rank and finite order dimension, lifting to real representatives and using subadditivity (S Fact 2.17).

Here are two tools over a finite base $C$. Neither uses modularity.

**Ordered tools.** With these rank and order-dimension bounds, [T] §3's density observation and cut lemma, and §4's coordinate lemma, apply verbatim. Here are their precise uses.

* For finitely many specified pair orbits $(u,y)$ over $C$ with $r(y/Cu)=1$, let $n$ be the order dimension of the orbit of $y$ over $Cu$. For each orbit with $n>0$ we have a choice of decoration by $n$ positions $z_j$ in orders $W_{i_j}$, where
$$
i_j\in\operatorname{acl}(Cu),\qquad
z_j\in\operatorname{acl}(Cuy)\setminus\operatorname{acl}(Cu).
$$
We may use a single orbit of decorations covering the pair orbit. Use one common family of orders for all the specified orbits: in [T] §4 take the tagged union of the finitely many input families before S Theorem 6.5. The indices are ranked, and L Theorem 5.13 is applied to the object sort given by the rank-one orbit, as explained in [T] §2. The linear quotients used as inputs have finite fibres by rank one. No finite arity of relations is required.
* The resulting orders are minimal lines or circles over their indices and $C$, with distinct members independent or in definable order-reversing bijection. Identify reverse partners when comparing positions, as in [T] §2; the partners are interalgebraic over $C$, and the identification canonical over the indices and $C$. In each order the decoration's positions are distinct after this convention. By positions we allow actual definable cuts in the sense of S, including points; no external cuts are needed.
* Over a finite tuple $P$ containing $C$ and the relevant indices, the cuts of each order algebraic over $P$ are finite, uniformly for fixed formats, and can be treated as imaginaries in finitely many sorts ([T] §3). For any tuple of distinct positions per order, all nonalgebraic over $P$, the realizations of its type over $P$ are dense throughout the arrangement specified by their order pattern and these algebraic cuts. Use cyclic order on an unsplit circle and open pieces after splitting at any cuts. This is [T]'s density observation, using S Corollaries 3.14 and 4.14. In particular $s$ such positions give order dimension at least $s$ over $P$ by independent tests in separated intervals.
* If $u\perp_C v$, $i\in\operatorname{acl}(Cu)$ and a cut $d$ in $W_i$ belongs to $\operatorname{acl}(Cuv)\setminus\operatorname{acl}(Cu)$, then
$$
i\in\operatorname{acl}(C),\qquad d\in\operatorname{acl}(Cv).
\tag{3.1}
$$
This is [T]'s cut lemma: independent replication of $u$ over $Cv$ would otherwise contradict the fixed order-dimension bound on $v$. It also works with this family over an enlarged base, splitting over the additional parameters. The **joint-cut** consequence of [T] is not being assumed at this point.

**Zero-dimensional tools.** Let $Y$ be an orbit of rank one over a finite tuple $P$, with order dimension zero. There is a finite $P$-definable equivalence on $Y$ (meaning finitely many classes) whose individual classes are strongly minimal.

Indeed, every formula testing an element of $Y$ against a parameter tuple is stable on this domain, since a half-graph would give a threshold row. For any fixed finite family of such tests, S Fact 2.9 and [T] §2 give finitely many Boolean cells modulo finite sets. To recall why, infinite cells on any finite sample have rank-one realizations over that sample; they can be extended without rank loss to all the parameters in the model. Stable independent profiles are finite in number. The partition modulo finite sets can be taken to be an actual equivalence over $P$ by [T] §7: for each atom its stabilizer modulo finite differences has finite index, and a definable representative has uniformly bounded symmetric differences from its translates under this stabilizer. The circumcenter argument there yields an invariant representative differing only finitely; uniqueness follows since a finite-index subgroup has no finite orbit on the infinite transitive $Y$. The resulting partition is equivariant. Every test agrees with a union of classes except on a finite set. Intersect these equivalences for **all** tests: there are only finitely many invariant binary relations on $Y$, so this is a finite refinement. It gives the assertion, also for tests with parameters, by $\omega$-categoricity.

Name the class of a given point, an algebraic parameter over $P$. In that strongly minimal class identify interalgebraic points over the enlarged base. This is a definable equivalence with finite classes (transitivity on the class gives nonalgebraicity, and rank is one). The quotient is strongly minimal and primitive: a finite nontrivial equivalence class would give interalgebraicity of distinct points, and an infinite proper class would contradict transitivity and strong minimality. By the strictly minimal trichotomy of Cherlin–Harrington–Lachlan, as recalled in OS §2.3 after Fact 2.23, it is an **indiscernible set**, since the affine and projective alternatives interpret infinite groups with parameters. This application uses the full induced structure over the named base.

We will use the following elementary localization observation. In an indiscernible rank-one set $X$ over its base, distinct elements outside the closure of a finite tuple $t$ including that base are jointly independent over $t$. Otherwise take distinct such elements, one algebraic over $t$ with the others. There is a formula, with $t$ as parameter, of bounded finite degree in the last variable holding of the tuple. Take arbitrarily many pairwise disjoint copies over $t$, by moving the tuple's nonalgebraic entries off finite sets (Neumann's lemma). For each copy choose a fresh alternative last entry making the formula false. Indiscernibility permutes arbitrary subsets of the chosen last entries with their alternatives while fixing all first entries. Transporting $t$ gives IP. This proves the observation.

## 4. Projection and closure

**Projection lemma.** Suppose
$$
u\perp_C v,\qquad y\in\operatorname{acl}(Cuv),\qquad r(y/Cu)=1.
$$
Then there is a tuple
$$
m\in\operatorname{acl}(Cuy)\cap\operatorname{acl}(Cv)
\quad\text{with}\quad r(m/C)=r(m/Cu)=1.
\tag{4.1}
$$

If the orbit of $y$ over $Cu$ has positive order dimension, take a position from §3 and use (3.1). Its rank over $Cu$ is one, and independence makes its rank over $C$ the same.

For the remaining case we detail the normalization of indiscernible sets, in the spirit of OS Fact 2.30. By §3 we have an indiscernible set $X_d$ with base $d$ consisting of $u$ and possibly further parameters algebraic over $Cu$, with $C$ named throughout. We have $x\in X_d$ interalgebraic with $y$ over $Cd$. Let $X_e$ vary with all conjugate bases $e$.

Call charts $X_d,X_e$ linked if over some finite tuple containing both bases there are interalgebraic points of the two charts nonalgebraic over that tuple. Over these parameters there is then a bijection between the generic parts (the points outside the parameter closure): generics form a single orbit by strong minimality; uniqueness in either direction follows by the localization observation. The bijection persists on still generic points after adjoining parameters. Linkage is a definable equivalence by composition on generics and invariance.

For linked charts there is a canonical transition already on points generic over $Cde$. Given such a point, choose witnessing parameters independently of it over $Cde$. The resulting image is independent of this choice: take third witnessing parameters independent of the point and both choices over $Cde$. The point stays generic over the third and either choice together, so use uniqueness on that pair of witnesses. This proves definability over $Cde$ and gives an inverse in the same way. Transitions compose on points generic over the chart bases involved, by choosing witnesses and keeping the point generic.

Let $i$ be the linkage class of $d$. For two pairs $(d,x),(e,z)$ in this class compare their images in a chart $X_f$ with $f$ chosen independently of $dexz$ over $Ci$, in the orbit of $d$ over $Ci$. Both transitions are defined since the respective points stay generic over $Cdf$ and $Cef$. Equality of the images is independent of the fresh choice: use a third chart independent of everything so far over $Ci$ and compose, noting for instance that $x$ stays generic over $Cd$ and the first and third chart bases. This defines an equivalence on pairs, transitivity following by a common fresh choice. The relation is definable by invariance; it is injective on each chart in the sense that no two distinct points there are identified. Let $m$ be the class of $(d,x)$, so $r(m/Cu)=1$.

To see $m\in\operatorname{acl}(Cv)$, take arbitrarily many copies $(d_j,x_j,m_j)$ of $(d,x,m)$ over $Cv$ with the $d_j$ successively independent over $Cv$. The bases are jointly independent of $v$ over $C$, and $x_j\in\operatorname{acl}(Cd_jv)$ stays generic over $C\bar d$ by independence. If $m$ were not algebraic over $Cv$, the $m_j$ would all be different, by the independent intersections over $Cv$. For each linkage class occurring among the $d_j$, choose a common fresh chart, independently over its index and $C$ from all data and previously chosen fresh charts. The $x_j$ stay generic over all bases together, since the indices are already in the old bases' closure. Transfer them to these fresh charts. Within each chart the images are distinct by the comparison defining $m_j$, and jointly independent over all bases by localization. They are jointly independent even across charts: in a first dependence adjoin previously chosen points of the **same** chart first, then the others one by one. A drop to rank zero when adjoining a point of a different chart gives interalgebraic generics over the preceding data, contradicting nonlinkage. Yet all images are algebraic over the bases together with $v$, contradicting the fixed rank bound on $v$. This proves the assertion and independence gives $r(m/C)=1$, proving (4.1).

### Rank chains and modularity

Every tuple $a$ of positive rank $h$ over $C$ has a coordinate in $\operatorname{acl}(Ca)$ of rank one over $C$. For $h=1$ take $a$. Otherwise apply S Definition 2.1 to its orbit over $C$. With parameters $u$ there is a definable finite-to-one map $\pi:D_1\to\operatorname{orb}(a/C)$ and a definable map $f:D_1\to D_2$ onto an infinite set with fibres of rank at least $h-1$. Choose $y\in D_2$ nonalgebraic over $Cu$, and $w\in f^{-1}(y)$ of rank at least $h-1$ over $Cuy$. Then
$$
h\ge r(\pi(w)/Cu)=r(w/Cu)=r(y/Cu)+r(w/Cuy)\ge h.
$$
Transport to $\pi(w)=a$. Now $u\perp_C a$, $r(y/Cu)=1$ and $y\in\operatorname{acl}(Cua)$. Apply the projection lemma. Repeat over coordinates already found to obtain a chain generating $\operatorname{acl}(Ca)$ over $C$ with rank-one steps.

Each closed subset of a finite tuple's closure is finitely generated, by taking a finite subtuple of maximal rank. For $a,b$ let $D$ generate $\operatorname{acl}(a)\cap\operatorname{acl}(b)$. Then
$$
a\perp_D b .
\tag{4.2}
$$
Otherwise, in a rank-one chain generating $a$ over $D$, take the first step $y$ which is algebraic over its predecessors $u$ together with $D b$. We have $u\perp_D b$. Projection gives a nonalgebraic coordinate over $D$ in both closures, a contradiction.

### Atoms and primes

For all finite tuples one has
$$
r(y/C)=1,\quad y\in\operatorname{acl}(Cab)
\quad\Longrightarrow\quad
y\in\operatorname{acl}(Ca)\cup\operatorname{acl}(Cb).
\tag{4.3}
$$
Suppose not, and use (4.2) over a generator $D$ of the intersection of the two closures, including $C$. In positive order dimension take a §3 coordinate over $C$, interalgebraic with $y$ over $C$ and lying in an order with index algebraic over $C$. This contradicts (3.1) over $D$. In dimension zero replace $y$ by its interalgebraic image $x$ in one indiscernible set over $C$ and algebraic parameters there, including those parameters in $D$. Replicate $a$ independently over $Db$ carrying $x$ along. The images are distinct, as they are nonalgebraic over $Db$, and remain nonalgebraic over $D$ and all copies of $a$, by independence. By localization they are independent there, impossible since adjoining $b$ makes them algebraic.

Consequently each interval below a finite tuple's closure is a finite distributive lattice under intersection and join (closure of the union). In detail, (4.2) gives the rank identity
$$
r(U)+r(V)=r(U\cap V)+r(U\vee V)
$$
using finite generators. This implies modularity: for $U\subseteq W$ the two sides of the modular law are nested and have equal rank by the identity. Atoms above any lower endpoint have rank increment one by the chain argument. By (4.3) their distinct generators are independent over it, so the number of atoms is at most the interval's rank difference. Induction on this difference proves finiteness by covering all elements above the bottom by the intervals above these atoms. If the modular lattice were not distributive it would contain a diamond with bottom $D$ and three incomparable elements $U,V,W$ having pairwise meet $D$ and pairwise join the top. Even if the diamond is not a covering one, take a rank-one step over $D$ in $U$. It lies below $V\vee W$, contradicting (4.3). This uses the usual diamond criterion for modular lattices.

Call a nonbottom finitely generated closure $P$ a prime if it is join-irreducible. This condition depends only on the interval below $P$, and distributivity gives
$$
P\subseteq U\vee V\ \Longrightarrow\ P\subseteq U\ \text{or}\ P\subseteq V
\tag{4.4}
$$
by working below the common join. Every finitely generated closure is generated by its primes. For a prime $P$ the join $P^-$ of its strictly smaller primes is the unique immediate predecessor, of rank $r(P)-1$.

We need only the primes below closures of individual real elements. There is a uniform finite bound on their number, and a fixed finite list of formats for their generating tuples $c_P$: choose generators in the finitely many intervals for representatives of the singleton orbits, and transport. Choose **one** such tuple for each prime in the countable model, regardless of repetitions of the prime below different elements. Each real element is algebraic over a bounded number of these tuples. We have a finite list of **formats**
$$
(u,c),
\qquad c=c_P,\qquad
u=(c_Q:Q\text{ prime},\ Q\subsetneq P)
\tag{4.5}
$$
where we specify tuple sorts, an enumeration of the lower primes and the full orbit of the resulting tuple. There are finitely many by oligomorphicity. In each format $r(c/u)=1$. The ranks of the lower primes are strictly smaller. When a generator $c_P$ is requested after finitely many others including its strict predecessors and none above or equal to $P$, it is nonalgebraic over them by (4.4).

## 5. Order positions and finite palettes

Apply §3 simultaneously to all positive order dimensions of (4.5) over the empty base. Use one common glued family of orders $W_i$. Fix once and for all representatives of reverse pairs, transporting positions accordingly. Write $F(b)$ for the set of all **proper positions** of this family in $\operatorname{acl}(b)$: pairs $(i,d)$ consisting of an index and a cut, both algebraic over $b$, with $d\notin\operatorname{acl}(i)$. We use one representative modulo reversal. The set is finite and uniformly bounded on each fixed tuple format, by the cut finiteness of §3 and the fixed index sorts. Cuts algebraic over the index alone will instead be called anchors.

The following two rules matter:
$$
\begin{split}
d\in\operatorname{acl}(i b)\setminus\operatorname{acl}(i)
\text{ in }W_i&\ \Longrightarrow\ i\in\operatorname{acl}(b),\\
F(ab)&=F(a)\cup F(b).
\end{split}
\tag{5.1}
$$
For the first rule apply (3.1) to $i,b$ over a generator of the intersection of their closures, using (4.2). For the second, any cut algebraic over $i a b$ is algebraic over $i a$ or $i b$: use (4.2) over the intersection of those closures, then (3.1) in that fixed order. Apply the first rule on the contributing side for a proper position.

For $(u,c)$ of format (4.5), all the new positions
$$
F(uc)\setminus F(u)
\tag{5.2}
$$
have index algebraic over $u$. Otherwise, since $r(c/u)=1$, we would have $\operatorname{acl}(ui)=\operatorname{acl}(uc)$ for the offending index, contradicting the first rule of (5.1). Moreover (5.2) consists **exactly** of the $n$ positions of §3, where $n$ is the order dimension of the orbit of $c$ over $u$. Each such position is new. Any additional one, together with them, would give order dimension at least $n+1$ by §3 after naming the indices and algebraic cuts over $u$ on the relevant orders. All positions are algebraic over $uc$, so this contradicts the bound $n$ by subadditivity. This also treats $n=0$.

For positive $n$, fix an orbit of decorations from §3. Given $u$, include as base data the coordinate indices, with any reverse partners needed, and the algebraic cuts over $u$ in those orders, enumerated. These choices are algebraic over $u$, uniformly bounded in number. Use one decorated type over the augmented base $P$ at a time, allowing all the possibilities from our orbit. The positions $\bar z$ are dense throughout their prescribed arrangement, and their order dimension together with $c$ over $P$ is at most $n$.

A **box** consists of separated open intervals, one per position, with actual point endpoints, closures inside the prescribed pieces and strict separation also of closures in each order. On a circle take small open arcs in the given arrangement. Use only boxes inside the arrangement; every nonempty open chamber in it admits such a box.

**Palette lemma.** On the decorated realizations $(c,\bar z)$ in a box there is an equivalence relation with uniformly boundedly many classes, each projecting densely throughout the box, such that members of a class have the same full type over $P b$ whenever the finite tuple $b$ satisfies
$$
\text{no cut algebraic over }P b\text{ lies in any of the corresponding open intervals.}
\tag{5.3}
$$
The bound does not depend on the length or sorts of $b$.

**Proof.** Equate two realizations if they give the same answers to all tests with all such $b$. Fix first a test formula, hence a parameter format. The class of allowed parameters is definable over the base and endpoints, by oligomorphicity. For any finite list of allowed parameters, all realizable patterns of test answers in the box are dense throughout it. Indeed the fixed-order consequence used in (5.1), iterated over $P$, says that even the combined parameter tuple introduces no cut inside the intervals. Apply §3 to the realizing decorated type over the base and parameters, **not** the endpoints. The density conclusion for the positions of that type also brings along $c$ by transport.

As in [T] §5, the formula restricted to the box and allowed parameters is stable. Otherwise a half-graph supplies one threshold row, while density permits $n$ additional independent rows on the ordered positions inside the box. This violates the order-dimension bound over $P$, since extra endpoints can be used as parameters of the tests. By S Fact 2.9 and the stable-profile argument of [T] §2, the Boolean algebra of instances on this rank-at-most-one domain is finite modulo finite sets. Nonempty finite-sample cells are infinite by density, so there are only finitely many profiles. Each equivalence by a single test formula is invariant over $P$ and the endpoints. There are only finitely many invariant binary relations on this fixed tuple domain. Thus intersecting over all formulas and parameter formats is still a finite intersection of finite-index equivalences. A finite sample of allowed parameters distinguishes all the classes of the intersection, proving their density by the same argument with the finitely many tests together. The bound is uniform by the finitely many base and endpoint orbits. $\square$

In the case $n=0$ we use the finite partition of §3 over $u$. Its classes are infinite and two elements of the same class nonalgebraic over $ub$ have the same type over $ub$. Indeed the class is strongly minimal and its label algebraic over $u$. We call these the zero-dimensional palette.

## 6. Finite systems of words

Fix a finite linearly ordered alphabet $I$. Only its linear order matters. A word is a tagged tuple of letters, with repetitions allowed. We will use a finite list of word shapes of uniformly bounded length, independent of $I$. Some slots may be empty. Each occupied slot carries a tuple $c$ of old imaginaries in the countable model. The word shapes are as follows.

* A proposal specifies a format (4.5) and refers to one earlier slot for each lower generator of $u$, of the correct lower rank and tuple format. Each reference is the **whole word** for that slot, not a pointer into an unbounded list. There are no references for a bottom step.
* It also contains one scalar letter per position ($n$ letters), and a time letter strictly later than the times of its references. The proposal has a fixed finite number of copy slots, distinguished by finite tags. The bound covers every choice of algebraic base and decorated type just described, and every palette class for each choice, or the zero-dimensional palette. Empty slots pad unused possibilities.
* These are finite recursive word shapes: rank strictly drops in a reference, and the branching, ranks, numbers of letters and finite tags are bounded. All equality and order patterns of the letters consistent with the time requirement may be considered. In particular we do not require a global order on the tags to be respected under restriction to subalphabets.

Process all proposals by increasing time, breaking ties arbitrarily. If a referenced slot is empty or the references realize the wrong $u$-type, leave the proposal empty. Otherwise we fill slots as follows.

### Scalar bookkeeping

On each actual order, split at its anchors if any. For a line take the resulting gaps, allowing end gaps. For a circle with anchors use the gaps between cyclically consecutive anchors, and with none use the unsplit circle. Choices of orientation, gap enumeration and reverse identifications can be fixed on the whole countable model. In each gap maintain a list of the proper positions of all generators so far, each labeled by a scalar letter. Their order agrees with increasing scalar order, breaking ties; on an unsplit circle use this order cyclically. Ties are harmless: new positions may be inserted after the previously listed positions of the same letter, and simultaneous ties may be broken arbitrarily, consistently within the proposal. No comparison between unrelated gaps is needed.

The invariant is that **all** proper positions algebraic over the entire earlier tuple are already listed. Initially there are none. At a new slot all positions over $u$ are already listed by (5.1), since the tuple $u$ consists of actual earlier generators. The only possible additions are the $n$ fresh positions in (5.2); by (5.1) there are no additional positions from combining this slot with any previous ones. Indices of new positions are algebraic over $u$ and their anchor data are fixed by the actual orders.

For $n>0$ run through the boundedly many possible decorated types and bases above this $u$, with the scalar letters assigned to the indexed positions. Each position has a prescribed gap, or uses an unsplit circle. Insert the proposed letters into the current lists provisionally, each in its appropriate gap. If the resulting arrangement relative to $P$ is wrong, skip this variant. Otherwise choose a small box fitting the provisional insertions, avoiding all listed positions. This is possible by density of the orders, using open arcs also in the wrap-around gap of an unsplit circle. We are comparing finitely many actual positions, not attempting to realize a prescribed external cut. Algebraic cuts over $u$ in the relevant orders are either anchors or listed. The box is within the prescribed arrangement, and every class of its palette projects densely in it.

Fill one slot per class, choosing the positions inside smaller subboxes so that the several copies obey the provisional ordering: for each new position make as many consecutive subintervals in its interval as there are copies, and take the copies in a fixed order. All copies use the same assigned letters, with that refinement for ties. This makes the insertions simultaneous and distinct. Enter them in the lists. Process further variants in turn with the updated lists. Each filled generator is nonalgebraic over its predecessors in this construction: a fresh position is not among the earlier algebraic cuts there.

For $n=0$ fill a slot from each infinite class, choosing outside the closure of all earlier generators. This is possible by oligomorphicity in the fixed sorts. No positions are added.

### The finite-grid extension property

Consider any finite selection of earlier occupied slots **closed under references**, carrying a tuple $b$ of generators, and a new format with designated references among the selection giving $u$ of the right type. Require that the scalar letters of the selected slots (their own top-level position letters) are all distinct. Let $t$ be a time after all selected times. Let $J$ be a finite pool of letters disjoint from the selected scalar letters, containing at least $n$ letters in every gap of those scalar letters in $I$, including the two end gaps, or at least $n$ letters if there were none.

**Grid lemma.** Every type over $b$ of a generator $c$ of the requested format over $u$ with $c\notin\operatorname{acl}(b)$ occurs in some filled slot at time $t$ with these references and pairwise distinct scalar letters from $J$.

**Proof.** In dimension zero this is the zero-dimensional palette, since all filled slots of this kind are nonalgebraic over $b$. Otherwise take a realization of the requested type and decorate it. None of its fresh positions can be algebraic over $b$, since it is interalgebraic with each over $u$ by rank one. In the corresponding orders all cuts algebraic over $P b$ are anchors or carried by the selected generators or their predecessors. More precisely they are proper positions in $F(b)$ if not anchors. By (5.1) each comes from a selected generator, but it might have been inserted by a **referenced ancestor** of that generator. This explains both the reference-closure and the distinct-letter requirement on the whole selection.

The requested positions have a prescribed arrangement relative to these selected entries and anchors. Choose distinct scalar letters from $J$ to give exactly this arrangement. Indeed within each gap of each order the selected entries are sorted by their letters; outgoing requirements are insertions in these lists. An unsplit circle uses cyclic sorting, so a wrap-around insertion can be made at an end, and with no selected entries one uses any linear representative of the cyclic order. For different lists the letters can be chosen independently with no reuse: at most $n$ letters in total are required and there are at least that many available in every gap of the combined selected letters.

The corresponding proposal tried this variant: intervening **unselected** entries, including ties, never change the required comparisons to the selected ones. In particular it was not skipped, since the constraints over $P$ use only anchors and selected entries. Its small box may be much narrower than the original region. But by §3 the desired decorated type over $P b$ meets this very box. Since (5.3) holds for $b$, a slot from the class it meets has the required type. This proves the assertion for reference-closed selections. $\square$

## 7. Extraction, outputs and the core

Add **output words** to each finite system. They specify a bounded tuple of occupied generator slots and one finite tag enumerating the real elements of their joint algebraic closure in $M$. The bound on the number of generators need only be the maximum number of primes below a real singleton closure (§4). Include the empty tuple of generators. The bound on the number of real outputs per tuple exists by oligomorphicity. Use arbitrary enumerations, padding by empty slots, and leave outputs for unoccupied arguments empty. Each output word again has bounded length. They play no role in the earlier construction.

### Canonical extraction

We extract a countable system over $(\mathbb Q;<)$ whose occupied word tuples have full old types depending just on word shapes and the joint equality and order pattern of letters. Here is the precise compactness argument. On every $k$-element subalphabet of a finite system, record

* occupancy of **all** words on those letters, both generator and output slots;
* the full joint old type of all their contents, using the increasing identification with $[k]$ and a fixed enumeration there.

There are finitely many colors for fixed $k$: only finitely many words are involved, in fixed finite lists of sorts. For each $l$ take the original alphabet large enough that ordinary finite Ramsey, iterated, yields an $l$-element subalphabet homogeneous simultaneously for all $k\le l$. Restrict the array, **without rerunning** the construction on that subalphabet. Pass to a subsequence as $l$ grows on which the color for each fixed $k$ eventually stabilizes. The colors are compatible under all increasing injections. They prescribe a coherent diagram on the rational alphabet. Its countably many contents can be realized together in $M^{\rm eq}$: every finite diagram is realized there, and successive finite tuple types can be matched over previous realizations by $\omega$-categoricity and homogeneity for complete types.

In the resulting array, output words still enumerate **all** real elements algebraic over the indicated tuple. This condition is determined by the joint type of the tuple and all its output slots: any realization of that type in the countable model is an automorphic image of any other.

The grid lemma survives unchanged for any finite reference-closed selection, a later rational time and any prescribed finite rational pool as there. Indeed take the finite set of letters in the selection, time and pool. The color specifies the selection's complete type, the occupancy of **all** possible witness words using those references, time and pool, and their joint types over the selection. Every requested nonalgebraic type can be transported with the selection, since any two matching tuples are automorphic in the old structure. In the original finite array the chosen pool already meets the gap requirement; it need not exhaust the letters in the gaps. Thus the finite color guarantees the conclusion. This transfer is why the statement used a finite pool rather than unspecified arbitrarily small boxes.

### An elementary copy among the outputs

Enumerate the primes below real singleton closures of $M$ with all predecessors before their successors. This is possible because each downset is finite: enumerate the real elements and append unseen primes in their downsets in compatible order. Take the chosen tuples $c_P$ from §4 in that order. Select generator slots in the extracted array, preserving the full old type of the tuple selected so far.

At each step the generators of all strict predecessors are present, and will be the references. The desired type over the earlier tuple is nonalgebraic by (4.4). Choose a later time and finitely many fresh rational letters as in the grid lemma, using density and no endpoints. We get a slot of the desired type. The selection remains closed under references, with distinct scalar letters across all selected positions. This proves the induction.

The resulting partial elementary map on generators extends to a partial elementary map on their entire algebraic closure, for instance by extending to an automorphism in a sufficiently saturated homogeneous elementary extension. On real points of $M$ its values belong to the output set: each such point is algebraic over at most the specified number of generators; all the images of these algebraic possibilities over their targets are already enumerated among the outputs. Here a finite definable set over the countable elementary model has no further elements in an extension.

### Interpretation

Let $M^+$ be the structure with a predicate for each tuple orbit of $M$. It is interdefinable with $M$ and is a model-complete core: homomorphisms preserve the full orbit of each finite tuple, hence all formulas, including inequalities. Let $D$ be the induced substructure of $M^+$ on the **whole set of real outputs** of the array. We have embeddings
$$
M^+\longrightarrow D\longrightarrow M^+,
$$
by the preceding construction and inclusion. We are not asserting that the induced structure on arbitrary outputs is elementary. The embeddings suffice for homomorphic equivalence.

Finally, $D$ is interpretable in $(\mathbb Q;<)$ in the sense of BBM Definition 2.10. The domain of occupied output words, equality of their real values, and every orbit predicate pulled back to words are given by finite unions of order and equality patterns, for each relation separately. Word lengths are bounded and the shapes come from a fixed finite list: use a common tuple length with padding and a few extra coordinates realizing distinct equality patterns for the finite tags, ignoring those extra coordinates in the value map. This yields a parameter-free interpretation, identifying all duplicates. Thus $M^+$ is a model-complete core of $D$, as desired. $\square$

## Appendix. Interfaces used from the trace argument

The references **S**, **L** and **[T]** are pinned in §1. Below are the intermediate arguments from [T] needed here. Key locations are S §2.4 (rank), [§2.5 Fact 2.9](https://arxiv.org/pdf/1807.07102v5#page=14) (stable profiles), §2.6 (order dimension), §§3–4, especially [Corollary 4.14 and its proof](https://arxiv.org/pdf/1807.07102v5#page=41) (sectors), [§6.2 Theorem 6.5](https://arxiv.org/pdf/1807.07102v5#page=59) (gluing), and [L §5 Theorem 5.13](https://arxiv.org/pdf/1807.07949v3#page=16) (linear quasi-orders).

**Orders with extra parameters.** For a family given by S Theorem 6.5 use one orientation modulo reversal. A partner is unique since two partners would be intertwined increasingly. The definable identification is unique by minimality: a nonidentity increasing self-map would give intertwined disjoint subintervals or a nontrivial circular self-intertwining; an order cannot be intertwined with itself decreasingly either, by the disjoint-interval lemmas. Hence partners are interalgebraic over the family base, and identifications canonical over the indices. The order-preserving injections of S Theorem 6.5 are the definable ones from its construction (see the [conclusion on pp.68–69](https://arxiv.org/pdf/1807.07102v5#page=68)).

Let $P$ be finite and contain all indices in a comparison. Cuts mean actual definable cuts, including points. On a line the cuts algebraic over $P$ are definable over it by order, so there are finitely many, by oligomorphicity on the underlying points and the coding by initial segments. On a circle name one algebraic cut if present and linearize. For fixed formats this is uniform: take the finitely many base orbits and choose the finite lists of cut representatives, coded by imaginaries, over each. Name the algebraic cuts, not changing $\operatorname{acl}(P)$.

Split at these cuts. The open pieces are weakly transitive over the augmented base by the one-order case of S Corollary 4.14 (Corollary 3.14 and Proposition 4.5): there are no further boundaries inside such a piece. They inherit topological rank one, and an unsplit circle remains minimal. Independence is preserved on pieces: see S Definition 3.17, which quantifies over **larger** parameter sets, Definition 4.7, and Lemmas 3.18, 4.6 and 4.8 for distinct pieces of the same order. Apply S Theorem 4.11 directly to the independent split minimal pieces (the setup of Corollary 4.14), not to the unsplit orders over $P$. This gives complete-type density in the specified arrangement, with no claim that a union of arrangements is a single product. Any further interior boundary algebraic over the augmented base would already give an algebraic cut over $P$ in the original order. A tuple of points distinct per order, outside all algebraic cuts, has its type dense throughout the indicated arrangement: the sectors of S Definitions 4.12–4.13 and the linear analogue have no additional boundary there. For positions which are cuts choose disjoint open brackets by actual points, avoiding the base cuts and in the given arrangement. Move the tuple of **bracketing points** to any required subintervals by the point version and carry the original positions along by automorphism. This gives density also for cuts.

**Projection.** If $f\perp_C y$, $i\in\operatorname{acl}(Cf)$, and the position $d$ in $W_i$ lies in $\operatorname{acl}(Cfy)\setminus\operatorname{acl}(Cf)$, take copies $(f_j,i_j,d_j)$ over $Cy$ with the $f_j$ successively independent over $Cy$. They are jointly independent from $y$ over $C$. Hence each $d_j$ stays nonalgebraic over $P=C\bar f\bar i$: use $y\perp_{Cf_j}\bar f$ and S Lemma 2.8. If $i\notin\operatorname{acl}(C)$, the orders are distinct even modulo reversal by independent intersections, hence independent. If $i\in\operatorname{acl}(C)$, fix $i$ in the replication; then the positions are distinct unless $d\in\operatorname{acl}(Cy)$. Either failure yields arbitrarily many independent threshold rows over $P$ by density, using disjoint small intervals in each order. This contradicts the fixed bound on $\operatorname{opD}(y)$ by S Fact 2.17, since $\bar d\subseteq\operatorname{acl}(P y)$. The same argument works when $C$ extends the original family base.

For the coordinate construction apply L Theorem 5.13 to the rank-one orbit as object sort, with ambient parameters allowed. Restrict to a transitive subdomain retaining the finite order patterns by the product argument of the main text, §2. The quotient lines have finite fibres by rank, and are minimal: transitivity gives density (otherwise a successor yields unbounded distance types), and rank one rules out infinitely many infinite convex classes. Glue the tagged conjugate families as above. With all parameters including the target indices and injection parameters named in $f$ in addition to the lower base $C$, choose $y$ nonalgebraic with no coincident image positions, identifying reverse partners. Indeed if $n\ge2$, in $n$ independent random linear orders on $N$ labels the probability that some pair agrees up to reversal and cyclic shift on some $s$ labels is at most
$$
\binom n2\binom Ns\frac{2s}{s!}=o(1),
\qquad s=\left\lceil N\big/(2\binom n2)\right\rceil.
$$
Realize an avoiding pattern. For each pair the set of coincidences has size $<s$, leaving unboundedly many choices; $n=1$ is immediate. Now $y\perp_C f$ by rank one, and each position is nonalgebraic over $Cf$ by finite fibres. Projection gives indices algebraic over $C$, positions algebraic over $Cy$.

**Joint cuts.** Only after modularity is proved in §4, take $D$ generating $\operatorname{acl}(i)\cap\operatorname{acl}(b)$. Then $i\perp_D b$. For $d$ in $W_i$ algebraic over $ib$ but not over $i$, projection over $D$ gives $i\in\operatorname{acl}(D)\subseteq\operatorname{acl}(b)$. For $d$ algebraic over $iab$, instead let $D$ generate $\operatorname{acl}(ia)\cap\operatorname{acl}(ib)$, including $i$. If $d$ is not algebraic over $ia$, projection for $a\perp_D b$ yields $d\in\operatorname{acl}(Db)\subseteq\operatorname{acl}(ib)$. For an arbitrary common base $P$ containing $i$, put $P$ on both sides and iterate. Thus the whole sample introduces no cut inside the box if each single parameter tuple avoids it. There is **no independence condition** on that sample.

**Stable profiles.** For a stable test on a rank-at-most-one domain, name all fixed domain parameters (including endpoints where applicable), and relativize by conjunction with both domain restrictions. In every infinite cell on a finite sample there is a rank-one realization over the sample and base. Extend without rank loss by S Lemma 2.5 to all test parameters in the model, in an elementary extension. S Fact 2.9 bounds these independent profiles uniformly, using the finite list of base types. Thus the Boolean algebra of instances modulo finite sets is finite. In a positive-dimensional box the main text shows that all nonempty finite-sample cells are infinite. The equivalence of identical profiles has finitely many classes, and for all formula shapes simultaneously the intersection is a finite one by oligomorphicity on pairs over the endpoints and base.

In dimension zero the rank-one domain $Y$ is transitive over its base, and all tests are stable. To obtain actual labels, choose a definable representative $D$ of each atom modulo finite sets for a fixed finite collection of formulas. The stabilizer $H$ of the atom has finite index. The symmetric differences of $D$ with its $H$-translates are uniformly bounded by oligomorphicity. The orbit of $\mathbf 1_D$ is bounded in the affine Hilbert space $\mathbf 1_D+\ell^2(Y)$ on which $H$ acts by coordinate permutations. Its unique circumcenter is fixed. Threshold at $1/2$ for an $H$-invariant representative differing finitely from $D$. It is unique since $H$ has no finite orbit on $Y$. These representatives therefore form an equivariant partition (overlaps and omissions would be finite invariant sets). Again only finitely many invariant equivalences on pairs can occur, so the common refinement over all test formulas is finite.
