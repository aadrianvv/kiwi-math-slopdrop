# Trace coding binary homogeneous NIP structures by one dense order

Research draft. Proposed proof, pending independent review.

## 1. The statement

**Theorem.** Let $M$ be a countable homogeneous structure in a finite relational language of arity at most two. If $M$ is NIP, there is an injection into a fixed finite power of $(\mathbb Q;<)$ on whose image every definable relation of $M$ is the trace of a definable relation of the order.

In fact we encode the complete type of an ordered pair by finitely many unary data and order comparisons between their codes. The embedding is not required to have definable image.

Walsberg posed the question in [*Notes on trace equivalence*, §9.2](https://arxiv.org/pdf/2101.12194#page=66), and recorded the primitive rank-one case in [Corollary 9.13](https://arxiv.org/pdf/2101.12194#page=68) and the three-way formulation in [§9.4](https://arxiv.org/pdf/2101.12194#page=72). The IP case is already his [Corollary 9.3](https://arxiv.org/pdf/2101.12194#page=65).

This is the NIP part of [Walsberg, *Trace definability I*, Conjecture 2.11(2)](https://arxiv.org/pdf/2504.05566v3#page=18), also [Bodirsky–Bodor–Marimon, Conjecture 5.10](https://arxiv.org/pdf/2512.21278v2#page=43). As explained there, it gives the trichotomy for **infinite binary finitely homogeneous** structures up to trace equivalence: the pure set, dense linear order, and the random graph. The stable and IP cases and the reverse trace implication for an unstable NIP structure are prior results. For the stable clause compare also [BBM Theorem 5.17](https://arxiv.org/pdf/2512.21278v2#page=45). No higher-arity classification, interpretation in the order, or model-complete-core assertion (in particular BBM Questions 6.2–6.3) is claimed here.

### Method

We use the finite-rank structure theory of Simon and Onshuus–Simon. A key antecedent is Simon's rank-one proof: order coordinates exhaust the order dimension, and extra relations on separated boxes yield finite local equivalences. Here the two arguments of a relation can have different and arbitrarily large finite rank. We descend the rank of just one argument. The last rank-one fiber can move with its base, and its order coordinates may sit in **higher-rank** orders (think of a dense equivalence class inside a global order). We show which cuts of these orders the other argument can see. Finite labels for separated boxes can then be transported on a chamber of the visible coordinates and coded by an imaginary over the lower-rank base.

## 2. Background and conventions

References and numbering:

* **S**, Simon, [*NIP $\omega$-categorical structures: the rank 1 case*, v5](https://arxiv.org/pdf/1807.07102v5): §§2–4 on finite rank, stability, order dimension, minimal orders and sectors; [Theorem 6.5](https://arxiv.org/pdf/1807.07102v5#page=59) on gluing; §§5 and 6.3–6.6 for the rank-one precedent; Lemma 7.1 for binary finite rank.
* **L**, Simon, [*Linear orders in NIP structures*, v3](https://arxiv.org/pdf/1807.07949v3): §§4–5, especially Theorem 5.13 (the quasi-order theorem recalled in S Fact 2.18).
* **OS**, Onshuus–Simon, [*Dependent finitely homogeneous rosy structures*](https://arxiv.org/pdf/2107.02727): in particular Corollary 3.6 and [Theorem 4.1(1)](https://arxiv.org/pdf/2107.02727#page=17).

Work in the theory of $M$, freely using elementary extensions, imaginaries and finite parameter tuples. Write $\operatorname{acl}$ for algebraic closure in imaginaries. In fixed finite lists of sorts there are finitely many types over a finite tuple, and invariance under its stabilizer is equivalent to definability over it. When choosing auxiliary parameters for coding, we may work in a sufficiently saturated extension of the countable set being coded.

### Rank

Use finite thorn rank $r$ and independence $\perp$ as in S §2 and OS. Ranks add on concatenation with relativization, rank zero means algebraic, and $a\perp_C b$ means $r(a/Cb)=r(a/C)$. We use extension and transitivity. Binary quantifier elimination gives finite rank (S Lemma 7.1; see also OS introduction). By OS, there are chains with rank-one steps, and the geometry is modular:
$$
a\perp_D b,\qquad D=\operatorname{acl}(a)\cap\operatorname{acl}(b).
$$

Here are some details on using these facts. We may code $D$ by a finite tuple, taking one of maximal rank in the intersection, so that $D$ is its algebraic closure. Modularity extends from real tuples to imaginaries: choose real representatives $u,v$ of $a,b$ respectively, with $u\perp_a b$ and $v\perp_b ua$. Then $\operatorname{acl}(u)\cap\operatorname{acl}(v)=D$, by the intersection property of independence, so apply real modularity. Parameters can be included on both sides.

If $r(y/C)=r_0>0$ we can choose $u\in\operatorname{acl}(Cy)$ with $r(u/C)=r_0-1$. Indeed take a real representative tuple of $Cy$. It admits a chain from the empty set to its algebraic closure with increments at most one, by OS Corollary 3.6 successively on real elements (naming earlier real entries preserves finite homogeneity by including their incidences). Intersect the closed stages $D_i$ with $H=\operatorname{acl}(Cy)$. By modularity
$$
r(D_i\cap H)=r(D_i)+r(H)-r(D_iH),
$$
so the increments remain at most one. Adjoining $C$ to these intersections and taking algebraic closures again cannot increase an increment. This gives the desired intermediate rank. Ranks of finitely generated closed sets here mean ranks of finite generating tuples.

### Stable profiles

We use S Fact 2.9: for a stable formula $\phi(t;x)$ in the ranked $\omega$-categorical setting, a fixed type of $t$ over $D$ has only finitely many $\phi$-profiles over a given parameter set $B$ realized by $t\perp_D B$. We use it for finite $D$ and also with named parameters.

In particular let $Y$ be a $D$-definable set of rank at most one, with $D$ finite. For a stable formula restricted to $Y\times X$ with $X$ definable over $D$, the Boolean algebra of subsets of $Y$ generated by the instances with $x\in X$, **modulo finite sets**, is finite. In fact, over all the parameters $X$ of a fixed model, there are only finitely many independent profiles, using the finitely many possible types over $D$. For any finite sample of parameters every infinite truth cell has a realization of rank one over $D$ and that sample; extend its type without rank loss to the whole parameter set in an elementary extension. Thus the number of infinite cells on any finite sample is bounded uniformly, proving the assertion. The same holds for finitely many stable formulas together, taking the common refinement.

### Order dimension

We use the independent-threshold (IRD) definition of $\operatorname{opD}$, S Definition 2.16: $n$ rows of threshold tests in which all choices of the $n$ cut positions are simultaneously realizable witness dimension at least $n$. Arbitrarily long finite rows in fixed formulas suffice by compactness. We use subadditivity, in particular invariance under adjoining algebraic coordinates (S Fact 2.17). Every fixed tuple of sorts has a finite bound here: by binary quantifier elimination and NIP the number of types of a fixed real tuple over $N$ real parameters is polynomial in $N$. Indeed each atomic family testing a variable against a parameter has polynomial shatter function, and there are only finitely many such families. Lift imaginaries to real representatives. A fixed array of $k$ test formulas with rows of length $N$ uses $O_k(N)$ real parameters and would give at least $N^k$ types; the degree of the polynomial depends only on the object tuple and not on the test formulas.

We use L Theorem 5.13 on a definable object sort $Y$: if its order dimension is at least $n>0$, then on a subset of $Y$ definable over finitely many further parameters there are $n$ definable linear quasi-orders simultaneously containing every finite pattern of $n$ linear orders. To clarify the relativization: take $Y$ itself as the sort of the object variable $x$ in that theorem ($x=x$ on this sort), retaining the whole ambient theory for parameters. Equivalently, in the proof on p.16 of L start with the $n$ good quintuples for $a\in Y$, retaining the defining condition of $Y$ on $x$ in the finite reductions and in the final conjunction. One may restrict the resulting set to one complete type over the parameters with the same universality, as in S Fact 2.18. Here is an elementary justification of that last step. For any vertex coloring with finitely many colors, a sufficiently large finite $n$-order contains a monochromatic copy of a prescribed finite $n$-order. Use a product grid with the $i$th order sorting by coordinate $i$ first and breaking ties arbitrarily. Finite product Ramsey for singletons gives a large monochromatic subgrid; place the required copy using distinct coordinates along every axis. Apply this to patterns containing all patterns of a given smaller size, and take a recurring type.

### Minimal orders and gluing

Use the definitions in S §§3–4, in particular **minimal circular orders in the sense of S Definition 4.3**, with no nontrivial self-intertwining. Orders and their definable cuts use the conventions of S; points count as cuts. We need the following consequences of S.

* For a definable ranked family of minimal linear orders, with each order minimal over its index, S Theorem 6.5 gives an interpretable family of minimal linear or circular orders $W_e$ into which the original orders admit definable order-preserving injections. For circular targets the cyclic order is respected. Distinct members are independent or in definable order-reversing bijection. Use the construction with a common fixed base named, and take finite unions of input families by tags. The injection into the glued order is the map induced by the identifications in S §6.2.
* We identify reverse partners for comparing coordinates, by choosing one orientation and transporting points. Such partners and their identification are canonical over the corresponding indices and base: there is at most one partner by the independence alternative and uniqueness of increasing intertwining (distinct partners would be intertwined increasingly), and two identifications would give a nonidentity increasing self-intertwining. An order cannot be intertwined both ways with a given other order: a decreasing self-identification would intertwine disjoint open subintervals up to reversal, contrary to S Lemmas 3.18 and 4.6. In particular partners are interalgebraic over the base.
* The sector results are S Corollary 3.14 and Corollary 4.14, with the splitting argument in the proof of the latter. We give the precise density consequence next.

## 3. Cut separation

Let $C$ denote the fixed finite base over which a glued family is defined. We will only use finitely many orders at once, modulo reversal. For a finite parameter tuple $P$ including $C$ and the relevant indices, there are only finitely many cuts of a given $W_e$ in $\operatorname{acl}(P)$. For a line these are definable over $P$ by order, so there are finitely many by $\omega$-categoricity (a cut is given by its initial segment). On a circle, if one such cut exists, name it and use the resulting linear order. By a cut we always mean an actual definable cut in the sense of S, not an arbitrary point of an uncountable completion. Allowing cuts here introduces no single infinite disjunction: for fixed parameter sorts, the algebraic cuts form a uniform finite family over parameters. Indeed there are finitely many parameter types; choose representatives of the finite sets of cuts over those types and take the corresponding orbits, coding each definable cut by an imaginary.

**Density observation.** Take distinct positions within each of our orders, none algebraic over $P$. The realizations of their joint type over $P$ are dense in the region prescribed by their order pattern and the cuts in $\operatorname{acl}(P)$. Here and below a circle without named cuts uses cyclic order, and otherwise we work in the open intervals left after splitting. This applies also to tuples of definable cuts.

For points, split each order over $P$ as in S Corollary 4.14. Although $W_e$ is initially minimal over $Ce$ and need not be minimal over *all* the other indices, the open pieces after splitting at the algebraic cuts over $P$ are minimal over $P$. Indeed the single-order sector description gives weak transitivity there, and topological rank one is inherited. A circle with no such cuts stays minimal. Distinct open pieces are independent by the original independence and the disjoint-interval lemmas of S. Apply S Corollary 4.14 to these pieces over $P$. On the indicated region there is no further boundary for a sector. For a tuple of cuts, take the definable relation on pairs of bracketing **points** saying that some realization of the cut type lies in the corresponding open intervals. Choose disjoint small brackets about the original cuts in their pieces. By the point version, realizations of this bracket type are dense in the same arrangement. Taking the brackets inside any desired target intervals proves the assertion for cuts. In particular, for $s$ positions as above we get order dimension at least $s$ over $P$, by putting independent threshold rows in disjoint intervals around the positions, as in S Corollary 4.15. This uses no assumption about the thorn rank of an entire $W_e$.

**Cut lemma.** Suppose $a\perp_C b$, $e\in\operatorname{acl}(Ca)$, and $d$ is a cut of $W_e$ such that
$$
d\in\operatorname{acl}(Cab)\setminus\operatorname{acl}(Ca).
$$
Then $e\in\operatorname{acl}(C)$ and $d\in\operatorname{acl}(Cb)$.

**Proof.** For any $s$, take copies $(a_i,e_i,d_i)$ of $(a,e,d)$ over $Cb$ with the $a_i$ successively of full rank over $Cb$ and their predecessors. Thus the $a_i$ are independent over $C$, and their whole tuple is independent from $b$ there. For each $i$, $d_i$ remains nonalgebraic over $P=C\bar a\bar e$: indeed $b\perp_{Ca_i}\bar a$, so a cut algebraic both over $Ca_i b$ and over $C\bar a$ would be algebraic over $Ca_i$.

If $e\notin\operatorname{acl}(C)$, the $e_i$ index pairwise independent orders: equality or reversal would give a nonalgebraic element in a pairwise intersection. The density observation gives $\operatorname{opD}(\bar d/P)\ge s$. Yet $\bar d\subseteq\operatorname{acl}(Pb)$, impossible for large $s$ by the fixed bound on $b$. Thus $e$ is algebraic over $C$. Repeat with $e$ fixed throughout. If $d\notin\operatorname{acl}(Cb)$, the $d_i$ are distinct by independence over $Cbe$, and the same dimension contradiction in this single order finishes the proof. $\square$

**Joint-cut consequence.** In a fixed $W_e$, for any finite base $P$ containing $Ce$, a cut algebraic over $Px_1\ldots x_t$ is algebraic over some $Px_i$ (or over $P$). For two entries use modularity over a finite generator of $\operatorname{acl}(Px_1)\cap\operatorname{acl}(Px_2)$, including $P$ in that generator. Apply the cut lemma with this enlarged base, using the same fixed order, or just its single-order replication proof. Indeed, if the cut is not algebraic over either side, the replicated cuts in that one order are distinct and nonalgebraic over all the first-side tuples, and the density observation still applies after splitting at the new base cuts. Iterate. We will use this even for highly dependent lists of parameters.

## 4. Coordinates at the last rank step

Fix $C$ and an orbit of pairs $u,y$ over $C$ with $r(y/Cu)=1$. Write $Y$ for this fiber of $y$ over $Cu$, and let $n$ be its order dimension. Suppose first $n>0$.

**Coordinate lemma.** There is a glued family over $C$ and, over $Cu$, an algebraic choice of indices $e_1,\ldots,e_n$ and positions
$$
z_i\in W_{e_i}\cap\big(\operatorname{acl}(Cuy)\setminus\operatorname{acl}(Cu)\big)
$$
where the indices alone are in $\operatorname{acl}(Cu)$ and the positions in any one order are distinct, after identifying reverse partners. We can work on a single orbit of such decorations over $C$, projecting onto the given orbit of $(u,y)$.

**Proof.** Use L as in §2. On a subset of $Y$ transitive over $Cuf$, with $f$ further finite parameters, take $n$ universal quasi-orders. Each quotient is infinite, transitive, and has rank one, with finite fibers by rank additivity. Its linear order is minimal: density follows also from transitivity and $\omega$-categoricity (a successor would give arbitrarily long fixed-distance types), and rank one forbids a convex equivalence with infinitely many infinite classes. Glue the family of all conjugates of the $n$ orders over $C$ by S Theorem 6.5. Its index sort is ranked by finite rank of the ambient theory. Write $z_i$ for the image in the glued family of the $i$th quotient coordinate of $y$ in this subset. If needed include in $f$ parameters defining the particular injections, keeping the original universal domain.

There are infinitely many possible $y$ with no coincidences of these $n$ positions after reverse identifications. Indeed in any finite pattern with strict orders, on the set of coincidences for a fixed pair the two orders agree up to reversal and cyclic shift. For $n\ge 2$ put $h=\binom n2$. For large $N$ take $n$ independent uniform orders on $N$ objects. The probability some pair agrees in this way on a subset of size $s=\lceil N/(2h)\rceil$ is at most
$$
h\binom Ns\frac{2s}{s!}=o(1).
$$
Realize a pattern avoiding this event. The union of coincidence sets then has size at most $h(s-1)$, leaving unboundedly many choices. For $n=1$ the assertion is immediate.

Choose such a $y$ nonalgebraic over $Cuf$, also naming the indices of the target orders in $f$. Since $r(y/Cu)=1$, we have $f\perp_{Cu}y$. Each $z_i$ is algebraic over $Cufy$ but not over $Cuf$ by finiteness of the quotient fibers. Apply the cut lemma to $f,y$ over $Cu$ (the same family over $C$, with all replication and splitting relative to the enlarged base). Thus the index is algebraic over $Cu$ and the position is algebraic over $Cuy$. Taking the orbit over $C$ and forgetting $f$ proves the lemma. $\square$

We refer to $(y,\bar z)$, with a chosen decoration, as the decorated variable. Over $Cu$ with the indices named it still has order dimension **at most** $n$ by S Fact 2.17 and algebraicity: adjoining the positions costs zero, and restricting to a type over more parameters cannot increase order dimension. All the data used here have finitely many possibilities in each fixed fiber over $(C,u,y)$.

An index $e_i$ is called **visible** if $e_i\in\operatorname{acl}(C)$. Only finitely many visible indices occur as $(u,y)$ varies, by the fixed sorts and oligomorphicity. Assume $x\perp_C u$. Then any cut of a coordinate order algebraic over $Cux$ but not over $Cu$ must, by §3, be in a visible order and be algebraic over $Cx$. In particular no extra cuts in the other directions can come from $x$.

## 5. Finite profiles in boxes

Fix a finite list of formulas $\phi(y;x)$ over $C$, allowing a fixed tuple of variables on each side. We will later take formulas isolating all the relevant pair types. In the positive order-dimension case of §4, name a fixed tuple $F$ of points cutting the visible circular orders to lines, one per such order. These are shared parameters for the whole family, chosen independently over $C$ from the countable data we want to encode. The indices of visible orders are named as well. No points need be named in a nonvisible circle.

For fixed $u$ and indices let $P$ contain $C,u,F$, the indices and the finitely many algebraic cuts of the coordinate orders over these parameters, enumerated. Thus the last additions are algebraic. Restrict to a decorated type over $P$ in which all positions remain nonalgebraic over $P$; this includes the cases of interest by the choice of $F$. Its positions are dense in the arrangement of §3. The visible part of this arrangement is a chamber $\Omega$ given by strict order inequalities in the open pieces. When discussing boxes and paths we can work in the countable model containing the data: identify each such countable dense open piece without endpoints with $\mathbb Q$, and use its real completion for the geometry of open boxes only. Equivalently work first with any countable elementary model containing the finite tuple $P$. Thus $\Omega$ is an open convex product of ordered simplices, allowing unbounded ends.

A box $B$ is a product of open intervals in the visible positions, with endpoints actual points strictly inside the respective pieces, bounded and with closure inside $\Omega$, so the intervals for positions in one piece are strictly separated even at the ends. With no visible positions use just one zero-dimensional box. Write $Y_B$ for the decorated realizations of our type with visible positions in $B$. In the remaining directions leave the entire prescribed arrangement free. Write $X_B$ for the tuples $x$ in the parameter sorts such that

* $x\perp_C u$;
* no visible coordinate interval of $B$ contains a cut of the corresponding order algebraic over $Cx$.

These sets are definable with the given parameters and box endpoints, by $\omega$-categoricity. The independence requirement concerns $u$, not the entire variable $y$.

**Box lemma.** On $Y_B$ the equivalence relation $E_B$ of giving the same answers to all the listed formulas for every $x\in X_B$ has finitely many classes. Each class projects densely throughout the box, jointly with the prescribed nonvisible arrangement.

**Proof.** First fix a finite sample $x_1,\ldots,x_t\in X_B$. Every realized truth pattern on this sample is dense in the indicated region of **all $n$ directions**. To see this, take a realization in $Y_B$ and its type over $P\bar x$, **not** over the endpoints of $B$. No coordinate is at a cut algebraic over $P\bar x$, and no such cut divides the region. Indeed, by the joint-cut consequence with base $Cu$ and the order indices, these cuts come from $P$ or from individual $Cux_i$ (the indices are algebraic over $Cu$). The latter cuts not already over $Cu$ are visible and algebraic over $Cx_i$, hence outside the open intervals. The density observation now applies to the type over $P\bar x$ and proves the claim.

Each formula restricted to $Y_B\times X_B$ is stable. Otherwise arbitrarily long halfgraphs there supply a threshold row in $x$-parameters. For each position in that row, its witness can be chosen with positions arbitrarily in any open subbox of the region by the preceding paragraph. Put $n$ further independent rows of threshold tests on the $n$ ordered coordinates in disjoint intervals inside the arrangement, using short arcs where necessary. Every simultaneous choice is possible. This contradicts the bound $n$ on the order dimension of the decorated variable. The tests here are on $(y,\bar z)$; it is not necessary for the decoration to be definable from $y$.

By stable profiles (§2) there are only finitely many Boolean cells modulo finite sets over all these parameters, since the decorated variable has rank at most one. Every nonempty finite-sample cell is infinite by density and $n>0$. Thus there is a uniform finite bound on the number of distinct patterns on any finite sample, with no exceptions. This bounds the number of full profiles too, since a finite collection of different profiles can be distinguished by finitely many tests. A finite sample distinguishing all classes then proves density of every class. $\square$

## 6. Transport and descent

We continue with fixed $P$ and decorated type. If $B'\subseteq B$ are boxes then $X_B\subseteq X_{B'}$, so $E_{B'}$ refines $E_B$ on $Y_{B'}$. All classes of $E_B$ meet $Y_{B'}$ by density.

In fact **all boxes have the same number of classes**. The number has a maximum, since there are finitely many endpoint types over $P$. The endpoints of a maximizing box are nonalgebraic over $P$, strictly separated in their pieces. By §3 tuples with their type are dense in the same arrangement. Given any box, there is thus a maximizing box containing it: the finitely many endpoints can be placed slightly farther out, keeping all the strict separations. The refinement and density just noted prove the assertion. Consequently the natural restriction identifications of class sets for nested boxes are bijections.

On overlapping boxes identify the class sets by way of their intersection, again a box. On triple overlaps the identifications agree by passing to the triple intersection. They are path independent on $\Omega$. For clarity, along a path subdivide into pieces lying in boxes and compose the identifications at consecutive overlaps. Refining subdivisions or changing the boxes along a common subdivision leaves the transport unchanged by the overlap identities (keep the initial and final box fixed). For a homotopy, subdivide its parameter square into a fine grid such that each small closed square maps inside one box, by compactness. Transport around each small square is trivial; composing across the grid proves homotopy invariance. Loops contract by convexity of $\Omega$. This proof uses the real open boxes; each nonempty finite intersection used in the identifications meets the original projections by density. It does not assert path connectedness of a rational order.

We have therefore obtained a single finite set of labels. A decorated realization has the same label in every box containing its visible positions. Each local class set maps bijectively to the label set. In particular, if two such realizations have the same label, then for any $x\perp_C u$ they answer all tests at $x$ alike whenever their visible positions have identical comparisons with the cuts algebraic over $Cx$ in the visible orders, with no equality. Indeed, join their visible vectors by a line segment in $\Omega$. It avoids those cuts coordinate by coordinate. Use a chain of boxes along it likewise avoiding the cuts. The parameter $x$ belongs to every corresponding $X_B$, so agreement propagates across each intersection, using a representative of the common label there.

The label of a realization is an **imaginary algebraic over $P$**. To see this without naming any real completion, the equivalence of labels is generated by lying in one local class in some box, using finite chains. It is invariant under automorphisms fixing $P$, hence definable by $\omega$-categoricity. The same applies uniformly in the parameters by taking their finitely many types. Boxes, classes and finite chains can all be considered in a countable elementary model; the finite-chain relation is a union of definable relations on fixed sorts, hence a finite such union by $\omega$-categoricity, and the conclusions transfer. Equivalently the class can be coded in the quotient on tuples carrying their own parameters $P$.

For the cases to be encoded, $x\perp_C uy$, so equality with a visible cut from $Cx$ is indeed excluded: the positions are algebraic over $Cuy$ and not over $C$, whereas the two sides intersect algebraically just over $C$.

Put $C'$ equal to $C$ with the shared parameters (including $F$ and the visible indices) named. Let $u'$ carry $P$ and the label of our realization. It includes $u$ and is algebraic over $C'u$, so
$$
r(u'/C')=r(u/C),\qquad x\perp_{C'}u'
$$
whenever $x\perp_C uy$ and the shared extra parameters were chosen independently of the data over $C$.

For fixed unary choices of decoration type, the answers to $\phi(y;x)$ are determined by

1. the type of $(u',x)$ over $C'$;
2. the comparisons of the visible positions of $y$ with the ordered lists of cuts algebraic over $Cx$ in the corresponding orders.

In fact, given two instances with the same data, align their $u',x$ by an automorphism over $C'$. This aligns their enumerated base cuts and labels as well. The visible orders and their orientations are fixed, and the lists from $Cx$ are canonically sorted in the line or in the circle opened at the shared point, so are also aligned. Now apply the label assertion. Only finitely many unary choices, position slots and cut slots are needed for each fixed set of sorts and formulas, by the preceding construction and $\omega$-categoricity.

## 7. The zero order-dimension step

For completeness suppose the rank-one fiber $Y$ over $Cu$ has order dimension zero. Every one of the finitely many tests $\phi(y;x)$ on this fiber is stable, since an order pattern would give one threshold row. By §2 the Boolean algebra of their instances on $Y$, modulo finite sets, is finite. If we choose representatives for its atoms we would like to label $y$ by the corresponding part. We need labels algebraic over $Cu$, not arbitrary representatives.

Let $G=\operatorname{Aut}(M/Cu)$ in a countable model. For an atom choose a definable representative $D\subseteq Y$ using some finite tuple of extra parameters. Its stabilizer **modulo finite differences** is a finite-index group $H\le G$, as $G$ permutes the atoms. The sizes of $D\triangle hD$ for $h\in H$ are bounded: these are finite sets of a fixed definable family, so use $\omega$-categoricity. There is an $H$-invariant representative differing from $D$ by a finite set. Indeed act by permutations of coordinates on the affine Hilbert space
$$
\mathbf{1}_D+\ell^2(Y).
$$
This action of $H$ is isometric and the orbit of $\mathbf{1}_D$ is bounded. Its unique circumcenter is fixed (a minimizing sequence of centers is Cauchy by the parallelogram identity, which also gives uniqueness). Threshold the center at $1/2$ to get the required set. There are no nonempty finite $H$-invariant subsets of $Y$, since $G$ is transitive on the infinite fiber and $H$ has finite index. Thus the representative is unique among the $H$-invariant ones, and these choices are permuted by $G$. They partition $Y$ exactly: overlaps and omissions would form a finite invariant set.

Consequently the finite partition is definable over $Cu$ as an equivalence relation, again uniformly over the parameter types. Its class labels are algebraic over $Cu$. For each $x$ any test agrees with a union of parts except on a finite set, and the exceptional set is algebraic over $Cux$ (the parts are algebraic over $Cu$). If $x\perp_C uy$, the actual $y$ is nonalgebraic over $Cux$ and so is outside all exceptions. Appending the label to $u$ therefore gives the same descent conclusion as in §6 with no extra comparisons or shared parameters. This step does not require global stability of the ambient theory.

## 8. Pair codes

Here is the precise induction. For any finite base $C$ and fixed tuple sorts on either side, take countable lists of elements $y$ and $x$ in these sorts. On pairs with $x\perp_C y$, we can determine $\operatorname{tp}(y,x/C)$ by fixed finite codes for the individual entries and a finite table of tests. Codes use finite tags and positions in countable linear orders, with tests of order and equality only. They need not be definable functions.

Split by the finitely many unary types and induct on $r(y/C)$. If this is zero, list the finitely many algebraic values on the $y$ side, and label each $x$ by its type over $C$ and that list. Otherwise choose $u$ as in §2 of rank one less, with $u\in\operatorname{acl}(Cy)$. Make one choice for each $y$, using a fixed orbit of the choice on its unary type. Use as tests the finitely many formulas isolating pair types. For this orbit of $(u,y)$ use §§4–7. The finitely many shared parameters added to $C$ may be chosen in a larger model independently over $C$ of all countably many entries and choices so far, by rank extension. For positive order dimension, make and record one decoration for each $y$; finitely many types over the shared data and of the full parameter tuples suffice. The shared visible order positions and the lists for $x$ require only countably many points and cuts per order. The procedure puts $u'$ on the $y$ side and keeps $x$ on the other. For all the required pairs the induction hypothesis applies over $C'$ to $u',x$, since independence holds and the first rank has dropped by one. Include its codes; the descent conclusion now gives the desired answer. If there are different sorts of choices on the first side we use all finitely many corresponding code blocks for each $x$. The depth, branching and slot bounds can be taken uniform for a fixed type of the initial base and fixed sorts: at each step fix the auxiliary definable families on orbit representatives, and all subsequent choices of finite parameter tuples have finitely many types.

Finally remove the independence restriction for actual pairs $a,b\in M$. For every pair orbit fix a representative and choose a finite generator $c$ of
$$
\operatorname{acl}(a)\cap\operatorname{acl}(b).
$$
Include a tag for its sorts. For each element list **all** tuples of these finitely many sorts algebraic over it, with their types and ranks. The list has uniformly bounded length by oligomorphicity and consists of actual imaginary tuples; give identical tuples the same identifiers across the whole structure. Two lists always have a common entry generating the intersection, by transporting the representative choice. Any common entry of greatest rank does so, since it lies in that intersection and the ranks agree. By modularity the pair is independent over it.

For each possible actual base $c$ run the preceding induction on all list owners containing $c$, on both sides. Include with each occurrence of $c$ the resulting codes for its owner. The uniform bounds apply since there are only finitely many types of these bases. A finite table can find a matching entry of greatest rank and use its codes. This determines every ordered pair type.

All countably many identifiers can be represented by distinct rationals, and each of the countable orders for slot comparisons embeds increasingly into $(\mathbb Q;<)$. Only corresponding slots at a matched base are compared; alternatively use disjoint rational ranges for different orders. Pad the bounded lists to fixed lengths, code finite tags by fixed equality patterns and append a distinct identifier for each element. This gives one injection into $\mathbb Q^d$ for some finite $d$; the decoding tests are definable in the order. By binary quantifier elimination every definable relation is read off from unary and pair types, using the codes of any parameters as well. This is exactly trace definability, proving the theorem.
