# Candidate effective dichotomy for all strict expansions of the random ordered graph

Research draft (16 December 2026). Stronger than the varying-affine candidate in csp-ordered-graph-affine.md and csp-ordered-graph-ownership.md. This version does **not** assume affine fibers. Status: awaiting adversarial audit and full priority review. The old affine result should not be counted separately if this version stands.

## 1. Scope

Let \(G=(V;<,E,N)\) be the countable homogeneous universal linearly ordered simple graph, with \(N(x,y)\) meaning \(x\ne y\) and not \(E(x,y)\). All three relations are named. Call a predicate strict if it holds only on tuples of pairwise distinct values. Let A be any expansion of G by finitely many strict parameter-free first-order predicates of arbitrary fixed arities.

**Candidate theorem.** There is a test on the finite local tables of A producing either a polynomial-time algorithm for CSP(A) or a parameter-free pp-construction of the irreflexive triangle \(K_3\). In the second case CSP(A) is NP-complete. No restriction is imposed on how the order and the graph bits interact on distinct arguments.

By homogeneity each k-ary predicate is specified on strict tuples by a set of permitted orders \(\sigma\) of its k positions, with a nonempty **arbitrary** set \(F_\sigma\subseteq\{0,1\}^{\binom{k}{2}}\) of graph diagrams at each permitted order. The coordinates are the bits \(p_{uv}=[E(u,v)]\) of unordered pairs. All such tables define first-order predicates. Even if given first-order formulas rather than tables, the tables are computable by type evaluation: for an existential quantifier try each permitted one-point extension, including equality to an old point. Every finite ordered graph extension over a finite old diagram embeds over that diagram by universality and homogeneity.

Merge input equalities first. A repeated variable in a basic atom that requires distinctness makes the instance impossible. Thereafter it suffices to consider injective solutions on all variables: split coincident values into distinct consecutive points, copying every old comparison and graph bit between different value blocks, and filling the edges within split blocks arbitrarily. Each strict atom sees different old blocks. In particular the problem is in NP. This reduction would be invalid for arbitrary equality branches of the **basic** predicates; they and arbitrary unnamed reducts are not covered.

A pp-construction here can always be taken to be a graph on \(V^m\) with a primitive-positive definable edge relation and homomorphisms both to and from \(K_3\). Isolated invalid codes are harmless. All pp formulas below are parameter-free. When a finite graph prescription is described, it uses only \(<\) and the two pins E and N on actual variables, together with the indicated instances of predicates. Projection means existential quantification, not an additional language of diagram constraints.

## 2. Order gates and strict shadows

### 2.1 Comparison codes

Write
\[
 B(h;y,z)\quad\Longleftrightarrow\quad
 h\ne y,\ h\ne z,\ [h<y]=[h<z].
\]
It permits \(y=z\). From B one pp-defines equality of arbitrary strict comparison signs by
\[
 \mathrm{EqSign}(a,b;c,d)
 \equiv \exists k\ B(a;b,k)\wedge B(c;d,k)\wedge B(k;a,c).
\]
The last atom places k on the same side of a and c; conversely place k above both or below both. Also the gate
\(J(a,b;c,d)=\neg(a\le b\land c\le d)\)
gives EqSign by conjoining \(J(a,b;d,c)\) and \(J(b,a;c,d)\). There is no restriction on coincidences across different pairs.

With EqSign, code a Boolean by any strict comparison, using EqSign to itself to require strictness and \(<\) in either direction to pin constants. NAE on three signs is pp: copy their signs to \((i,j),(j,k),(k,i)\) on a triangle of new points. Exactly the nonconstant cyclic sign patterns give strict linear orders. Require NAE on three bits and also NAE(p,q,1) on each pair for exact-one. These triples represent three colors, with adjacency expressed by exact-one on both codes and NAE(p,q,1) on each pair of corresponding bits (no common 1). This gives the claimed pp graph, since color is its unique 1-position, and representatives of all three colors can be chosen.

### 2.2 Strict order shadows

For a graph-side pp predicate R, possibly allowing ties, use its **strict shadow** on \((\mathbb Q;<)\): the predicate of pairwise distinct tuples whose order occurs in an injective R-tuple, forgetting all graph bits. For any fixed finite family of such predicates include \(<\) in the shadow template. No assertion is made that the strict shadow itself is pp on the old graph terminals.

Use [Bodirsky–Kára](https://doi.org/10.1145/1667053.1667058), in the form of [Bodirsky–Bonnet–Semanišinová, Definitions 26–32 and Theorem 33](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.24/LIPIcs.MFCS.2025.24.html). The temporal template either has a tractable operation min, mi, mx, ll or its dual (constants excluded by \(<\)), or pp-defines one of Betw, Cycl, Sep, \(T_3,-T_3,\mathrm{Dis}\); the test is effective. The last three are impossible: none has a fixed pair equal throughout or any injective tuple, but a satisfiable pp formula on strict atoms, after identifying formal equalities, allows splitting ties between all remaining variables. Each of Betw, Cycl, Sep has more than one order and no adjacent swap preserving membership: respectively two reversed orders, three cyclic rotations, and alternating membership in two specified pairs.

More generally call an order set isometric if any two of its orders have an internal adjacent-swap path of length equal to their number of differing comparisons. This is the ambient distance by ordinary insertion sorting. Any pp-defined strict temporal predicate with a nonisometric order set gives B over the temporal template. Choose a failed pair \(\sigma,\tau\) of minimum distance, at least two. Require all common comparisons using \(<\). No third order can remain: its distances to the two sum to their distance, so its two shorter internal paths would concatenate. Pick two differing comparisons e and f. Duplicate the endpoint of e not in f, keeping all other variables shared in two copies of the restricted predicate. The shared f comparison forces the same order in both, so the two comparisons on e agree. Conversely for any two points on the same strict side of the common other endpoint, put all ranks between them and that endpoint in the common open interval, all ranks beyond the duplicated position beyond both copies of it, and all remaining ranks on the other side. This works even if the two duplicate values coincide. Existentially quantify the auxiliaries; the resulting predicate is B. Thus either a hard temporal alternative or any nonisometric strict shadow gives EqSign over the temporal structure.

### 2.3 Sparse-chain transfer to the graph

Here is a pp transfer, not merely an instance reduction. Take a temporal pp formula \(\Phi(X,Y,U,V)\) for opposite strict signs, using EqSign with the last pair reversed. Merge syntactic equalities. The four terminals are distinct as formal variables since an injective quadruple is possible, and no atom repeats a variable. For the temporal atom occurrences C of arities \(r_C\) set \(M=1+\sum_C r_C\,r_C!\). For each formal variable w, including X,Y,U,V, take a fresh increasing chain of anchors
\(a_{w,1}<\cdots<a_{w,M}\).
For old graph terminals a,b,c,d impose
\[
 a_{X,M}<a,\quad b<a_{Y,1},\quad a_{U,M}<c,\quad d<a_{V,1}.
\]
For every occurrence \(C(w_1,\ldots,w_r)\), every permutation \(\rho\) of its positions and every choice \(1\le i_0<\cdots<i_r\le M\), take a separate tuple of fresh variables \(z_1,\ldots,z_r\) satisfying its original graph-side pp predicate and
\[
 a_{w_{\rho(j)},i_{j-1}}<z_{\rho(j)}<a_{w_{\rho(j)},i_j}
 \qquad(1\le j\le r).
\]

At each cut i sort all variables by their anchors at i and break ties arbitrarily. An occurrence cannot fail at \(r+1\) cuts inducing the same forbidden \(\rho\): those cuts force
\(z_{\rho(j)}<a_{w_{\rho(j)},i_j}\le a_{w_{\rho(j+1)},i_j}<z_{\rho(j+1)}\)
at every join, realizing that strict order. Thus at some cut all temporal atoms hold. If \(a\le b\) and \(c\le d\), both signs are positive at every cut, impossible. Conversely, when at least one comparison is reversed, choose X,Y,U,V fresh with \(X<a,b<Y,U<c,d<V\) and opposite signs. A reversed original pair allows a negative sign inside its gap; a positive sign is always possible by widening. Take a temporal witness and split ties preserving those four cuts. Place the chains in disjoint small intervals in witness order. Every z-tuple can use its own prescribed subintervals and any graph diagram at that strict order, since they are disjoint and touch no old graph bit. Internal pp witnesses then extend by homogeneity. This gives precisely J on old graph terminals, hence pp-\(K_3\).

In particular we can assume all the strict shadows used below are jointly in the temporal tractable alternative and individually isometric, or we are done. This applies even to pp predicates allowing ties outside their strict part; the decisive z-tuples above are forced strict by the cuts.

## 3. Finite predicates, readers and elementary polynomial branches

### 3.1 Local lists and overlaps

The state of \((x,y)\), for distinct points, is \(([x<y],p_{xy})\). Close the lists of states from the named binary predicates under reversal and intersection. Include the universal list as an instruction to impose nothing on an already distinct pair. Filter a basic predicate by placing any available list on each of its position pairs. Add its binary projections as available lists and iterate. There are only sixteen lists. All genuine restrictions are pp: the universal instruction is omitted, and each projection is from an already strict predicate. Pair projections are exact on old pairs of that state by homogeneity.

Let H consist of these filtered single atoms and all one- and two-atom overlap patterns, meaning conjunctions of one or two basic atoms in every identification pattern between them, retaining the list of their distinct variable symbols, with any additional graph pins on their pairs. Close under further pins. This is finite. An overlap can have private variables that coincide in value; Section 2 applies to its strict shadow anyway. Test these strict shadows jointly with \(<\) as above. For fixed order, fibers of unfiltered overlaps are the intersections of the corresponding two diagram requirements on their actual pairs, leaving unused pairs free.

An **adjacent reader of polarity q** in H consists of two feasible orders differing only on an adjacent pair e, and an edge f other than e forced to q at one order (its trigger), but permitting \(1-q\) at the other. Impose every comparison except e by \(<\). The swapped pair is forced distinct: in an overlap it must occur together in some constituent atom or pin, otherwise swapping it cannot affect the fiber. All other pairs have imposed strict comparisons. Thus any such reader can be used as an actual pp gadget. Its output f is an ordered port \((u,v)\), \(u<v\), whose graph bit is read. The full diagrams can be chosen on fresh points in their specified cuts. The bit of e need not be free; the constructions below take fresh trigger points to absorb it. All readers are finite tests.

A fact used repeatedly: if the sets of extendible words on some surviving coordinates away from e differ between the two orders, choose a word v on one side missing on the other, and a minimal subset of coordinates already preventing extension there. Pin all but one of that subset to their v-values. Both sides are feasible and the latter side forces the remaining bit opposite to v, giving a reader on that coordinate. The argument works also after a common pin on e if both orders remain feasible.

### 3.2 Instance consistency and semilattices

Intersect lists on each instance pair with the named binary requirements. Repeatedly filter each occurrence by the current lists, intersecting its pair projections back into the instance lists, reversing states as needed. Reject an empty list or occurrence. Each pair loses at most four states and any injective solution survives. At a fixed point every filtered occurrence projects exactly to the stored list on each of its pairs. Form the temporal instance of these final filtered occurrences with all forced orientations. An injective temporal solution can be obtained if feasible by tie splitting (equivalently impose a total order one pair at a time by polynomial decision calls).

If all basic fixed-order fibers are closed under componentwise minimum, and H has no polarity-1 reader, this suffices. In a filtered occurrence, whether a bit f is forced to 1 depends only on its own orientation: along a geodesic preserving f, a change would be a polarity-1 reader. Thus the least bit in its stored list at the chosen orientation is the coordinatewise minimum of that occurrence's actual fiber. These least bits satisfy all constraints simultaneously, since filtering preserves meet closure. The dual rule uses maximum and absence of polarity 0.

### 3.3 No readers of either polarity

Suppose the fixed-order Boolean CSP (all basic fibers and both pins) is polynomial and there are no readers. We show the full CSP polynomial without assuming affine fibers. At an adjacent swap e in a filtered predicate the projections away from e are identical, as are the residual projections after imposing any common permissible bit at e, by §3.1. If e admits the same bit set on both sides then the entire two fibers are equal. For any f its admissible bit set depends only on its orientation, by a geodesic keeping f fixed. At the consistency fixed point the admissible bits at any order are therefore exactly the stored lists read at that orientation.

Call an instance pair exceptional if both orientations occur in its stored list and their two nonempty bit sets differ. In the case of different singletons simply read its forced value according to its actual orientation. In the other case, singleton \(\{c\}\) versus both bits, prescribe c in either orientation. These conventions are global.

For one final filtered occurrence project its fiber to the nonexceptional coordinates. The resulting relation does not depend on order, even if we first impose any subset of the constant prescriptions c on the exceptional pairs. Indeed along an adjacent swap of a nonexceptional coordinate the entire fibers agree. At a swap of an exceptional coordinate use equality of projections away from it, taking the common pinned comparison when it is prescribed. All other prescriptions are on surviving coordinates. Now imposing all such c-prescriptions does not even shrink this common projected relation: add them one at a time, using for each pair an order in this occurrence where c is already forced (which exists by the fixed-point list). Equality of the projections at that order extends to all orders by the preceding argument.

It follows that any chosen temporal solution suffices for the Boolean decision test. If there was some full solution, keep its nonexceptional bits and use the above prescriptions on all exceptional pairs in the chosen new order. In each occurrence the same nonexceptional vector still extends, and every remaining bit has been specified uniquely. Conversely a Boolean solution at the chosen order is directly a solution. At a fixed order list restrictions just add unary pins, so the promised Boolean algorithm applies.

### 3.4 Product fibers

If each basic fixed-order fiber is a product of unary bit lists, solve the strict temporal constraints on every actual single atom and every pair of atoms, using their overlap patterns. At a chosen injective temporal solution, the participating lists on each bit intersect pairwise by the overlap checks, hence all intersect: two opposite singleton lists are the only obstruction for nonempty subsets of \(\{0,1\}\). Choose a common bit independently on each pair.

## 4. Prime forbidden words and the Boolean hardness test

For a nonempty fixed-order basic fiber F, a **prime obstruction** is a partial bit word with no extension in F, all of whose proper restrictions have extensions. F is cut out exactly by forbidding these words. A prime with at least two entries gives a primitive conflict test on any two of its entries: impose the fixed order on the atom and pin all remaining prime entries to their forbidden bits. If the two selected forbidden values are a,b, the test forbids \((a,b)\) and permits both \((a,1-b)\) and \((1-a,b)\), by minimality. An assignment of either permitted pattern extends to a full ordered graph diagram, though arbitrary edges among the two port endpoint sets may be prescribed by that diagram. The fourth pattern is irrelevant. Ports mean increasing pairs of distinct points. The test uses actual named graph pins and the original atom.

A **q-conflict** means \(a=b=q\), for \(q=0,1\). A mixed prime pair is oriented with forbidden word \((1,0)\); it implies the first bit is at most the second and admits both equal assignments. These descriptions are of chosen positions in one order, not a claim of a detached Boolean pp constraint. If there is no 0-conflict, every prime has at most one forbidden 0, so the clause system is Horn and its fibers are meet closed. Dually no 1-conflict gives dual Horn and join closure. If all prime sizes are at most one, §3.4 applies.

We will use the following elementary Boolean decision test, a direct form of the [Schaefer dichotomy](https://doi.org/10.1145/800133.804350) with pins. Let the Boolean language consist of all fixed-order basic fibers and the two constants. If all its relations are affine over \(\mathbb F_2\), solve by linear elimination. If all primes have size at most two, solve the prime clauses by 2-SAT. If all are Horn or all dual Horn, solve by Horn propagation or its dual. All tests are on finite tables.

When none applies, the Boolean language pp-defines exact-one. Indeed both kinds of q-conflict occur; intersect their two projected tests at the Boolean level to obtain disequality, allowing negated arguments. Choose a nonaffine fiber, so there are \(u,v,w\) in it with \(u\oplus v\oplus w\) missing: closure under ternary xor would make any translate by a member a subspace. Complement coordinates to make u zero. Pin positions where v,w are both 0 to 0, and identify the positions of types \(10,01,11\) with Boolean variables x,y,z respectively. The resulting ternary predicate contains \(000,101,011\) and omits 110. If 111 is absent its projection to x,y is NAND. If 111 is present but 100 absent its projection to x,z forbids exactly 10. If both are present, setting \(x=1\) leaves on y,z exactly the relation forbidding 10. In each case argument complements give NAND. Finally take any prime of size at least three, pin all but three of its entries and complement as needed to forbid 000 and allow each unit vector by minimality. Conjoining pairwise NAND gives exact-one.

To transfer this last Boolean hardness to the graph we will have one of two comparison devices:
* **EqEdge** tests equality of bits on any two increasing disjoint ports, with no other requirement on the old diagram.
* **EqStar** tests equality on \((h,r),(h,s)\) with common \(h<r,s\) and arbitrary old diagram. In this case all fibers will be products by smaller endpoint. An edge bit is owned by its smaller endpoint.

With EqEdge one realizes every Boolean fixed-order fiber on arbitrary input ports: place one fresh copy of the atom in that order, above all input endpoints, and connect every pair bit to its designated input by EqEdge. The old ports may overlap since each comparison is to a disjoint fresh pair. Every required equality can be witnessed independently over the resulting finite diagram. With EqStar project a fixed-order atom to any **one owner's factor**: keep the center h, use fresh points at all other positions in that order around h, and compare its relevant incident bits by EqStar to prescribed ports at h. Every bit word in that factor extends to a full diagram. The other positions can always be taken fresh, and equality of the owner's bits is the only obligation on the old graph. A product of nonempty factors is affine iff every factor is affine, and every prime of a product lies in one factor, so the same Boolean hardness test then applies to the language of factors.

Formally translate each Boolean pp formula by sorted ports for its variables (with a common center in the anchored case), graph pins for constants, and the above simulations for its relations. A triangle graph on codes is obtained from exact-one on three bits and pairwise NAND between corresponding bits of two codes. In the anchored case require the two codes to have the **same owner** in the adjacency formula. Within each choice of owner there are representatives of all three colors, since an arbitrary assignment on its three distinct fresh leaves is available. On the full power all valid codes map to their unique 1-position and isolated invalid codes map arbitrarily to \(K_3\); there is a homomorphism back by choosing three representatives with one common owner. Thus this is a parameter-free **pp-construction**, not a claim of definable equality of color classes across different owners.

## 5. Both 00 and 11 conflicts: a finite detached-wire certificate

### 5.1 Geometry and states

There are six unordered geometries of two distinct increasing ports. With numerals denoting vertices in increasing order they are
\[
 L:01,02;\quad R:02,12;\quad C:01,12;\quad
 S:01,23;\quad N:03,12;\quad I:02,13.
\]
L,R share the lower or upper endpoint; C is an increasing chain; S,N,I are separated, nested and interleaving. For a q-conflict the two selected ports can be used in either direction for the propagation
\[
 (e,q)\ \longrightarrow\ (f,1-q)
\]
meaning \(p_e=q\) forces \(p_f=1-q\). Also \(p_e=1-q,\ p_f=q\) is possible. Both assignments on the two sides of this implication admit full diagrams. In particular traversing the test in its reverse geometric direction does not require a graph symmetry: assign the two selected edges of the basic predicate to their actual geometric roles. Both mixed bit assignments are available.

Take an input port P and output port Q **strictly separated with P lower than Q**. Pick a q-conflict of row geometry and a \((1-q)\)-conflict of column geometry. Each nonblank path in the table below is a certificate from the literal \((P,q)\) to \((Q,q)\). Numerals within a cell are vertices in increasing order. A string ij is the actual increasing edge ij. The first port is P and the last Q; all other numbered vertices are fresh in the indicated cuts. Use the row test on jumps 1,3,... and the column test on jumps 2,4,... . There are an even number of jumps. The only blanks are LL and RR.

~~~text
      L                     R                     C                     S              N              I
L | - | 02-03-13-15-45 | 01-02-23-24-45 | 01-02-34-35-67 | 03-04-12-17-56 | 02-03-14-16-57
R | 02-12-14-34-35 | - | 02-12-24-34-46-56-67 | 02-12-35-45-67 | 13-23-06-56-47 | 04-14-26-36-57
C | 01-12-13-34-35-56-57 | 01-13-23-35-45 | 01-12-23-34-45 | 01-12-34-45-67 | 01-14-23-37-56 | 01-13-24-46-57
S | 01-23-24-56-57 | 01-24-34-57-67 | 01-23-34-56-67 | 01-23-45 | 01-25-34 | 01-24-35
N | 03-12-16-45-47 | 15-24-34-07-67 | 15-23-34-06-67 | 03-12-45 | 12-05-34 | 12-04-35
I | 02-13-15-46-47 | 04-15-25-37-67 | 02-13-35-46-67 | 02-13-45 | 02-15-34 | 02-14-35
~~~

**Verification and graph lifting.** Each cell can be checked with the following finite checks, performed on all 34 paths (122 jumps). They apply to the displayed paths, not just to abstract geometry reachability.

1. Each port is increasing and distinct from its predecessor. The final port begins above the end of the first. The types of the successive jumps alternate row and column, starting with the row and ending with the column.
2. Let \(U_i\) be the union of the endpoint sets of successive ports \(P_{i-1},P_i\), i.e. the vertices seen by test i. Consecutive U's meet exactly in their shared port; nonconsecutive ones meet in at most one vertex. Whenever a U contains two old terminal vertices these are one of the tested ports P or Q, and no U contains more. These facts can also be checked by noting that the indices of occurrence of each numeral in the port list are consecutive, together with the indicated terminal condition.

For instance row R, column C uses \(02,12,24,34,46,56,67\), with test sets \(012,124,234,346,456,567\). Starting at bit q on 02, the successive forced bits are \(1-q,q,1-q,q,1-q,q\); the complementary assignment also realizes all the tests. Side edges \(01,14,23,36,45,57\) are distinct and otherwise fresh. In general first prescribe the port bits alternately from either chosen common terminal bit. For each jump choose any full graph witness of its two tested mixed bits; the remaining positions not already in \(U_i\) use fresh vertices in their prescribed order cuts. The only common edge obligations between any two diagrams are on the intermediate ports, where the assigned bits agree. No nontested terminal edge is constrained. The finite extension property realizes the union over any prescribed old graph. Conversely, regardless of any witness coincidences, the actual tests force the implications. Thus this is a literal pp path with no hidden graph restrictions when the two old bits agree.

Use the table once with q=0, and again with q=1 (interchanging row and column and using fresh internal vertices). Both implications together force equality, and both equal assignments extend jointly. The only old shared inter-diagram pairs are the tested terminal bits. To test equality of arbitrary disjoint input ports, apply these separated equality tests from each of them to a common fresh output port above all old endpoints. This defines EqEdge on its entire promised domain.

### 5.2 The two omitted geometries

If no choice of 0- and 1-conflicts yields a nonblank cell, all such conflicts are L, or all R. Reverse the order in the second case. With common lower center h we have EqStar: propagate literal 0 on \(hr\) through a fresh \(hw\) by the 0-conflict and back to \(hs\) by the 1-conflict, where \(w>r,s\); similarly start with 1 via a separate w. For distinct r,s the only extra edges within the port vertices are to fresh leaves, and the two paths are independent. To cover \(r=s\) as well, first compare each old leaf to a common fresh larger leaf using the distinct-leaf construction and require that fresh leaf above both. This keeps the tested old bit equal without any coincident-leaf side constraint. We also have NeqStar: impose each of the two conflicts separately on its own two fresh leaves, copying the old bits in by EqStar. Together they exclude 00 and 11 and admit both remaining assignments.

If a mixed prime pair lies at **different lower owners**, we can obtain EqEdge nonetheless. The following precaution avoids imposing incompatible demands on the pair of owners themselves. For two distinct owners in a designated increasing order, realize the mixed test at them, assigning the earlier and later owner to the matching slots of its actual geometry; use fresh remaining endpoints. The input and output ports at the owners are linked to these tested bits by EqStar or NeqStar. Either bit may be independently complemented, so we can forbid any chosen pair of external bits while admitting both mixed alternatives relative to it. In particular we can propagate either literal q at one owner to the same literal q at the other. For equal external bits the internal test uses one of its two guaranteed mixed alternatives. The pair of owners may now have a required edge, even a tested edge in the chain geometry; **do not apply this directly between two old owners**.

Instead, for old disjoint ports \((u,v),(s,t)\) choose a fresh high owner m above all four and a fresh \(r>m\). Propagate literal q from uv to mr, then from mr to st, with the two separate mixed tests using the respective owner pairs um and sm. The tested basic diagrams have only m in common and no old pair of vertices; no side edge is repeated. All links to the three external ports are genuine EqStar/NeqStar tests, furnishing separate internal witnesses. In particular the two owner-pair bits um, sm, when required, are free and distinct. Equal old bits permit that same bit at mr. Repeat the path for the other literal with a new owner and new relay leaf. This gives unrestricted EqEdge on disjoint ports.

If no such mixed prime pair exists, all primes lie within one lower owner each, since every pair of entries in the same prime is either mixed or a q-conflict. Every fixed-order fiber is therefore a product by lower owner, exactly the other case of §4.

## 6. Reader routing, including the Horn and implication cases

This is the part where a one-way Boolean conflict need not give a detachable wire. We use only the two guaranteed mixed alternatives, not the availability of the fourth Boolean pattern.

### 6.1 Reader locations and weak sign gates

A reader's trigger is one comparison on two adjacent positions a,b. Its output port \((u,v)\), \(u<v\), is different from ab. Mark its location by one of five types:
* A: u is a trigger point, and v lies above both trigger points.
* B: v is a trigger point, and u lies below both.
* D: both output endpoints are below the trigger pair.
* U: both output endpoints are above it.
* M: u is below it and v above.

These exhaust the possibilities by adjacency. For A or B the endpoint in the trigger is called the anchor, and its direction is whether the trigger requires the anchor less or greater than the other trigger point. References to type B here are distinct from the predicate \(B(h;y,z)\) in §2.

Two readers can make a **separated weak gate** if they can be coupled so simultaneous true triggers are impossible, and each mixed trigger pattern is possible over two arbitrarily prescribed strict trigger pairs in separated intervals. We require the latter only when the trigger points themselves are all fresh with unrestricted graph bits. A fixed reader is assigned to the low pair and one to the high pair. Either trigger can be made to read the desired orientation of its two points by assigning its two positions appropriately. Any such gate gives pp-\(K_3\): for old low terminals a,b strictly below old high terminals c,d, choose fresh \(X<a,\ b<Y,\ U<c,\ d<V\), both X,Y below both U,V, and use triggers \(X<Y,\ U<V\). If both original comparisons are weakly positive, the triggers must be true. If either is reversed, that trigger can be made false inside its gap while the other is made true, still in separated intervals. Thus the result is J on these old terminals with no graph obligations, even if one old pair is tied. Two calls give EqSign on separated pairs, and comparing two arbitrary pairs to one common pair above all their points gives unrestricted EqSign.

Two readers with a **common anchor h** can similarly use a weak gate making both triggers impossible and the mixed alternatives possible with the other trigger points fresh. For directions \(h<Y,\ h>Z\) take \(Y>y,\ Z<z\), obtaining exactly \(\neg(h\le y\land h\ge z)\). The reversed call interchanging y,z gives \(B(h;y,z)\) by conjunction, hence hardness. For directions \(h<Y,\ h<Z\), take \(Y>y,\ Z>z\), obtaining the pure predicate
\[
 \mathrm{NotMin}(h;y,z):\quad h>y\ \lor\ h>z.
\]
For both directions greater one obtains \(\mathrm{NotMax}(h;y,z): h<y\lor h<z\). In each case when the condition allows the gate, choose precisely one false trigger by putting its fresh point in the gap of a reversed old comparison, and make the other true by widening. We can choose the fresh points distinct, including when y and z coincide. The only old vertex used directly by either reader is h.

### 6.2 One reader and a matching q-conflict

Take a polarity-q reader and any q-conflict of §4. Use two copies of the reader, coupling their output ports by the conflict test. Both triggers true are impossible. In a mixed pattern choose the opposite-to-trigger bit in the false copy, giving one of the two guaranteed alternatives. We give all placements, as the test may impose side edges.

* If the conflict is S,N or I, we have a separated weak gate for **every** location. For type A the two lower endpoints are respective trigger points. For S put the first upper endpoint in the gap between the two trigger intervals, the second above both. For N or I put both upper endpoints above all triggers, in reverse or direct order respectively. Type B is the order reverse. D and U allow all ports in one free interval below or above the triggers. For M one can take disjoint small intervals enclosing the respective triggers for S; for N let the first port enclose both intervals and the second enclose only the high pair; for I let the second lower endpoint and then the first upper endpoint lie in the gap, with the remaining endpoints on the outside.
* For C use consecutive edges \(ur,rv\). For A let r be the high trigger anchor, u the low trigger anchor, v above both pairs. For B reverse the order. D and U again allow everything in a free interval on the required side. For M take r in the gap, u below and v above all triggers.
* For L and any location except A, use a shared lower endpoint, obtaining a separated gate. With B take it below both pairs, the upper ends being the respective trigger anchors. For D or U use a sufficiently low or high common interval; for M take the shared lower end below both and two upper ends above both. For R the order-reversed argument works except at B.
* For L with location A, take h as common lower anchor of the two triggers and the readout leaves distinct and above all trigger points. For R with location B reverse the order. This gives the common-anchor gate of §6.1, and also works with two different readers of the same polarity and matching anchor type.

In each construction the respective reader diagrams share only the identified endpoint of the output ports, if there is one. Additional positions are chosen separately and freshly in their order cuts. The conflict diagram can have other obligatory edges among the output endpoints, but each such edge is between the two sets of private vertices, not within either reader diagram. Each reader meets that conflict diagram only on its own output port (with the shared endpoint in it when present). No extra edge among the old points is imposed, since the trigger points are fresh except possibly the one common anchor. This proves actual realizability, not just the numerical truth table.

### 6.3 Opposite polarities, with no wire assumption at all

Opposite-polarity readers can be coupled by identifying their entire output port, with its endpoints in increasing order. Both triggers true are impossible since they demand different bits. Either mixed trigger pattern permits identical bits. In this construction the two diagrams meet exactly on the port, so full diagrams with the same chosen port bit are compatible.

Here is the placement check for separated triggers. Regard the common port as \((u,v)\) with \(u<v\). A trigger of type D can be placed strictly to its right, U strictly to its left, M strictly inside, A at its left endpoint and B at its right endpoint. In the last two cases the other trigger point may be chosen on the required side of that endpoint and closer to it than the rest of the construction. More precisely, prescribe the two separated trigger pairs first. Sort the two types in the order
\[
 U,\ A,\ M,\ B,\ D
\]
and assign the earlier type the low trigger pair. For A set u equal to its anchor; if there is no A, choose u after any U pairs but before any M, B or D pairs. For B set v equal to its anchor; if there is no B, choose v after all U, A or M pairs but before any D pairs. Where both endpoints belong in a common free gap choose them in increasing order. This works for any two types **except** repeated A or repeated B. For repeated U, M, D arrange u,v on the appropriate sides of both pairs. Therefore mismatched types or repeated non-anchor types give a separated weak gate.

For repeated A or repeated B use the common anchor h and the other shared output endpoint beyond both fresh trigger points on the required side. The two reader diagrams have only the output edge in common. Section 6.1 yields hardness for opposite directions or a NotMin/NotMax predicate for equal directions. In particular, if both polarities occur and we have not obtained a hard gate, all readers have the same anchor type and the same direction: each must agree with every reader of the opposite polarity.

### 6.4 Eliminating cross-owner implications

Suppose all readers have lower-anchor type A, including at least one polarity-1 reader, and a mixed prime pair has distinct lower owners. The latter gives the fixed-order implication test from e to f in §4, excluding \((1,0)\) and allowing 00 and 11. Use the output port \((h,r)\) of the positive reader as e. Append a fresh copy of this test, sharing only h,r with the reader. The output f has smaller endpoint different from h, and also different from the other trigger point y (choose all additional positions fresh). This is a new **positive** reader with type B, D, U or M, never A (type B occurs if f uses h as its upper endpoint): moving the trigger between \(h<y\) and \(h>y\) does not affect its output geometry. Indeed place all positions of the implication test preceding h below both h,y, the intervening ones above both and below r, and the remaining ones above r. This is possible since \(r>h,y\). In either trigger order the diagrams meet only at e. True forces the output bit 1 and false permits 0, by the two allowed equal patterns. If desired impose the comparisons on all these named auxiliary positions to keep the same cuts; such a composite reader need not be in H.

Combine it either with a 1-conflict of geometry L by §6.2, or with an existing type A polarity-0 reader by §6.3. Type B does not cause an exception in either application. In either case the separated gate gives pp-\(K_3\). This observation will only be used when at least one of those partners exists. The reversal of the order treats upper-anchor type B; complementing all bit labels, interchanging the uses of E and N, treats the dual-Horn version. This is mere relabeling of tests on finite diagrams, not adding a new relation.

## 7. Exhaustive reduction to the aligned case

Apply the temporal tests of §§2–3, and use §3.4 if all primes are unary or absent. Inspect the Boolean language of §4. If neither Horn nor dual Horn, both q-conflicts occur. In that case §5 gives EqEdge, or it gives EqStar and ownership factorization. Thus any Boolean-hard outcome in §4 transfers to an actual pp-construction. Otherwise the fixed-order Boolean CSP is polynomial. In all cases below assume the Boolean CSP polynomial.

* If H has no readers use §3.3. If meet closure and absence of polarity 1 hold, or join closure and absence of polarity 0 hold, use §3.2.
* With **both** q-conflicts, EqEdge, if supplied by §5, makes any reader hard. Couple two copies on separated trigger pairs by a fresh copy of a matching conflict, using EqEdge from the readouts to its two port bits. Put the fresh conflict above the entire reader diagrams by strict comparisons so the old and fresh ports are disjoint in every realization. This is the separated gate. Otherwise §5 has put all prime words under one lower owner each. Every reader can use its matching conflict of type L. By §6.2 readers must then all be lower-anchored or we have hardness. With just one polarity any two of its readers can use the same conflict; with both polarities use §6.3. Thus all remaining readers have a common direction, and §6.1 supplies NotMin or NotMax.
* With precisely **one** kind of q-conflict, complement the bit names if necessary so it is 11. The fibers are Horn. By §3.2 there must be a polarity-1 reader to consider. By §6.2 either we have hardness or all 11-conflicts are L and all positive readers are lower-anchored, up to reversing the order. Positive readers of opposite directions give hardness by the same common-anchor test. If a negative reader exists, §6.3 forces its type and direction to agree as well, or gives hardness. No mixed prime pair at different owners can remain by §6.4. Thus all prime words lie within individual lower owners, and we have uniformly aligned readers giving NotMin or NotMax.
* With **neither** q-conflict, all primes are unary or mixed binary. By §3.2 both polarities must occur in the remaining case. Section 6.3 gives hardness or a common anchor type and direction. Reverse the order if necessary. Section 6.4, using an opposite-polarity partner, gives hardness for any mixed prime not within one owner. Otherwise again all prime words lie within individual lower owners with NotMin or NotMax available.

In each remaining case every nonempty fixed-order fiber of H factors by smaller endpoint, since all basic prime equations do and this property survives pins and intersections at fixed order. All readers of H are local at that smaller endpoint and trigger in one direction. Add the strict shadow of the pp predicate NotMin or NotMax just obtained and repeat the temporal test, giving hardness or the aligned algorithm below.

## 8. The aligned algorithm

### 8.1 Temporal splicing and monotone factors

Suppose all triggers at the smaller endpoint h are of the form \(h<y\). Then the shadow language with strict NotMin permits **prefix splicing**: from any two permitted orders \(\alpha,\beta\) take any initial block of \(\alpha\), followed by the remaining positions in their \(\beta\)-order. Indeed any of min, mi, mx and ll in the temporal theorem of §2.2 gives this closure. Realize the desired initial block strictly below 0, its other positions above 2, and the second tuple between 0 and 1. For min, mi and mx the output has the strict order of the coordinatewise minima (all distinct); ll places the negative first coordinates first in their own order and reads the rest according to the second tuple. Dual operations give suffix splicing. Strict NotMin rules out suffix splicing: take the suffix z of \(y<h<z\) after the rest of \(z<h<y\), yielding \(h<y<z\). For the other trigger direction \(h>y\), strict NotMax dually forces suffix splicing.

For a single or double occurrence A on scope W and a permitted strict order \(\sigma\) let
\[
 S_\sigma(h)=\{z\in W:h<_\sigma z\},\qquad
 D_A(h,\sigma)=\operatorname{proj}_{\{hz:z\in S_\sigma(h)\}}F_{A,\sigma}.
\]
The full fiber is the product over h of these factors. Include the free bits among scope pairs not touched by either atom. The factor depends only on h and its above-set \(S_\sigma(h)\). Moreover, indexing projections by opposite endpoints, the following hold for permitted orders:
\[
\begin{array}{ll}
\text{prefix:}& S_\beta(h)\subseteq S_\alpha(h)
 \Longrightarrow \operatorname{proj}_{S_\beta(h)}D_A(h,\alpha)\subseteq D_A(h,\beta);\\
\text{suffix:}& S_\alpha(h)\subseteq S_\beta(h)
 \Longrightarrow D_A(h,\alpha)\subseteq\operatorname{proj}_{S_\alpha(h)}D_A(h,\beta).
\end{array}
\]

For proof, at an adjacent permitted swap not involving h, a difference in the factors gives a reader on an h-bit by the minimal-pin argument of §3.1. This would not be anchored at its smaller endpoint h, impossible. Along a geodesic between orders with the same above-set no swap involves h, proving the first assertion. In the prefix case an adjacent move from \(h<y\) to \(y<h\) can only relax the surviving h-bits: otherwise a word on them feasible before but not after gives a reader triggered at \(h>y\), impossible. In the suffix case a move from \(y<h\) to \(h<y\) must allow extension of every old h-word, or we get a reader triggered at \(h<y\). These arguments use only pins available on the corresponding single or double pattern in H. A geodesic between orders with nested above-sets changes comparisons with h only in the indicated direction. Compose the inclusions; in the suffix case extend successively.

### 8.2 Greedy choice

Build the order from left to right in the prefix case, or from right to left in the suffix case. Start with the empty segment. A candidate x for the next position must pass two tests:

1. For each single or double occurrence, its strict shadow must admit an order whose initial (respectively final) segment is the restriction of the proposed segment including x, in the specified order. These are bounded-arity checks.
2. Solve the simultaneous Boolean problem for x's own bits. In the prefix case these bits are to all variables still unchosen after x; in the suffix case they are to the previously chosen final segment. In each basic occurrence containing x choose any order from test 1 and impose its x-factor on the relevant bits. This is well-defined by §8.1. It is polynomial by the fixed-order Boolean algorithm: project each basic relation to its x-factor by using fresh local existential Boolean variables for its other coordinates. Named edge pins are included as ordinary occurrences. One may recover an actual solution by successive pinning and decision calls.

Choose any passing candidate and record its x-bits. Reject if none passes. At most polynomially many tests are made. If every variable is placed, each atom's order is allowed and all its factors hold: its owners' above-sets in that atom never changed after their respective selections. Every bit has exactly one owner.

### 8.3 A passing candidate preserves completability

Suppose a full solution extends the current segment and its recorded bits. Its actual next element would pass both tests. For any other passing x, move x to the desired position, preserving the relative order of all other variables. In each single and double occurrence the resulting order is permitted: splice the proposed segment from the test-1 witness into the old solution order by §8.1.

Unchanged owners keep all their bits, since their above-sets are unchanged. Give x its new tested solution. Each crossed owner y in the prefix case loses exactly its bit to x. All its remaining bits work by the prefix inclusion for single atoms. The reassigned bit xy is now x's.

In the suffix case each crossed y gains a new bit yx previously owned by x. Keep every old y-bit. For each occurrence involving x and y there is a nonempty set of allowed extensions to yx by the suffix inclusion. Any two of these sets intersect: apply the same inclusion to their actual two-atom overlap pattern. Its old and new orders are both permitted; the old solution provides the entire old y-vector on the union. It therefore extends to some common yx-bit preserving all these old coordinates. By binary Helly, all the permitted sets have a common bit. If there are no such occurrences choose it arbitrarily. Different y's can be treated independently by the factorization. Occurrences involving y but not x have unchanged above-set for y.

This produces a completion without altering any previously recorded choice. It proves the selection rule and completes the classification. The use of two-atom overlap patterns for the suffix case is essential to this proof: the individual existential extensions need not by themselves agree.

## 9. Boundary

This is a theorem about named ordered-graph expansions with **strict basic predicates**, not all first-order expansions and not the general Bodirsky–Pinsker conjecture. The argument with strict shadows of nonstrict pp formulas does not justify splitting ties in inputs with arbitrary nonstrict basic atoms. The comparison to earlier literature in csp-ordered-graph-ownership.md §14 remains preliminary; a broader priority scan is needed. The six-geometry table in §5 has a separate independent finite check; the rest still needs a full adversarial mathematical review.
