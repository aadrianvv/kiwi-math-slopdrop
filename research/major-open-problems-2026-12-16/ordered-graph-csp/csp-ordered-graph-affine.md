# A candidate P / pp-\(K_3\) criterion for fixed-direction affine fibers on the generic ordered graph

Research checkpoint. Scope is the named generic ordered graph with injectively supported, all-orders-feasible affine fibers of fixed direction. Not the unrestricted Bodirsky–Pinsker conjecture; no assertion of bibliographic priority. The ternary order/parity test is an immediate special case.

## 1. Setup and criterion

Let \((V;<,E,N)\) be the countable homogeneous universal linearly ordered simple graph. All three symbols are named: \(<\) is a strict linear order, E graph adjacency, and N irreflexive nonadjacency. Every finite ordered simple graph embeds, and every finite extension of an induced finite substructure embeds over that substructure by universality and homogeneity. In particular one may add finitely many fresh points in any consistent order cuts with arbitrary consistent choices of edges and nonedges.

Take a finite-signature expansion by relations R of any finite positive arities k of the following form. A tuple in R must be pairwise distinct. On tuples of order type \(\sigma\in S_k\) (an ordered list of the positions), define the vector \(p\in\mathbb F_2^{\binom{[k]}2}\) by \(p_{\{i,j\}}=\mathbf1_{E(x_i,x_j)}\). Membership is exactly
\[
 A_R p=b_R(\sigma).
 \tag{1}
\]
The matrix \(A_R\) is fixed independently of the order. The right sides are arbitrary apart from belonging to \(\operatorname{im} A_R\) **for every** order \(\sigma\). Empty relations, if present, can be removed after rejecting instances that use them. No mixed equality branches, omitted orders of a nonempty relation, or order-dependent row spaces are covered here.

Write \(W_R=\operatorname{row}(A_R)\), and for \(w\in W_R\) define \(b_w(\sigma)=w\cdot p\) for any solution of (1) at \(\sigma\). This is well-defined because \(w=\lambda^T A_R\) implies the value is \(\lambda^T b_R(\sigma)\). A circuit here means a nonzero row-space word w minimal by **inclusion** of its support among nonzero words; different circuits may have different cardinalities. Call it singleton if its support is one pair, and multiple otherwise.

**Criterion.** The following two branches are polynomial.
1. All circuit right sides in all basic relations are constant functions of the order.
2. Every circuit is singleton, and its right side depends only on the relative order of its own two positions (constant is allowed).

In every other case the structure has a parameter-free primitive-positive interpretation of the complete irreflexive graph \(K_3\), hence its CSP is NP-complete. All finite tests in the criterion concern the fixed template. The interpretation uses only the original named symbols, not additional tuple-color guards.

## 2. Circuit projection and the easy cases

For \(S=\operatorname{supp}w\) of a circuit, the projection of the fiber at each \(\sigma\) to the coordinates S is **exactly**
\[
 \sum_{e\in S}p_e=b_w(\sigma).
 \tag{2}
\]
Indeed the nonempty fiber is \(p_0+\ker A_R\); the annihilator of the projection of the kernel consists of the words on S whose extension by zero is in \((\ker A_R)^\perp=W_R\). The shortened row space is exactly \(\{0,w\}\) under this extension: a nonzero word strictly supported inside S would contradict minimality, and over the binary field the only word of full support S is w. Thus the projected kernel has codimension one, and (2) describes precisely its translate. In particular, assignments prescribed on the circuit subject to (2) extend to a full admitted graph at that **same** order; no arbitrary extension outside S is being claimed.

The circuits span the row space. If a nonzero word is not a circuit, subtract a nonzero word with strictly smaller contained support. Over the binary field the remainder also has strictly smaller support. Induct on the size of the support. It follows that the conjunction of all circuit equations recovers the full fiber.

For any instance, first quotient by explicit equality atoms, if present. Reject tuples repeating a variable in a basic relation requiring distinctness. It suffices from now on to look for injective assignments of the remaining variables: any solution may be made injective by splitting each block of variables with coincident value into newly distinct consecutive points. Every relation sees only distinct old values, so all its comparisons and graph bits can be copied, with arbitrary new edges within the split blocks. Embed the finite result. In particular the CSP is in NP by guessing a finite total order and graph.

In branch 1 solve the global linear equations on unordered variable pairs over \(\mathbb F_2\), including the named E and N pins, and test acyclicity of the named strict order constraints independently. Arbitrary choices of a solution and a linear extension combine to a valid finite diagram. In branch 2, for every unordered variable pair intersect all allowed states (orientation, edge bit) coming from the named binary relations and the singleton equations. Reject an empty list. Each pair whose lists force an orientation contributes a directed arc; reject a directed cycle. In a linear extension choose, independently on each pair, any surviving graph bit for its chosen orientation. This solves the instance since there are no remaining multi-edge constraints.

## 3. A guard-elimination lemma for order comparisons

Let
\[
 B(x;y,z)\iff x\ne y,\ x\ne z,\quad [x<y]=[x<z]
\]
where brackets denote a Boolean indicator. The two latter arguments are allowed to coincide. The following weak gadget is enough to pp-define B.
* Every instance of a pp formula \(B_0(x;r,s)\) implies B.
* Given any finite old ordered graph, a designated old vertex x, and **two fresh distinct** proposed vertices r,s on the same side of x in specified order cuts, the formula is realizable over this data by choosing the new edges and additional witnesses, without changing the old induced graph. More specifically it suffices that one may prescribe the edges \(xr,xs\) as required by the sign, and that no other edge among the old graph and r,s is required; different realizations must be compatible at such prescribed pairs.

For clarity all the gadgets below satisfy the stronger explicit property: for each sign there is one bit \(q\) such that \(B_0\) holds for arbitrary distinct x,r,s of that sign with \(E(x,r)=E(x,s)=q\), regardless of \(E(r,s)\) and of the rest of the old diagram. Fresh auxiliary witnesses are available over any such diagram. Here and below equalities of E to 0 or 1 are notation for the named atoms N or E on the indicated distinct points.

Use four fresh bracketing variables and set
\[
 \begin{split}
 B(x;y,z)\ \longleftrightarrow\ \exists r_-,r_+,s_-,s_+\quad&
 r_-<y<r_+,\quad s_-<z<s_+,\\
 & B_0(x;r_-,r_+),\quad B_0(x;s_-,s_+),\quad B_0(x;r_-,s_-).
 \end{split}
 \tag{3}
\]
The right side forces all four brackets on the same strict side of x, hence y and z there as well. In the other direction choose distinct brackets on the common side of x, even if \(y=z\), prescribe the same required bit from x to each bracket, and add the three witness sets with fresh auxiliary points. The explicit property ensures compatibility. There is no graph obligation on x,y,z in (3).

## 4. An adjacent flip and a shared readout

Suppose there is a circuit w and a pair of adjacent order types differing by swapping successive positions a,b such that \(b_w\) changes, with some \(f\in S=\operatorname{supp}w\) **different from** the pair \(e=\{a,b\}\). A multiple circuit with nonconstant right side always gives this configuration, by connectivity of permutations under adjacent transpositions. A singleton circuit not depending only on its own order gives it too: two orders agreeing on the singleton pair but with different right sides can be connected by successive swaps not reversing that pair. To see this, bring the positions into their desired order from left to right by swapping the next desired position across its predecessors; no step reverses a pair already in its target relative order.

Name the endpoints of e so that a is the common endpoint with f if one exists, and otherwise choose either endpoint as a. In one copy of R put x at a and r at b. Require all the comparisons of one of the two selected orders except the comparison of a and b. They are the same comparisons in the other order, since a,b were adjacent. Add the atoms N for all pairs in \(S\setminus\{f\}\). The equation for the remaining graph bit on f now reads
\[
 p_f=b_w(\sigma)=[x<r]\oplus c
 \tag{4}
\]
for a fixed Boolean c, and the required circuit values always extend by §2.

Build \(B_0(x;r,s)\) with two such copies, placing s instead of r at b in the second. Use the **same** variables in both copies for x and for the endpoints of f; all other auxiliary positions can be separate. In particular b is not in f. This makes sense both when \(f=\{a,j\}\) and when it is disjoint from e. The common f-bit gives B by (4).

Conversely, for either sign fix one full extension of the specified circuit assignment at that order, and take its bit at e as the required q of §3. Given x,r,s realizing that sign and those two q-bits, place all remaining positions that precede the adjacent pair below **all** of x,r,s, and all later positions above **all** of them. This permits the shared endpoints of f to be chosen consistently. One may even reuse the same fresh points for every common position, since the two copies require the very same full edge diagram. If keeping other auxiliary positions separate, interleave equal-rank positions arbitrarily. Every pair required twice among the common positions has the same edge bit in both witnesses. Neither copy mentions r and s together. Preexisting edges to other old vertices are unconstrained; the fresh diagram embeds over the old one. This proves the explicit property of §3, including for f meeting the swapped pair in one endpoint. The step is not an assumption that a projected circuit itself is an available basic relation with no constraints on the other positions.

## 5. Mixing a local order bit and a constant multiple circuit

If §4 never applies, then every multiple circuit has constant right side and every singleton circuit depends only on its own ordering. The only situation still outside the two easy cases is coexistence of a **nonconstant** local singleton and a multiple circuit, possibly in the same relation.

The former gives the exact pp binary predicate
\[
 L(x,r):\quad x\ne r,\qquad E(x,r)=[x<r]\oplus c
\]
for a fixed c. Use one copy of its relation retaining just the two positions and existentially quantifying all others. Every prescribed order of the pair can be extended to a total order and a graph in that fiber by §2, so L has no further obligation.

Choose two distinct pairs e,f of the multiple circuit, naming e's endpoints a,b so that b is not in f. Use R with x,r at a,b and the extra condition \(L(x,r)\); pin all pairs of the circuit except e,f to N. Do **not** pin the order of the pair. Then the f-bit is again \([x<r]\oplus c'\) by the constant circuit equation. Build two copies with shared f and x as in §4. For both signs choose a common order of the other positions around the adjacent pair a,b and a full fiber extension; this is possible because (2) holds at every order. Prescribe from x to r,s the common q-bit required by L. The two copies can again use the identical full edge diagram, with separate fresh witnesses for the two L projections. This gives the explicit property of §3 and hence B.

## 6. From B to a parameter-free pp interpretation of \(K_3\)

For arbitrary ordered pairs of variables define
\[
 \mathrm{EqSign}(a,b;c,d):\quad
 \exists k\ B(a;b,k)\land B(c;d,k)\land B(k;a,c).
\]
It says exactly \(a\ne b,\ c\ne d,\ [a<b]=[c<d]\). The third B forces k on the same side of a and c; for sufficiency take k above both or below both. This works even with coincidences between the two ordered pairs, including \(a=c\).

Represent a Boolean variable by any ordered pair of distinct points, using its comparison sign. Its pp domain is \(B(a;b,b)\); EqSign is pp equality of codes; negation is swapping the pair. Constants 0 and 1 are enforced by the two opposite strict inequalities. The not-all-equal relation on three signs is pp: use three fresh points i,j,k and compare the three input signs by EqSign to \((i,j),(j,k),(k,i)\). The orientation of a triangle is transitive precisely when these three cyclic signs are not constant. Conversely every nonconstant triple is realized by an order of fresh points. Hence there are no hidden conditions on the input codes.

For explicit finite logic write
\[
 \mathrm{OR}_3(a,b,c)=\exists t\ 
       \mathrm{NAE}(a,b,t)\land\mathrm{NAE}(\neg t,c,0),\qquad
 \mathrm{OR}_4(a,b,c,d)=\exists t\
       \mathrm{OR}_3(a,b,t)\land\mathrm{OR}_3(\neg t,c,d).
\]
The first formula rules out exactly the all-zero triple (if \(a=b=0\), t must be 1 and c must be 1; otherwise t may be 0). The second is the usual split of a four-literal clause. Choose three color codes \(00,01,10\) by \(\mathrm{NAE}(p,q,1)\) on two Boolean variables. Interpret equality by the two EqSign formulas; for adjacency take for each of the three codes a clause \(\mathrm{OR}_4\) saying that at least one of the two bits of the first color or of the second differs from the corresponding fixed code bit. Their conjunction rules out exactly equal colors. Every formula here expands into existential quantifiers and conjunctions of the original atoms, without parameters. This completes the criterion.

For the initial ternary test \(R(x,y,z):E(x,y)\oplus E(y,z)\oplus E(z,x)=[x<y]\) on distinct triples, the unique circuit is multiple with nonconstant right side, so §4 applies. Its hardness is a test of the comparison transfer, not a separate placement.

## 7. Varying row spaces: two sufficient hardness tests, and a sharp warning

In this section only, let the permitted fibers at individual orders vary: they may even be arbitrary nonempty subsets of the Boolean edge cube, and some other orders may be absent. Relations still require distinct arguments, and the same base atoms are named. No general classification is asserted for this enlargement.

### A. The exact adjacent pinned mismatch

Take two permitted orders of one R differing by a single adjacent swap of positions a,b. Put \(e=\{a,b\}\) and let U,V be the two fibers projected onto **all edges other than e**. For any coordinate subset S among these remaining edges let \(\pi_S\) be its projection. Then
\[
 \pi_S(U\cap V)\ne\pi_S U\cap\pi_S V
 \quad\text{for some S}\quad\Longrightarrow\quad
 \text{pp-}K_3 .
 \tag{5}
\]
Indeed the right side strictly contains the left. Pin the coordinates S to a common allowed projected word that cannot be extended into \(U\cap V\). The resulting nonempty sets \(U',V'\) are disjoint. Choose \(u\in U',v\in V'\) minimizing their positive Hamming distance and additionally pin every coordinate where they agree. On any differing coordinate f, the u-side is now forced to have its u-value: any choice of the v-value would be closer to v, since all formerly agreeing coordinates were pinned. Likewise the v-side is forced to have the opposite value. This is precisely the adjacent readout (4), with the extra common pins realized by E and N. The two-copy proof, allowing a shared endpoint and lifting both copies with the identical witness diagram, and the three bracketing comparisons (3) apply verbatim.

Conversely, any such opposite deterministic output after common pins *other than e* implies a failure of (5)'s equality at the pin set. So (5) is exact for this pin-and-share reader. It is not necessary for hardness by other gadgets. If desired the reader can also be tried after pinning e itself to the same admissible constant in both orders; then recompute U,V and use the same proof.

### B. Detached equality and two polarities

Call two distinct-point increasing pairs **ports**. The following is a sufficient pp resource: on any two ports with four distinct endpoints, a formula EqEdge tests equality of their two graph bits with no other obligations on the old diagram. A corresponding NeqEdge tests inequality. Their behavior when input pairs overlap is irrelevant below.

One way to obtain EqEdge is any single fixed feasible affine fiber containing a circuit with two positions whose edges are disjoint, or form an increasing two-edge chain in the specified total order of the fiber. In that one relation, impose the whole order using \(<\), and pin all the remaining circuit coordinates. By §2 this gives a primitive port test with the required relative order geometry and a fixed parity \(\delta\) between the two tested bits. Every compatible assignment of the two bits extends; the full fiber may impose side conditions on other edges among its endpoints, so they must be kept fresh as follows.

* Chain: on any two old increasing disjoint pairs \((u,v),(s,t)\), take fresh \(r<q\) above all four. Apply the test along \((u,v,r),(v,r,q)\) and \((s,t,r),(t,r,q)\). Both old bits are transported with two occurrences of \(\delta\) to the single bit rq.
* Disjoint separated intervals: take a common fresh output pair above both original pairs, and apply the test to each input and this output. For nested geometry use a common fresh outer pair enclosing both. One may exchange which of the two circuit edges is called the input. Both transfers have the same fixed parity.
* Disjoint interleaving geometry, in the order input-start, output-start, input-end, output-end: from each old pair move to its own fresh pair starting strictly inside that pair and ending strictly above all the old points. The two new pairs have a common open overlap above all old points. Transfer both to a common fresh pair starting in that overlap and ending above both new ends.

In each case two consecutive diagram copies meet at a tested pair, and other meetings do not duplicate any nontested edge. In the chain construction the extra triangular edges are \(ur,vq,sr,tq\), all distinct and fresh relative to the old pairs. In the disjoint cases different connector copies share only tested pairs or no vertices. Any additional positions of the affine witnesses can be filled separately with fresh points in the required cuts. Thus there is no hidden relation among the old points. The same reasoning lets an old port be copied to any fresh increasing pair by EqEdge, independent of relative order between those pairs.

Given EqEdge, one negative parity test at *any* fixed order, even a same-endpoint star, gives NeqEdge: install the two tested edges on fresh vertices in that order and connect each old bit to its fresh counterpart by EqEdge. Separate witness sets suffice even if the two fresh test edges share a vertex. Such a negative parity test is available from a binary circuit with right side 1 or from a circuit of size at least three by choosing the remaining pins.

Return to an adjacent swap. A **one-sided reader of polarity q** is obtained if, after common pins outside the swapped pair e, some other bit f is forced to q in one order (the trigger) and can equal \(1-q\) in the other. The f-port has known order, since \(f\ne e\); at least one endpoint is fresh relative to the sign input. Such a reader always exists when \(U\ne V\): assume \(v\in V\setminus U\) and take a minimal set of positions S for which \(v|_S\notin\pi_S U\). Leave one \(f\in S\) free, pin the others in S as in v. The U-side is possible by minimality and forces \(q=1-v_f\). The V-side allows \(v_f\). Orient the two swapped variables to make the trigger the statement \(x<y\), regardless of which table was called U.

**Test.** With EqEdge, two available readers of opposite polarity imply pp-\(K_3\). With EqEdge and NeqEdge, one reader alone suffices. To prove it, take two trigger comparisons on four distinct variables, make their readout ports using disjoint fresh auxiliary variables, and test equality of the two readouts for opposite polarity, or inequality for two copies of a single polarity. Both triggers true is impossible. If exactly one is true, choose the other's opposite-to-trigger output. These two mixed cases suffice: both false need not be realizable. The two old comparison pairs may individually acquire bit requirements, so this is at first only a weak NAND.

To remove even these requirements on arbitrary old comparisons \(a,b;c,d\), take four new comparison points x,y,u,v and impose
\[
 x<a,\quad b<y,\quad u<c,\quad d<v
\]
and this weak NAND on \(x<y,u<v\). If necessary ensure all the four new points are distinct: for the **necessity** direction, the EqEdge ports must be disjoint. This can be arranged without naming a generic disequality by always first copying each readout into a separate fresh ordered port, forcing each copy-port above *all* the new comparison and reader variables, with the two copy-ports strictly ordered one above the other. Each EqEdge copy hence has disjoint input and output in every realization, and the final E/NeqEdge test is on two disjoint copy-ports. This precaution also makes necessity valid if some of x,y,u,v coincide across comparisons. The readout atoms themselves require \(x\ne y,\ u\ne v\).

The resulting formula says exactly
\(\neg(a\le b\ \land\ c\le d)\).
In fact \(a\le b\) forces \(x<y\); if \(a>b\) choose the two new points in the interval from b to a with \(y<x\). Make the false trigger on one reversed original pair only, taking the other trigger true (always possible by widening its two brackets). Use four distinct fresh points and choose all graph witnesses freely. Conjoin this formula for \((a,b;d,c)\) and \((b,a;c,d)\) to obtain precisely EqSign including strictness of each pair. Section 6 finishes the proof.

### C. Unequal projected row spaces are not enough, even with EqEdge

Let
\[
 R_0(x,y,z):\quad x,y,z\text{ distinct},\qquad
             x<y\ \Longrightarrow\ p_{xz}=0.
\]
Optionally also name \(Q(u,v,r,s)\) on four distinct points requiring \(p_{uv}=p_{rs}\). The adjacent orders \(x<y<z\) and \(y<x<z\) give different projected row spaces after deleting xy. Yet the CSP is polynomial. After the preliminary injectivity step of §2, union-find on graph pair variables using Q, reject an E/N contradiction, set each class containing E to 1 and every other class to 0. Every \(R_0\) with \(xz\) in a forced-one class necessitates \(y<x\); add precisely these arcs to the named strict inequalities and check acyclicity. A linear extension and the chosen bits satisfy every constraint. This template has EqEdge if Q is named, but the one-sided reader above supplies only the zero polarity.

In contrast
\[
 R_1(x,y,z):\quad x,y,z\text{ distinct},\qquad
             x<y\ \Longrightarrow\ p_{xz}=p_{yz}
\]
alone with the named base is hard. Restricting to \(x<z<y\) supplies the increasing chain for EqEdge. The adjacent orders \(x<y<z\) and \(y<x<z\) give both polarities by pinning \(yz\) to either value and reading \(xz\). Part B applies. In particular this example can be hard through two one-sided readers even though for the latter two orders the projected fibers are nested, so Part A alone does not detect that swap.

## 8. Audit and priority notes

An independent adversarial check of §§3–5 found no hidden terminal-pair issue: equal-sign readouts may use identical full realizations and the bracketing variables absorb the sole sign-specific old-edge demands. The varying-fiber extensions in §7 are separate candidate statements, not a full varying-row-space classification.

Primary-source checks on 16 December 2026: [Bodirsky–Pinsker–Pongrácz, *The 42 reducts of the random ordered graph*](https://arxiv.org/abs/1309.2165) treats the very same base structure but first-order interdefinability, not this complexity classification. [Bodirsky–Pinsker, *Schaefer's theorem for graphs*](https://arxiv.org/abs/1011.2894), [Bodirsky–Martin–Pinsker–Pongrácz, homogeneous graphs](https://arxiv.org/abs/1602.05819), and [Mottet–Pinsker, smooth approximations](https://arxiv.org/abs/2011.03978) address graph-only, tournament, or temporal signatures rather than arbitrary mixed predicates of the form (1). [Bodirsky–Greiner, combinations](https://arxiv.org/abs/1801.05965) and [Bodirsky–Greiner–Rydval, temporal combinations](https://arxiv.org/abs/2012.05682) concern combinations of theories on disjoint signatures, not a relation whose graph equations themselves change with order type. A targeted search did not identify this exact named mixed classification. This is not a comprehensive priority certification.


## 9. Arbitrary feasible order sets: shadow hardness transfers even with arbitrary graph fibers

We still require distinct tuples and the named base from §1. Allow **any** nonempty set of orders \(O_R\subseteq S_k\), with any nonempty set of edge diagrams at each permitted order. The **strict temporal shadow** is the structure on \((\mathbb Q;<)\) with the predicates \(O_R\) on injective tuples, plus \(<\). It forgets graph constraints entirely, not by a claimed pp projection on the same terminal tuple. It can also include \(\ne\) as the shadows of E and N; these two extra symbols cause no difficulty in what follows.

### A. Nonisometric order sets

Call O isometric if any two of its permutations can be joined in O by an adjacent-swap path of length equal to their number of disagreeing comparisons. This is the ambient shortest-path distance: one can sort a list into another by moving the next desired item left over its predecessors, reversing each disagreeing comparison once. If \(O_R\) is not isometric, the ordered graph expansion pp-interprets \(K_3\), regardless of the graph fibers.

Take two permutations \(\sigma,\tau\) of O with no such path and minimum distance d among the failed pairs. Then \(d\ge2\). Impose all common comparisons of \(\sigma,\tau\) by named atoms. There can be no third permitted order between them in this sense: its distances to the two would be positive and sum to d, so the two shorter geodesics would concatenate. Take two different varying comparisons e and f. Duplicate the position b of e not meeting f, retaining the other endpoint a as x. Share all other positions in the two copies of the restricted R, and use r,s respectively at b. The common comparison f forces the two chosen permutations to coincide, so the weak B condition holds. For the converse use the same permitted graph diagram in both copies. With x,r,s as in §3, the positions between a and b in the chosen order can all be placed in the open interval between x and the nearer of r,s; positions farther than b on that side go beyond both. Put the remaining positions in their prescribed order on the other side of x. The only prescribed old bits are the two edges from x to r,s, both the chosen diagram's e-bit. The copies never see r,s together. Thus §§3 and 6 apply. With no graph bits, the same proof gives B on a pure strict order, even starting from a pp-defined predicate with nonisometric set of allowed orders.

### B. The temporal hardness alternative

Use [Bodirsky–Kára, *The complexity of temporal constraint satisfaction problems*](https://doi.org/10.1145/1667053.1667058), specifically in the form restated in [Bodirsky–Bonnet–Semanišinová, Theorem 33](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.24/LIPIcs.MFCS.2025.24.html). The finite-signature shadow is in the decidable tractable alternative, or pp-defines one of Betw, Cycl, Sep, \(T_3,-T_3,\mathrm{Dis}\). Here and below “hard alternative” means the indicated definability branch, without an assumption on P versus NP.

The last three predicates are impossible in a strict shadow. Each is nonempty, allows no injective triple, and has no equality of a fixed pair true throughout the predicate. In a pp definition, first merge the syntactic equality classes. No two free positions can have merged. Split ties between all remaining variables of any satisfying assignment into consecutive distinct points, which cannot affect any atom since every non-equality atom requires pairwise distinct arguments. This would yield an injective triple. Each of the first three predicates has more than one order and no adjacent swap preserving membership: Betw consists of the two mutually reversed orders; Cycl comprises the cyclic rotations of an oriented triple; Sep requires alternating membership in its two specified pairs. By Part A, using only \(<\) plus that pp definition, we get B in the temporal shadow. Hence §6 gives EqSign there, on arbitrary comparisons.

### C. Sparse-chain simulation of the sign gate

Let \(\Phi(X,Y,U,V)\) be a temporal-shadow pp definition of
\[
 X\ne Y,\quad U\ne V,\qquad [X<Y]\ne[U<V].
\]
Take the EqSign definition with the last comparison reversed. Merge syntactic equalities, keeping these four variables distinct as formal variables; a satisfying injective quadruple exists. Write the conjunction of non-equality atoms as C, an indexed occurrence list with arities \(r_C\) (using \(C\) also for a single occurrence). No occurrence repeats a variable. Set
\[
 M=1+\sum_C r_C\,r_C!.
\]
For each variable w of the formula, including the former free variables, take a fresh increasing chain of anchors
\(a_{w,1}<\cdots<a_{w,M}\).
On the actual graph terminals a,b,c,d impose
\[
 a_{X,M}<a,\qquad b<a_{Y,1},\qquad a_{U,M}<c,\qquad d<a_{V,1}.
\]
For every occurrence \(C(w_1,\ldots,w_r)\), every permutation \(\rho\) of its positions, and each choice \(1\le i_0<\cdots<i_r\le M\), take a fresh graph occurrence \(R(z_1,\ldots,z_r)\) with that shadow C, and impose
\[
 a_{w_{\rho(j)},i_{j-1}}<z_{\rho(j)}<a_{w_{\rho(j)},i_j}
 \qquad(1\le j\le r).
\]
These z-tuples are disjoint in their variables from each other and the anchors. A shadow \(<\) uses \(<\) itself, and a shadow \(\ne\), if used, can take E. This is a finite pp formula over the original expansion.

At each cut i, sort **all** w by their anchors \(a_{w,i}\), breaking ties arbitrarily into a strict total order. An occurrence of arity r cannot fail on \(r+1\) different cuts with the same induced order \(\rho\): for exactly those selected cuts the graph occurrence above forces, at every joining cut,
\[
 z_{\rho(j)}<a_{w_{\rho(j)},i_j}
     \le a_{w_{\rho(j+1)},i_j}< z_{\rho(j+1)}.
\]
This would realize the forbidden order. Thus there is a cut at which all of \(\Phi\)'s atoms hold simultaneously. If \(a\le b\) and \(c\le d\), both comparison signs \(X<Y\) and \(U<V\) hold at every cut, impossible.

Conversely, if not both inequalities hold, choose four fresh X,Y,U,V with \(X<a,\ b<Y,\ U<c,\ d<V\) and opposite comparison signs. When \(a>b\), one may achieve \(Y<X\) by using the open interval \((b,a)\); one can always achieve \(X<Y\). The other pair works the same way. These four values admit temporal witnesses for \(\Phi\), and ties of any auxiliary variables can be split, preserving the terminal cuts. Place all chains in mutually disjoint small intervals in the witnesses' strict order. The required z-points for each occurrence can now be chosen freely inside their prescribed intervals, with a permitted graph diagram at the order of that occurrence. Different z-tuples impose no common graph bits and no edges to the old terminals. The finite extension property realizes the whole diagram.

We have therefore pp-defined exactly \(\neg(a\le b\land c\le d)\), without edge obligations, even for coincident terminals. The two reversed calls in §7B recover EqSign. In particular **every strict-shadow hard alternative transfers to pp-\(K_3\)** in the graph expansion, not merely to a many-one reduction, without requiring affine fibers. This statement also applies after adding finitely many injectively supported pp-defined predicates in the expansion and taking their actual order shadows.

## 10. Full fixed-direction affine criterion with omitted orders

Assume now the setting of §1 except that each nonempty R has an arbitrary nonempty set of feasible orders \(O_R\); on precisely these orders equation (1) applies, with nonempty solution set and common \(A_R\) for that R. Evaluate right sides only on \(O_R\). A position pair is **mobile in R** if both its orientations occur in \(O_R\). The following is an effective P / pp-\(K_3\) test.

* If the temporal shadow is in its hard alternative or some \(O_R\) is not isometric, apply §9.
* Otherwise if a multiple circuit has nonconstant right side, or a singleton circuit is not a function of its own orientation, apply §4.
* In the remaining cases, if there is any nonconstant singleton anywhere **and** any multiple circuit anywhere containing a mobile pair of its relation, apply §5.
* All remaining cases are polynomial.

For the second line, a geodesic inside \(O_R\) between two differing values gives an adjacent flip changing the right side. In the singleton case use orders agreeing on its own pair, so no shortest path flips that pair. In the third line the nonconstant singleton gives L exactly as in §5, since both orientations of its pair are possible. Choose the mobile pair as e and another circuit member as f. A permitted geodesic reversing e contains an adjacent flip of e. In §5 restrict to the common comparisons of that adjacent flip; both orders still have full parity projection by §2.

For the polynomial alternative first run the preliminary step in §2. If all right sides are constant, solve one GF₂ system plus the separate temporal shadow instance, including the named precedence requirements. Otherwise every pair appearing in any multiple circuit occurrence has a forced orientation in its own occurrence. Record all such orientations, rejecting conflicts. The singleton conditions and E,N pins impose lists of (orientation, graph bit) for each variable pair. Intersect the lists with the recorded orientations, rejecting empty lists, and add all forced orientations to the temporal instance by \(<\). On pairs occurring in multiple circuits solve the simultaneous parity system **with the residual unary bit lists**: these lists are either singletons or unrestricted, so this is still GF₂ elimination. Independently solve the temporal instance including the original shadow relations. A temporal solution may be made injective by tie splitting. For the pairs in multiple circuits the linear solution is compatible with that order by construction; on every other pair choose a surviving bit for its actual orientation. Circuit spanning proves all atoms hold. This recovers §1 when no orders are omitted, but covers genuine mixed signatures with arbitrary order restrictions.

## 11. Arbitrary varying affine fibers with a detached edge wire

Keep the injective tuples and named \(<,E,N\). Now admit any nonempty order set and on each permitted order **any** nonempty affine graph fiber \(F_{R,\sigma}\); neither row space nor right side must be fixed. Assume only that the expansion has EqEdge of §7B on disjoint increasing ports. A sufficient finite test for this wire, with the exact remaining geometries when the test fails, appears below. This section gives a P / pp-\(K_3\) classification under the wire hypothesis.

### A. Finite filtered predicates and reader tests

The state of an ordered pair \((x,y)\) of distinct variables in an injective solution is the two bits \(([x<y],p_{xy})\). A list is any subset of these four states. Start with the lists expressed by the named binary predicates and close under reversal and intersection. Also permit the universal list as the instruction to impose no predicate on an already distinct pair. For every basic R and any lists already available, form the filtered atom obtained by placing a list condition on each of its position pairs. Add its binary projections to the available lists and repeat until stable. There are only sixteen lists, and all filtered atoms form a finite family \(\mathcal F\), including the originals. Each genuine list restriction and each member of \(\mathcal F\) is pp-definable without parameters: the universal instruction is simply omitted, and all projections are from predicates already requiring distinctness. Projection here is exact on actual pairs because any two distinct ordered pairs with the same two bits are automorphic. Every nonempty fiber of a filtered atom remains affine, since at a fixed order a list is just an unrestricted bit, a pin, or infeasibility.

Test the **joint** strict temporal shadow of \(\mathcal F\) by §9, including \(<\); a hard alternative is already pp-\(K_3\). Also reject to the hard branch any nonisometric feasible order set in this family. Empty predicates introduce no extra cases. In what follows the joint shadow has a polynomial decision procedure and all feasible order sets are isometric.

Record the polarities of all adjacent readers on \(\mathcal F\): across two feasible adjacent orders differing on e, some other coordinate f is forced to q at one order and can take \(1-q\) at the other. Common pins, including a common pin on e, are allowed by the family. No restraint of any kind is placed on e's own bit other than the chosen lists. The reader is legal because both orders have actual full witnesses of the filtered predicate, and f has known order. If both polarities occur, §7B gives hardness. If any basic fixed-order circuit has cardinality at least three, or cardinality two with right side 1, NeqEdge is available by §7B, so even one reader now gives hardness. In these tests the two mixed trigger patterns suffice: the widening construction of §7B never needs simultaneous false triggers.

### B. A no-reader decomposition

Suppose there are no readers of either polarity. For any R and an adjacent permitted swap e, the projections away from e at the two orders are identical. If not, take a word v in one projection missing from the other, choose a minimal subset of coordinates already witnessing its nonextension, and pin all but one of that subset to their v-values as in §7B. Both orders remain possible and give a reader. The same argument **after pinning e** proves equality of the residual projections for each value of e common to both orders.

For affine fibers this gives a particularly simple conclusion. If the two allowed sets of e-bits are the same, their pinned residuals give identical fibers. Otherwise one side is a singleton in coordinate e. Write W for their common projection away from e. The singleton side is its singleton times W. If the other side is a different singleton, it too is a product. If it allows both bits, one of its sections is W by the pinned comparison; both nonempty sections of an affine set have equal cardinality, and both lie in W, so the other section too is W. Thus the only possible change is an **independent unary permission on the swapped pair**.

Consequently every multiple circuit and its right side are fixed throughout the feasible orders of R. Indeed at each step the non-e factor is unchanged and e is either unchanged or completely independent of the other bits in both fibers. Similarly, each coordinate's own allowed bit set depends only on its own orientation: on a geodesic preserving that orientation it never changes. This defines a binary list per coordinate. Use the following polynomial algorithm, also applicable on the filtered predicates.

Start all instance pair lists universal and intersect in any explicit named conditions. For each occurrence use the current lists to filter it and intersect its pairwise projections back into the instance lists, with the appropriate reversal of state when needed. Repeat until stable, rejecting any empty list or occurrence. There are only four deletions per unordered pair and the predicates used always belong to the finite closure. Any injective solution survives the procedure. At a fixed point, every occurrence projects to **exactly** the stored list of every pair in its scope. Take these final filtered occurrences as the new constraints. Solve their joint temporal shadow including forced orientations and all their order-independent multiple-circuit equations by separate calls, the latter to GF₂ elimination. Any pair in a multiple circuit is free as a bit at every order of that occurrence by the circuit projection (§2) and invariance of that circuit. Hence its stored list permits both bits at each allowed orientation, including in other occurrences. Set all such pairs by the linear solution. On every other pair choose a list bit for the actual chosen orientation. That bit is permitted in each occurrence at its actual order, by the own-orientation property just proved. Circuit spanning (§2) finishes the verification. The polynomial argument, once absence of readers is known, did not use EqEdge.

### C. The single-polarity case

The remaining affine possibility is that all basic fixed-order fibers have only pins and graph-bit equalities as circuit equations. They are closed under componentwise minimum and maximum, as are all filtered fibers. Suppose polarity 1 is absent. Run exactly the pair-list propagation of Part B. At a fixed point solve the temporal instance of the final filtered atoms with all forced orientations. It suffices to take an injective temporal solution by tie splitting.

For any final filtered atom and any coordinate f, being forced to 1 is constant among permitted orders with the same orientation of f. Otherwise a geodesic within that atom's shadow between the two orders leaves f fixed and has a step giving a polarity-1 reader on f. Therefore, in the selected temporal solution, a bit is forced to 1 by an occurrence exactly when the stored list at that orientation permits only 1. The equivalence uses equality of the stored list with the occurrence's pair projection at the fixed point. Choose on every pair the least bit in its list at its selected orientation. The resulting local vector is the coordinatewise least vector of the occurrence's nonempty fiber, hence belongs to the fiber by closure under minimum. All occurrences agree by construction. If polarity 0 is absent use componentwise maximum and the largest bits. This argument too does not require EqEdge, merely the stated closure and absence of the indicated readers.

### D. The finite sufficient wire test and remaining geometry

Inspect every circuit of every basic fixed-order fiber. By §7B a circuit with disjoint edges or with an increasing two-edge chain suffices for EqEdge. If none exists, each multiple circuit is a star with all its leaves above the center, or a star with all its leaves below. To see it, two incident edges \(ab,ac\) require all further edges to meet a or to equal bc. The latter possibility forms a triangle and hence an increasing chain. Leaves on opposite sides of a also give an increasing chain.

If both star orientations occur, even in separate atoms and at different order types, EqEdge again follows. At each orientation make a two-leaf test by imposing the fixed order and pinning the rest of its circuit. It compares the two star bits up to a fixed xor \(\delta_+\) for a lower center and \(\delta_-\) for an upper center. The nontested leaf-to-leaf edge may be constrained. On each old port \((u,v)\) take its own fresh \(p_u<r_u\) above all old vertices and a common fresh \(P<R\) above both sets of such points. Apply the tests along
\[
 (u,v)\longrightarrow (u,r_u)\longrightarrow (p_u,r_u)
     \longrightarrow(p_u,R)\longrightarrow(P,R).
\]
Use in turn lower, upper, lower, upper centers; place the original two leaf positions in their actual increasing order at each test. The total xor is zero. The only potentially constrained nontested triangle edges are \(vr_u,up_u,r_uR,p_uP\), all distinct and fresh relative to old pairs. The two routes meet only at the tested output pair. Other auxiliary positions of each full diagram can be filled freshly by §2. Thus equality on two old disjoint increasing ports is exact on arbitrary old diagrams. Necessity of each tested equation holds in every realization by the actual fixed-order predicate.

If this test fails, after possibly reversing the ambient order **all multiple circuits of every fixed-order fiber are lower-center stars**. In particular at any fixed order every fiber factors separately over the graph bits owned by each smaller endpoint. This is not yet an algorithm for simultaneous choices of order and bits, and absence of the above sufficient test is not a proof that no other pp wire exists.
