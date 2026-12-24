# Labelled orbit growth: a pointwise dichotomy and the spectrum below two

Research draft. Proposed proof, not externally verified. **Dependency:** [the primitive bound and ordered-chart arguments](PRIMITIVE.md) (P below), an unrefereed proposed proof, [pinned version](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/a395b0a04995a73840411536614f6ac653c09014/research/labelled-orbit-spectrum/PRIMITIVE.md).

## 1. The range of the theorem

Write $F_n(G)$ for the number of orbits on ordered injective $n$-tuples of a permutation group on an infinite set. Assume oligomorphicity: all these counts are finite. Put
$$
 \ell(G)=\liminf_n (F_n(G)/n!)^{1/n},\qquad
 W_J(z)=\sum_{j\ge1}\frac{F_j(J)}{j!}z^j,
$$
where $J$ may be finite, with no tuples above its degree.

**Theorem.** Exactly one of the following holds:

* There is a polynomial $p$, positive on the positive integers, such that $F_n(G)\ge 2^n n!/p(n)$ for every $n\ge1$.
* The sequence $(F_n(G)/n!)^{1/n}$ converges to a limit less than two.

The exact spectrum in the second case is countable. It consists of zero and
$$
 \rho_J^{-1},\qquad W_J(\rho_J)=1,\qquad W_J(1/2)<1,
 \tag{1}
$$
for the list below. The root means the unique positive root within the interval of convergence. For each nonzero limit $c$ in this case one also has $F_n(G)\ge c^n n!/p(n)$ for some such polynomial.

The list, to which the filter $W_J(1/2)<1$ is to be applied, is:

1. Every nonempty finite transitive permutation group.
2. The five countably infinite closed highly homogeneous (HH) groups.
3. The rank-three constructions of §§3–4: equivalence classes with a 2-transitive group $K$ inside each class and a 2-transitive group $Q$ on the classes, each of degree at least two and finite or closed HH, with at least one infinite. Finite decorations describe the permitted correlations. There are only finitely many choices up to conjugacy for fixed $K,Q$, with explicit finite prescriptions and orbit series given there.

Thus the description does not quantify over arbitrary oligomorphic actions or arbitrary closed subgroups to test realizability. The final inequality is a real-number condition, not a claim about an exact transcendental comparison algorithm. For example, using just full wreath products in item 3 would ignore permitted dependencies: circle orientations in different classes can be reversed in tandem rather than independently.

These are results on the **labelled** questions of [Cameron, Oberwolfach Report 37/2007, p. 2231](https://publications.mfo.de/bitstream/handle/mfo/3023/OWR_2007_37.pdf?isAllowed=y&sequence=1#page=59). We make no general assertion of convergence at or above two. The structure proof includes three issues which the radius heuristic by itself does not resolve: lifting actual supported actions on fibres, bounding the depth of their possible nesting, and obtaining a polynomial lower bound even at the endpoint.

## 2. Local actions in a slow group

In the first half of the proof suppose $G$ is *slow*, meaning the first alternative of the theorem fails. By P §§1–2 take the set $M$ countably infinite and $G$ closed. Use $G[S]$ for the permutations supported on $S$ (fixing the complement pointwise), viewed also as a closed group on $S$. Write $G_a$ for the pointwise stabilizer of a finite parameter tuple. In the structure naming all tuple orbits, a relation is parameter-definable iff invariant under such a stabilizer. We recall the exact inputs from P:

* $L=\ell(G)\le2$. Slowness passes to open subgroups and induced actions on infinite invariant subsets and quotients, also to their closures. A lower bound at a fixed exponential base times factorial up to polynomial losses for an open subgroup transfers to $G$ by P (2).
* By [Bodor–Braunfeld–Hanson, Facts 3.3, 3.17, Theorem 3.6, Lemma 3.19](https://arxiv.org/pdf/2509.12656#page=6) and [Simon, Fact 2.6](https://arxiv.org/pdf/1810.06531), a countable closed oligomorphic action of finite lower rate is either monadically stable (entire series and, in infinite degree, a nonidentity finitary permutation) or it has an ordered chart. A chart comprises an open subgroup $H$, an $H$-invariant domain $X$ of individual points, and an invariant preorder with fibres $B_v$ indexed by an infinite transitive linear order $V$. The chart may be obtained with domain a single orbit over a finite tuple. We refer to the fibres of one chart as siblings.
* In a chart of $G$ the action on $V$ is transitive on increasing tuples, even after fixing any finitely many points outside $X$. The group $H[X]$ also acts transitively on increasing node tuples. Each fibre $B$ has transitive, finite or oligomorphic $J=G[B]$, contained in $H$; we have $L\ge1$ and
$$
 W_J(1/L)\le1,\qquad W_J(1/2)\le1.
 \tag{2}
$$
The same estimates hold for the action on $B$ of the node stabilizer $H_v$. For each fixed arity the $J$-orbit partition on $B$ is attained by fixing finitely many real points off $B$ in $H_v$, by P §§3–4. There is no assertion yet that a single tuple of parameters works for all arities.
* By the main theorem of P every infinite primitive slow action is HH. We use the [classical HH list](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/stand.pdf#page=20): the symmetric group and the groups of dense linear order, betweenness, dense circular order and separation, the last meaning circular order up to reversal.

Write $K^+$ for the full symmetric group when $K$ is infinite symmetric, and otherwise, for infinite HH $K$, for its orientation-preserving subgroup (possibly $K$ itself).

**Normal subgroup fact.** Every nonidentity closed normal subgroup of an infinite closed HH group $K$ contains $K^+$.

For the symmetric group commute a nonidentity element with a transposition whose support it does not preserve. This gives a nonidentity finitary element, and conjugates under the symmetric group yield a 3-cycle and then all finitary even permutations, as in P Lemma 4. In an order case take a bounded nonempty open interval $I$ (a proper arc in the circular case), with endpoints in the domain, disjoint from its image under a chosen nonidentity element $g$ of the subgroup. For $u,v$ supported there in the increasing interval group, the double commutator $[[g,u],v]$ is $[u^{-1},v]$, with $[a,b]=aba^{-1}b^{-1}$. Such commutators generate a dense subgroup of the interval group. Indeed any finite increasing partial map in $I$ extends to an automorphism $a$ supported in a smaller bounded interval. Choose a shift $s$ of $I$ moving that smaller interval through pairwise disjoint successive images (identify $I$ with the rationals and take a sufficiently large translation). For $b$ the product of $s^i a s^{-i}$ over $i\ge0$ on the disjoint intervals, $[b,s]=a$. Thus by closedness and conjugacy we have all increasing interval groups. In the linear case they match any finite increasing lists. In the circular case they are transitive, and fixing a point they match any increasing lists in the order cut there, by using an arc containing both lists and avoiding the cut point. This proves the fact.

Fix now a chart fibre $B$ with $J=G[B]$. If $B$ is infinite and $J$ primitive, the closure of the action on $B$ of its node stabilizer is a primitive **slow** overgroup normalizing $J$. Hence it is HH, and $J$ is HH by the normal subgroup fact. The overgroup here matters: convergence of $W_J(1/2)$ alone does not imply slowness.

Suppose $B$ is infinite and $J$ imprimitive. It has at most two orbits on ordered distinct pairs: three would give at least nine triple orbits by the small-arity count of P Lemma 6, violating (2). Thus there is a unique proper nontrivial invariant equivalence $E$, with the same-class and different-class pairs as the two orbits. Both the action on the class set $D=B/E$ and the action of a class stabilizer on its class $A$ are 2-transitive. Denote their respective closures by $Q,K$. They are each finite or HH: apply the same normal-overgroup argument, since the node stabilizer normalizes $J$, thus preserves $E$, and the class stabilizers in the larger action are open by fixing representatives. Explicitly the larger class projection (respectively quotient projection), upon closure, is slow and contains the corresponding 2-transitive group, so is primitive, hence HH in infinite degree. Conjugating inside the appropriate class stabilizer normalizes the corresponding smaller class action, and on the quotient the same holds for the whole projection. Normality persists under closure, so the normal subgroup fact applies. In finite degree only 2-transitivity is used.

**Independent internal motions.** If $A$ is infinite, then $G[A]$ contains $K^+$. It suffices by normality to find a nonidentity element, and by transitivity on classes it suffices to do so in any one class.

If $J$ is monadically stable, a nonidentity finitary element exists in $J$. At any moved point the other points have infinite stabilizer orbits, by the rank-three description and infinite class size. Make two conjugate supports meet in just that point and take their commutator, a 3-cycle by P Lemma 4. Finitary elements preserve each infinite class, so this works.

Otherwise $J$ has finite lower rate by (2), hence its own chart over a finite tuple $b$ in $B$. As in P §6, choose a single $J_b$-orbit as domain with infinite ordered image. This is also a chart in $G$: the domain and preorder are definable there by finite-arity stabilization on $B$, and their stabilizer intersected with the stabilizers of $B$ and $b$ is open and still contains $J_b$ extended by the identity. If the fibres $T$ are singletons, their domain supports a transitive group by P Lemma 3. Its node action is primitive, so the domain either lies in a class or meets each class at most once. The second case is impossible by transitivity with exterior class-mates fixed; the first gives the desired element.

For nonsingleton $T$ the transitive $G[T]\le J$ works if $T$ lies in one class. Otherwise $T$ is a union of at least two whole classes, since a mate outside $T$ forces containment in a single class. This occurs for every sibling by $J_b$-transitivity. Then $Q$ is infinite. If it is nonsymmetric, fixing three exterior classes pointwise preserves a linear order on the remaining classes. The action of $G[T]$ on $T/E$ would preserve this order, impossible on a nontrivial finite set by transitivity, and on an infinite set by
$$
 W_{G[T]}(1/2)\ \ge\ \sum_{k\ge1}(1/2+1/8)^k>1
$$
using singleton and doubleton lifts as in P (6). Here each class has at least two points. If $Q$ is symmetric, compare classes by their strict node order inside the domain, false elsewhere. This relation is $J_b$-invariant and asymmetric on arbitrarily many disjoint pairs. The table argument of P §7 gives $2^{m^2}$ distinct $J$-orbits on tuples with repetitions of length $O(m)$, contrary to (2): prescribe swaps on $m$ disjoint pairs by density on the quotient, and append $m$ independently moved copies of $b$ to representatives of these pairs. This excludes the last case.

## 3. A finite-decoration lemma and explicit constructions

The finite-cover background here is classical. In particular [Bodor, *Structures with not too fast unlabelled growth*, §5.1, Theorem 5.2](https://arxiv.org/pdf/2507.16985#page=23), drawing on Ivanov, gives the classification of closed finite covers of HH groups via a common-coset kernel and labelled generators. We include a Ramsey derivation in the version with a prescribed finite label group and the finite tests needed for the orbit series; the finite-cover classification itself is not a novelty claim.

Keep the rank-three setting, identify the classes with a common model $A$ using elements of $J$, and put $K^+=1$ for finite $K$. By §2 and closedness, $J$ contains the product of $K^+$ independently on the classes. Each map between classes under $J$ lies in $K$ in the chosen coordinates. Hence $J$ is exactly the inverse image, inside $K^D\rtimes Q$, of a closed subgroup
$$
 P_0\ \le\ T^D\rtimes Q,\qquad T=K/K^+\text{ finite}.
 \tag{3}
$$
We label a lift of $q\in Q$ by the local actions $t_i\in T$ at **source** indices $i\in D$. The inverse image assertion follows by multiplying by the direct product. To see closedness, choose fixed representatives of $T$ in $K$, so convergent sequences in the image lift to convergent sequences after adjusting by this product. The projection of $P_0$ is all of $Q$: it is dense and is closed by compactness of $T^D$.

For finite $D$ take all subgroups in (3) projecting onto $Q$. For infinite $D$ the following argument gives a finite list for fixed $T,Q$. We give the details because allowing arbitrary hidden infinite correlations would not be a countable numerical prescription.

Choose a rational dense order $<$ on $D$ with increasing group $H_0\le Q$, using an unrealized cut to linearize the circle when appropriate. After conjugating in $T^D$ we may assume that $P_0$ contains all of $H_0$ with identity labels. Indeed, colour each increasing $k$-tuple of indices by its orbit with a chosen frame at each index: frames are elements of $T$, acted on by left multiplication by the source label, and initially all frames are the identity. There are finitely many colours by surjectivity onto $Q$ and finiteness of $T$. For a finite subset $S$ find by Ramsey a set of the same size homogeneous simultaneously for all $k\le |S|$. Transport the frames to $S$ by a lift of an increasing map. All $k$-subsets in increasing order, with the transported frames, thus belong to one orbit for each $k$. By compactness of the product of the frame sets one can do this on the whole order: each equality of two finite framed orbit colours is a closed condition depending on finitely many frames. Use these frames as the new identities. Any finite increasing map now lifts with identity labels on its domain, so closedness gives the assertion.

The kernel $\Lambda=P_0\cap T^D$ has the form
$$
 \Lambda=\{(t_i):\ t_i\in T_1,\quad t_iN \text{ independent of } i\},
 \qquad N\triangleleft T_1\le T .
 \tag{4}
$$
Indeed $T_1$ is its coordinate projection, $N$ the single-coordinate supported subgroup, both independent of the index by $H_0$. Normality follows by conjugation. For any vector of the kernel with values $a,b$ at two points, move the second to the first by an increasing automorphism supported in a bounded interval containing both. Multiplying by the inverse of the original vector gives a kernel vector supported in that interval with value $ba^{-1}$ at the first point. Shrinking the interval onto this point by order automorphisms fixing it gives a single-coordinate vector in the limit. Thus all values agree modulo $N$. Conversely the whole product of the single-coordinate subgroups is present, by closedness, proving (4).

The infinite 2-transitive possibilities for $Q$ are symmetric, betweenness, circular order and separation. In addition to $H_0$, take respectively these generators for a dense subgroup:

* a single transposition;
* a reversal;
* a circular-order automorphism which exchanges, increasingly on each, the two intervals of an unrealized internal cut;
* such a circle map and a reversal.

For the third prescription one may use increasing inverse bijections between the two open rays. These claims follow on finite lists: all transpositions are conjugate under the order group, and arbitrary cyclic shifts are obtained by placing the desired number of entries on either side of the cut, then matching the shifted list increasingly. Each displayed generator is monotone onto an interval on each of finitely many interval pieces, allowing exceptional singletons.

Any lift of such a generator $q$ can be taken to have constant label on each piece. For an increasing automorphism $h$ supported in a proper subinterval of one piece, $qhq^{-1}$ is increasing. Compare the conjugate by the lift with the identity-labelled lift of $qhq^{-1}$. Their ratio lies in $\Lambda$, is trivial off the image of the subinterval and has label $t_{hi}t_i^{-1}$ at $qhi$ (for the ratio in that order). By (4) this belongs to $N$. Any two points in an open piece can be related in this way. Thus by postcomposition with an element of $N^D$ we achieve the claim.

Finally these special lifts, the order group and (4) topologically generate $P_0$: the closed subgroup they generate has closed projection by compactness, hence surjects, and contains the kernel. This proves finiteness up to conjugacy. Conversely to form the list simply take all $N\triangleleft T_1\le T$, all piecewise constant generator labels, and take the closed generated group with (4) and the identity-labelled increasing group. This allows repetition or a larger actual kernel, which causes no problem.

**Finite tests.** In all constructions use the inverse image in (3) and require the actual class-stabilizer projection (up to closure) to be $K$ and the action on ordered pairs in different classes to be transitive. For $k$ distinct classes, write $C_k\le T^k$ for the local labels attainable while fixing the classes individually. It can depend on the ordered list; in infinite $D$ all increasing lists give the same group, with other orderings obtained by permuting coordinates. The projection test requires $C_1=T$, and for the pair test use $C_2$ on two copies of the set of $K^+$-orbits on points, finite in every case. The prescribed $K,Q$ are 2-transitive, so no other tests on the real pairs are needed.

For finite $D$ these are ordinary finite group calculations. For infinite $D$, on an increasing list of length $k$ compute the subgroup of $T^k\rtimes S_k$ generated by:

* the restrictions of the initial kernel (4);
* the labels and reordering from any possible placement of the list in the pieces of each chosen generator.

These placements require only the numbers in the pieces, with at most one in each singleton. The generated subgroup is precisely the action on the $k$ fibres, modulo the internal $K^+$, of the setwise list stabilizer. Each step can be preceded and followed by identity-labelled increasing maps for placement and return. Conversely read any word in generators step by step on the current increasing rearrangement. Inverse steps just invert such finite actions. Closure adds nothing on this finite data. Take the kernel of the induced permutation of the list to get $C_k$.

For $k\ge3$ and infinite $D$ one even has
$$
 C_k=\Lambda|_{\{1,\ldots,k\}},
 \tag{5}
$$
meaning the restriction of the **actual** kernel to the specified list. Indeed, modulo that restriction the label map from the preimage of the pointwise list stabilizer factors through a continuous homomorphism of the pointwise stabilizer in $Q$ to a finite group. Normality of the restriction inside $C_k$ follows by conjugating the kernel. Continuity follows by compactness: lifts of a sequence converging to the identity in $Q$ have a subsequence converging to the kernel, so no such sequence can have images staying nontrivial. For symmetric $Q$ this pointwise stabilizer is an infinite symmetric group. In the other cases it is a finite product of increasing dense order groups, since three fixed points rule out reversal. None has a nontrivial continuous finite quotient. For the symmetric group an open normal subgroup contains a transposition and hence all of them, a dense generating set. For the order group it contains all maps supported in some bounded interval, hence in every such interval by conjugacy; these are dense together. This proves (5), and the actual parameters of (4) can be read from $C_3$, by projection and the vectors trivial in the last two coordinates. In particular those vectors detect exactly $N$: a common coset containing the identity must be $N$. No such assertion about two classes is assumed.

**Finite relationality.** Each listed $J$ is determined by its orbits on tuples through a fixed finite length. This is immediate for finite actions and the five HH groups. For (3) let a permutation preserve all such orbits through a sufficiently large length. It preserves $E$ and induces an element of $Q$ by testing representatives (length at most four or $|D|$ in the finite case). Remove a lift in $J$. Each remaining internal map lies in $K$, again by bounded tests, since $K$ has the same finite relationality. In each class a finite tuple, of uniformly bounded length, distinguishes every possible label in $T$ by its image: use the whole class in finite degree or an orientation pair or triple if needed. For infinite $D$ test the concatenated tuples on any three classes. Their labels must be attainable while fixing those classes, hence belong to (5), and this on all triples is sufficient for membership in (4). For finite $D$ test all classes at once. In both cases membership in $J$ follows.

## 4. Orbit series and the strict threshold

The series for finite actions are polynomials. For the five infinite HH actions (symmetric, linear, betweenness, circular, separation respectively) the series are
$$
 e^z-1,\quad \frac{z}{1-z},\quad z+\frac{z^2}{2(1-z)},\quad
 -\log(1-z),\quad \frac{-\log(1-z)+z+z^2/2}{2}.
 \tag{6}
$$
These count linear or cyclic arrangements of the labels, up to reversal in the unoriented cases.

For a construction (3), let $V_t(z)$ be the exponential series for nonempty injective tuples in $A$ modulo $K^+$, counting only those orbits fixed by $t\in T$. These are:

* $(1+z)^{|\mathrm{Fix}_A(t)|}-1$ for finite $A$;
* $W_{K^+}(z)$ from (6) for $t=1$ in infinite degree;
* for a nonidentity orientation label in infinite degree, $z$ for betweenness or $z+z^2/2$ for separation.

For each $k$ choose representatives $\tau$ of the $Q$-orbits on ordered lists of $k$ distinct classes. Denote the corresponding label group by $C_\tau$. The series on exactly $k$ occupied classes is
$$
 A_k(z)=\frac1{k!}\sum_\tau
 \frac1{|C_\tau|}\sum_{(t_1,\ldots,t_k)\in C_\tau}
 \prod_{i=1}^k V_{t_i}(z).
 \tag{7}
$$
Indeed partition the tuple positions into $k$ nonempty parts and use an ordering of their classes. For a given orbit of the class list, quotient the internal choices first by the independent $K^+$ and then by the labels fixing the list pointwise; the latter step is Burnside's lemma. The $k!$ corrects for the ordering of the parts (the parts, being disjoint sets of positions, are distinguishable). Thus $W_J=\sum_k A_k$.

For infinite $D$, use (5) and the actual $T_1,N$ in (4). Put $V_h^*(z)=|N|^{-1}\sum_{t\in h}V_t(z)$ for $h\in T_1/N$. Then
$$
 W_J(z)= A_1(z)+A_2(z)+
 \frac{1}{|T_1/N|}\sum_{h\in T_1/N}
 \left(W_Q(V_h^*(z))-V_h^*(z)-\tfrac12 V_h^*(z)^2\right).
 \tag{8}
$$
Indeed the common coset is uniform and the $k$ entries are conditionally independent in that coset; $Q$ is 2-transitive. The expressions after subtraction have nonnegative coefficients.

For example, let $Q=S_2$, both classes copies of the dense rational circle, and $K$ the separation group. Allow all orientation-preserving motions independently, the swap of the classes and a simultaneous reversal. This gives the required pair transitivity. At $z=1/2$, put $a=\log 2$, $b=5/8$. Formula (7) gives $W_J(1/2)=(a+b)/2+(a^2+b^2)/4<1$, exceeding the independent-reversals value by $(a-b)^2/8$.

In all cases the series increases to infinity at its positive radius of convergence (or at infinity for entire series). For (7) with finite $D$ this follows from the term containing $V_1$ in $A_1$ and coefficientwise domination of each $V_t$ by $V_1$. In (8) the only possible earlier positive obstruction is an inner argument reaching the radius of $W_Q$, at which that summand tends to infinity. Inside those boundaries the power series converge absolutely, by nonnegativity. In particular whenever $W_J(1/2)\le1$ the radius exceeds $1/2$, and the root $\rho_J$ used in (1) exists and lies strictly inside convergence.

We can now strengthen (2) to
$$
 W_J(1/2)<1
 \tag{9}
$$
for **every** chart fibre of the slow action. By finite relationality and P Lemma 3, fix a finite exterior tuple at which the fibre orbit partitions through the determining length agree with $J$. Then the corresponding action on $B$ agrees with $J$ on *all* lengths: it contains $J$, and every element preserves the determining orbits. This is still the node stabilizer action in a chart, restricting to the open interval between the marked exterior nodes as in P §4. Consequently the fixed open subgroup for the new chart has normalized counts $F_n/n!$ dominating
$$
 u_n=[z^n]\frac{1}{1-W_J(z)}
 \tag{10}
$$
by P Lemma 2.

In fact $u_n\ge c_0\rho_J^{-n}$ for some $c_0>0$. Write $p_j=[z^j]W_J(z)\cdot\rho_J^j$; these form a probability distribution with positive first term and finite mean. The renewal recurrence for $\rho_J^n u_n$ gives a lower bound by the preceding running minimum times $\sum_{j\le n}p_j$. The product of these factors over $n\ge1$ is positive by finite mean. Thus the bound follows; the same recurrence gives upper bound $\rho_J^{-n}$. If equality held in (2) at $1/2$, (10) would contradict slowness. This proves (9) and the lower bound up to polynomial factors for $G$ with base $1/\rho_J$.

## 5. Displacement and depth of fibres

The nontrivial fibres below are the nonsingleton fibres of **all** charts. They need not be disjoint before taking maximal ones. We no longer assume their supported actions are 2-transitive.

**Displacement lemma.** Fix a chart $(H,X,V)$ and let $S$ be a set with transitive supported group $G[S]$, meeting a positive finite number of its fibres. Then $S$ is contained in a single fibre.

**Proof.** Write $I$ for the finite set of nodes met, and fix a finite parameter tuple $a$ with $G_a\le H$. If $S\subseteq X$, move $a$ by $H$ so that it misses the fibres indexed by $I$; its stabilizer is still in $H$. Then $G[S]\le H$ and its action on nodes is order-preserving with finite support, hence trivial. This proves the assertion in that case.

Otherwise let $D_0=S\setminus X$ and choose $g\in G[S]$ taking $x\in S\cap X$ to $y\in D_0$. Choose $h_i\in H[X]$ moving $I$ to pairwise disjoint copies $I_i$ missing all nodes of $a$ in $X$. Put
$$
 P_i=h_i(S\cap X),\quad g_i=h_i g h_i^{-1},\quad x_i=h_i x.
$$
Thus $g_i$ is supported on $D_0\cup P_i$, agrees with $g$ along any forward trajectory while that trajectory stays in $D_0$, and takes $x_i$ to $y$. In particular $g_2^{-1}g_1$ takes $x_1$ to $x_2$ and fixes every $d\in D_0$ with $gd\in D_0$.

Take the product $f=g_{r+2}\cdots g_3$ on fresh petals, where $r$ bounds the first positive exit times from $D_0$ under $g$ of those entries of $a$ in $D_0$ which ever exit. An exiting point goes into the fresh petal for its exit step and is untouched by subsequent factors. A non-exiting point stays in $D_0$ with its next image there too. Entries outside $D_0$ were off all these supports. Hence $g_2^{-1}g_1$ fixes $fa$ pointwise. Now $f^{-1}g_2^{-1}g_1 f$ belongs to $G_a\le H$, takes $x_1$ to $x_2$ and is trivial on $X$ off the finitely many node sets $I_1,\ldots,I_{r+2}$. This contradicts order preservation. $\square$

In particular if a parameter-definable such $S$ meets a fibre $B$ but is not contained in it, then $S$ contains infinitely many entire siblings of $B$: it meets infinitely many by displacement, and each sibling disjoint from the defining parameters is either contained or disjoint by its supported transitivity.

**Nesting lemma.** If nontrivial chart fibres satisfy $B\subsetneq C$, then $C$ is infinite, $G[C]$ is imprimitive of rank three, and $B$ is precisely a class of its unique proper nontrivial equivalence. There is no chain of three strictly nested nontrivial fibres.

**Proof.** Work with the chart of $B$. By displacement $C$ contains infinitely many whole siblings of $B$. Here are two useful obstructions:

* A set $S$ containing infinitely many whole siblings cannot support the full symmetric group. Swap two points in distinct such siblings avoiding the chart parameters, violating order preservation.
* If a whole sibling is contained in $S$ with at least three points of $S$ left over, the action of its supported group on $S$ cannot be contained in a nonsymmetric HH group. Fixing those exterior points preserves a linear order on the rest. This contradicts transitivity on a nontrivial finite fibre, or (9) on an infinite one (the $n!$ ordered patterns have series one at $1/2$).

Thus §§2–3 applied to $C$ leave only the rank-three case. Write $E$ for its equivalence and use $K,Q$ as there. If any whole sibling $B'\subset C$ lies in one $E$-class $A$, then $B'=A$. Indeed $G[A]$ is transitive since nontrivial and normal in the primitive class action. If $B'\subsetneq A$, the class $A$ contains infinitely many whole siblings, by displacement and definability ($E$ is definable with parameters by P §4). Then $K$ is infinite HH; the symmetric case gives $G[A]$ full symmetric by the normal subgroup fact, and every other case is excluded by the second obstruction.

If one such sibling is a class, none of the whole siblings in $C$ can cross classes. A crossing sibling is a union of at least two whole classes by its supported transitivity. For finite classes this is impossible by equal sibling sizes. For infinite classes the sibling which equals $A$ has HH supported group by §2, so all siblings do. An HH group cannot preserve the nontrivial restriction of $E$ on a crossing sibling.

Finally, if all the whole siblings in $C$ cross classes, $Q$ is infinite. The same quotient argument as in §2 rules out nonsymmetric $Q$ by the induced linear order. For symmetric $Q$ define a relation on classes by existence of representatives in $C\cap X$ in strictly increasing chart nodes. On classes of the whole crossing siblings this is unambiguous and asymmetric in increasing node order, regardless of any partial siblings. The relation is invariant under the subgroup of $G[C]$ fixing those chart parameters belonging to $C$ (the others are already fixed). The table argument of P §7 contradicts (2) for $G[C]$ as before. This proves the first assertion.

For a chain $B\subsetneq C\subsetneq C'$ the infinite rank-three imprimitive action $G[C]$ would be normal in the 2-transitive class action of $G[C']$. Its unique proper nontrivial equivalence would then be preserved by the latter, impossible. $\square$

## 6. Passing to maximal blocks and counting

Maximal nontrivial fibres exist above every nontrivial fibre by the nesting lemma. They are disjoint. Otherwise one meets another without being contained, hence contains infinitely many of the other's siblings. These are also maximal by conjugacy, impossible. Form the invariant partition into these maximal fibres and the remaining singletons, calling its parts *blocks*.

Every chart either lies within one block or has entire blocks as its fibres. Indeed for nonsingleton fibres the relation of lying in the same block on its nodes is invariant and hence trivial or universal by P Lemma 1. If one such fibre is properly contained in a block, that block contains infinitely many siblings by displacement, giving the universal case. For singleton fibres use the same dichotomy. If the nodes lie in pairwise distinct blocks and the blocks are nonsingletons, choose one missing the finite chart parameters and move its unique chart point by its supported group, impossible. The blocks encountered have equal size by node transitivity.

Call the block sets of charts with entire blocks as fibres *patches*. Join blocks in a common patch, and let $\mathcal C$ be the set of connected components of blocks, retaining isolated blocks. Every nonsingleton block belongs to a patch by maximality and the preceding dichotomy (use its own chart).

**Component actions.** Every nonsingleton component has an HH action on its blocks by permutations supported on their union. The closure $Q_*$ of the induced group on $\mathcal C$ has entire exponential generating function.

To see the first assertion, each patch has the needed supported action by P Lemma 3. Two patches cannot meet in a nonempty finite set $T'$ of blocks. For the first chart choose finite parameters $a$ with $G_a$ contained in its open subgroup; moving $a$ by this subgroup arrange that it misses the blocks of $T'$. Take supported permutations $g,h$ on the respective patches moving $T'$ off itself and off the blocks of $a$. The commutator $ghg^{-1}h^{-1}$ acts on blocks by $(b,gb,hb)$ for $b\in T'$. It fixes all real points off the blocks of $T'\cup gT'\cup hT'$: in the first patch outside $T'\cup gT'$, $h^{-1}$ fixes the point and $g^{-1}$ takes it to a block off the second patch, so $h$ fixes the image and $g$ restores it. In the second patch outside $T'\cup hT'$, $h^{-1}$ takes the point off the first patch, $g^{-1}$ fixes the image and $h$ restores it before $g$ fixes it. Thus the commutator fixes $a$ but moves a first-patch block out of that patch, a contradiction. Intersections, when nonempty, are therefore infinite. Along any finite connected union we have the supported HH action, successively using an infinite intersection to move the finitely many blocks of one side into the other. Every pair of finite block sets of equal size in a component is covered by such a union.

For the second assertion suppose $\mathcal C$ is infinite. The quotient is slow by representative lifting. If it were not monadically stable, pull back the ordered chart supplied by §2 to $M$, using representatives for the quotient parameters. This is a chart: the actual image of $G$ is dense in $Q_*$, so fixing finitely many components still induces a dense image in the corresponding pointwise stabilizer, transitive on the ordered nodes (to send one node to another it is enough to agree on one component representing the first node). The preimage of that stabilizer is open by fixing real representatives. The domain comprises entire components and comparison factors through $\mathcal C$, so this chart cannot lie inside one block. It would be a patch, all of whose blocks are by definition in one component, impossible. Hence the series is entire.

Let $\mathcal J$ list the supported actions $G[B]$ on blocks in nonsingleton components, up to conjugacy. This is finite since blocks containing points in a common point orbit are conjugate. Within any such component the groups are conjugate by the preceding supported transitivity. Isolated blocks are singletons. We have the coefficientwise bound
$$
 1+W_G(z)\ \preceq\ (1+W_{Q_*})\left(z+
 \sum_{J\in\mathcal J}\frac{W_J(z)}{1-W_J(z)}\right),
 \tag{11}
$$
where the right hand side is composition. Indeed on $j$ positions inside a nonsingleton component, partition the positions into $k$ nonempty parts for distinct blocks. There are at most $k!$ orbits for the block list by supported HH, absorbed by ordering the parts. After matching the blocks, internal adjustments are independently supported in each block. Thus at most
$$
 j!\,[z^j]\frac{W_J(z)}{1-W_J(z)}
$$
choices suffice. First partition the whole tuple by components and match their $Q_*$-orbit, then apply these internal bounds separately on the components. The factorial in the outer series removes the orderings of component parts. Closure does not change finite list orbits. In particular no independent global orientations, splitting of an extension, or rigid ordering of the components has been assumed.

If $\mathcal J$ is empty this gives limiting rate zero. Otherwise all $J\in\mathcal J$ satisfy (9), since each occurs on a patch. The right side converges for every positive $z<\min_{J\in\mathcal J}\rho_J$, so the upper rate is at most $\max_{J\in\mathcal J}1/\rho_J<2$. The matching pointwise polynomial lower bound was proved with (10). This proves necessity and convergence.

Conversely, the infinite symmetric group gives zero. For each listed $J$ passing the filter, take a rational dense linear order of copies of $J$, allowing all order automorphisms and the internal actions independently. The action is oligomorphic and its normalized orbit counts equal (10), by ordered partitions into occupied fibres. This proves (1) and the theorem. $\square$
