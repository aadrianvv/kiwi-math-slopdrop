# Permutation modules from least supports: reconstruction, exact lengths and injectives

Research draft. Proposed proof, pending independent review.

## 1. Statement

Let $H$ be an extremely amenable oligomorphic permutation group on a countable set $D$, with the pointwise convergence topology. Write $H_S$ for the pointwise stabilizer of $S$. The ordinary **least-support** hypothesis is
$$
\langle H_S,H_T\rangle=H_{S\cap T}
\qquad(S,T\subset D\text{ finite}). \tag{1}
$$
This is equivalently intersection of finite supports for all smooth $H$-sets [BKL, Definition 4.11 and Theorem 9.3]. A support of an element is a finite set whose pointwise stabilizer fixes it, and smooth means every element has some support. The subgroup on the left is already open (it contains $H_S$), hence closed. Thus even a formulation with closure of the generated subgroup gives (1).

**Theorem A.** Under (1), for every field $F$ and every orbit $O$ of finite tuples, the ordinary permutation module $F[O]$ has composition length
$$
2^d,
$$
where $d$ is the number of distinct entries not fixed by $H$. The assertion still holds after naming any fixed finite set of points, with $d$ computed for the resulting group. All invariant subspaces in finite sums of tuple modules are reconstructed by joint marginal tests. The orbit modules are indecomposable injectives in the category of smooth $F$-linear representations; their simple socles, indexed by the orbits of increasing tuples of nonfixed points including the empty tuple, exhaust the simple smooth representations without repetitions.

Here $F[X]$ consists of **finite** formal linear combinations of points of $X$. A linear order invariant under $H$ exists: use extreme amenability on the nonempty compact space of linear orders on $D$, closed in the space of binary relations. Fix such an order. In particular $H$ acts on every finite invariant subset trivially, and the same order works for every subgroup. Sorted tuples and their projections below use this order. The smooth representations in the statement are discrete vector spaces with continuous $H$-action, not completed permutation modules.

This gives a sufficient hypothesis for finite length in Evans [E, Question 1.2], not a proof for all finitely homogeneous structures. No bound on relation arity or assumption of monadic NIP is used, nor any companion draft. The joint marginal tests and length formula in the generically ordered **binary free-amalgamation** setting are due to Yang–Bojańczyk–Klin [YBK, Section 8, in particular Theorem 8.14]; see also Pongrácz [P, Theorems 1.1, 2.6 and 6.1] for the arbitrary-arity free-amalgamation case. We give a different argument based on support intersections and exact coinvariants. It applies, for example, to the generic poset with a generic linear extension. The final section gives a finite category description of each finite collection of types closed under projections.

### A closure version

The following slightly more general formulation costs little extra. Discard any globally fixed points from the domain; they do not affect the group, its topology or its action on the other points. After this, let
$$
\operatorname{cl}(S)=\{a\in D:H_S\text{ fixes }a\}.
$$
This is a finite closure on finite sets by oligomorphicity, and $\operatorname{cl}(\varnothing)=\varnothing$. Assume

* $\operatorname{cl}(S\cup T)=\operatorname{cl}(S)\cup\operatorname{cl}(T)$ for finite sets;
* (1) holds for all finite **closed** sets $S,T$.

The ordinary case is included: if (1) holds without restriction and $a\notin S$ is fixed by $H_S$, then $H_{\{a\}}$ and $H_S$ together generate $H$, forcing $a$ globally fixed. Thus after discarding such points every finite set is closed.

**Theorem B.** Under these two closure assumptions the reconstruction and representation assertions of Theorem A hold using increasing tuples enumerating finite closed sets and projections to closed subsets. The length of $F[O]$ is the number of closed subsets of the closure of a tuple in $O$.

Indeed the orbit of any tuple $x$ is isomorphic to that of the increasing enumeration of $\operatorname{cl}(x)$, since their pointwise stabilizers coincide. This also handles repeated entries and the discarded fixed coordinates. For a finite set of named points, put $C$ equal to their closure and use $H_C$ on $D\setminus C$. This group is again extremely amenable, by the open subgroup theorem [E, Theorem 1.8], and oligomorphic. Its closure on $S\subseteq D\setminus C$ is $\operatorname{cl}(S\cup C)\setminus C$. Both assumptions are inherited, using (1) on the original closed sets containing $C$. In particular the length in this version counts the closed subsets in the relative domain.

## 2. Coinvariants and supports

For a smooth module $V$ write
$$
V_H=V/\langle hv-v:h\in H,\ v\in V\rangle_F
$$
for its coinvariants. We use the following elementary form of the fixed-point argument behind the Ramsey separation theorem; compare Evans [E, Theorem 1.4 and Corollary 1.5].

**Lemma 1.** For any extremely amenable group $H$, coinvariants are exact on smooth $F$-modules, for every field $F$.

**Proof.** Only injectivity for a submodule $U\subseteq V$ needs checking. Given $u\in U$ nonzero in $U_H$, take an additive character $U_H\to\mathbb R/\mathbb Z$ nonzero there. For example start on the cyclic subgroup generated by the class of $u$ and extend by divisibility of the circle group. The resulting invariant additive character of $U$ has additive extensions to $V$ by the same divisibility. These extensions form a nonempty compact subspace of $(\mathbb R/\mathbb Z)^V$, cut out by the additive identities and restriction to $U$. It is stable under $H$ and the action is continuous: in each evaluation coordinate the inverse translate of the vector is locally constant in the group variable, by smoothness. An invariant extension therefore exists. It kills every difference $hv-v$, and also every scalar multiple since $\alpha(hv-v)=h(\alpha v)-\alpha v$. Thus it kills the entire subspace of differences in $V$ but not $u$. $\square$

In particular an invariant linear functional on a submodule extends invariantly, by extending on coinvariants as an ordinary linear functional. Another useful observation is that if a finite closed set $S$ supports a vector of a tuple permutation module, then every entry in every nonzero coefficient tuple lies in $S$. Indeed its finite basis support is invariant under $H_S$, so the finite union of its entries is invariant and hence fixed pointwise by order preservation. It lies in $\operatorname{cl}(S)=S$. Conversely the union of the entries is a support, and for a module on tuples enumerating closed sets it is itself closed, by the union assumption.

## 3. The joint marginal description

Call an orbit of increasing tuples listing finite closed sets a **type**; its degree is the tuple length. Include the degree-zero type. Use finite direct sums
$$
P=\bigoplus_i F[O_i],
$$
allowing repeated types as distinct summands. A projection slot $(i,I)$ consists of a subset of positions in $O_i$ that lists a closed subset. Closedness for one tuple is equivalent to closedness for all by transitivity. There is an equivariant projection $\pi_{i,I}:P\to F[Y]$ taking a basis tuple in summand $i$ to the indicated subtuple, with image type $Y$, and other summands to zero. This includes the identity on the summand and the empty projection (total coefficient sum).

For each occurring projected type $Y$ and $y\in Y$, let
$$
\rho_y(v)=\big( [y]\text{-coefficient of }\pi_{i,I}(v)\big)_{(i,I)\ \mathrm{with\ image}\ Y}.
$$
This is a vector in one finite coordinate space per $Y$, collecting all slots **jointly**. For a submodule $U\subseteq P$ put $L_Y(U)=\{\rho_y(u):u\in U\}$, independent of $y\in Y$ by transitivity.

**Proposition 2.** For every such submodule,
$$
U=\{v\in P:\rho_y(v)\in L_Y(U)\ \text{for every projected type }Y\text{ and every }y\in Y\}. \tag{2}
$$

**Proof.** Only the reverse inclusion needs proof. Use induction on the maximum degree of the summands, simultaneously for all groups under the stated closure hypotheses. Degree zero is just ordinary vector spaces and the empty projection. Take a vector $v$ passing the tests.

**Slicing at a point.** Fix a point $a$ appearing among the nonzero terms of $v$ and put $C=\operatorname{cl}(\{a\})$. In the ordinary case $C=\{a\}$. Keep the basis tuples containing $a$, retaining the summand index and the position of $a$, and delete all entries in $C$ from each of them. Every retained tuple contained the whole of $C$. For a given summand and position, the tuples with $a$ there form a single $H_{\{a\}}=H_C$-orbit if nonempty: an element sending one to another fixes $a$. Hence the positions of all entries of $C$ are prescribed in that slice, and deletion identifies it with one orbit of increasing relatively closed tuples for $H_C$ on $D\setminus C$. This gives an $H_C$-equivariant linear map
$$
\sigma_a:P\to P_a
$$
to a finite sum of lower-degree modules, zero on tuples missing $a$. On the retained basis it is injective, with the indices just specified. In particular equal slices mean that the difference has **no** term containing $a$.

We claim $\sigma_a(v)$ passes all tests for $\sigma_a(U)$ under $H_C$. Fix a projected slice type and one tuple $b$ of that type. For every contributing slot, take the corresponding positions in the original tuple together with all the positions of $C$. They form a closed subset: the selected entries outside $C$ are relatively closed. Their projection at $b$ is the increasing enumeration $y$ of $C\cup\{\text{entries of }b\}$, the **same** for every contributing slot. The interleaving with $C$ is determined by the $H_C$-orbit. In the original slot the coefficient at $y$ counts exactly the contributing tuples of the slice: the position selecting $a$ in $y$ forces $a$ in its required original position, and the other positions select exactly the indicated entries. Thus the joint slice test at $b$ is obtained by reading coordinates of the one original test at $y$. One witness $u\in U$ matching $\rho_y(v)$ suffices for every slot at $b$. This proves the claim, including the empty slice projection, where $y$ just enumerates $C$.

By induction there is $w_a\in U$ with $\sigma_a(w_a)=\sigma_a(v)$.

**Removing all supports in the quotient.** Let $S$ be the finite union of all entries occurring in $v$. It is closed and supports $v+U$. For each $a\in S$ the union of all entries of $v-w_a$ is another finite closed support of this same class, avoiding $a$. Intersect $S$ with these finitely many supports. By (1) for closed sets each intersection still supports the class; the final intersection is empty. Hence the class $v+U$ is $H$-fixed.

The empty joint projection gives a single $w\in U$ with all summand totals equal to those of $v$. Since each basis orbit is transitive, $v-w$ has zero class in $P_H$, so $v+U$ has zero class in $(P/U)_H$. A fixed vector cannot be nonzero and have this property: its trivial span injects on coinvariants by Lemma 1. Thus $v\in U$. $\square$

## 4. Balanced modules and the exact length

For a type $Y$, let $L(Y)\subseteq F[Y]$ be the intersection of kernels of projections to all **proper closed** subsets of its positions. Use $L(\varnothing)=F$ for the empty type. Every nonzero submodule of $L(Y)$ must equal $L(Y)$: in (2) all proper tests vanish and the identity test at a tuple has a single scalar slot, with full image by transitivity. We verify nonvanishing and independence of all layers explicitly.

On a closed set $B$ write $p\preceq q$ if $p\in\operatorname{cl}(\{q\})$. It is a preorder and by additivity the closed subsets are exactly the downward closed subsets. If $B$ is nonempty, take its maximal equivalence classes for this preorder. Each class consists of points determining one another, and any proper closed subset misses at least one whole maximal class.

Fix one tuple $x\in O$ with closed set of entries $S$, and a closed subset $B\subseteq S$. We construct a vector in $F[O]$ whose projection to $B$ is nonzero and whose projection to every closed subset $B'\subseteq S$ not containing $B$ is zero. For $B$ empty take $[x]$. Otherwise list the maximal classes $C_1,\ldots,C_l$ of **$B$**; they need not be maximal in $S$. To allow for points in $S\setminus B$ that determine some of these classes, put
$$
E_i=\{s\in S:\ C_i\subseteq\operatorname{cl}(\{s\})\}.
$$
Then $S\setminus E_i$ is closed and $E_i\cap B=C_i$.

Construct successively $h_i\in H$. Require it to fix every image of every original entry in $S\setminus E_i$ under every partial choice
$$
h_{i-1}^{\epsilon_{i-1}}\cdots h_1^{\epsilon_1},
\qquad \epsilon_j\in\{0,1\},
$$
and to move $C_i$ to a fresh copy disjoint from $S$ and the previously chosen copies $h_j C_j$. To justify this, each earlier $h_j$ fixed all of $C_i$ since $C_i$ is disjoint from $E_j$. Thus the unary closure of every one of the points now required fixed avoids $C_i$, and by additivity so does the closure of their finite union. Its stabilizer has infinite orbit on each point of $C_i$, since a finite orbit would be fixed pointwise. Moving one representative to avoid a finite set for the whole class is possible: all its class-mates determine it and conversely, so a prescribed image of any class-mate permits at most one image of the representative.

Put
$$
v_B=(1-h_l)\cdots(1-h_1)[x].
$$
On projection to $B$ the result is the alternating sum of all independent replacements of the classes by their new copies: each $h_i$ fixes the earlier copies and all other original entries in $B$. These $2^l$ projected tuples are distinct, so the result is nonzero in every characteristic.

If $B'$ is closed and does not contain $B$, some $C_i$ is missed, so $B'\subseteq S\setminus E_i$. On projecting to the positions $B'$, every term after the first $i-1$ differences is then fixed by $h_i$ on this projection. The next difference makes that projection zero, and further differences preserve zero by equivariance. This proves the desired assertion. In the ordinary case each $C_i=E_i$ is a singleton of $B$ and this is simply cloning one entry at a time while fixing all other entries and earlier clones.

In particular $v_S$ is a nonzero member of $L(O)$, proving simplicity as claimed. More generally filter $F[O]$ by
$$
K_j=\{v:\pi_B(v)=0\text{ for every closed }B\subseteq S\text{ with }|B|<j\},
\qquad 0\le j\le |S|+1.
$$
Here $\pi_B$ always means the projection on the **positions** specified by $B$ in $x$. The map of all size-$j$ closed marginals has kernel $K_{j+1}$ on $K_j$ and takes values in
$$
\bigoplus_{\substack{B\subseteq S\ \mathrm{closed}\\ |B|=j}}
L(H\cdot x_B).
$$
This follows by composing projections. Its image contains a nonzero vector in each individual summand with all the others zero, by $v_B$ above. By simplicity it therefore contains every summand, even when different subsets have the same orbit type. The lengths of these layers add to exactly the number of closed subsets, giving Theorems A and B on lengths. For an arbitrary tuple not already in increasing closed form, use the orbit isomorphism of Section 1.

## 5. Injectives and simples

We prove a stronger extension assertion. If $P$ is a finite sum as in Section 3, $U\subseteq P$ is an invariant subspace, and $f:U\to F[Y]$ is equivariant, then $f$ is the restriction of a linear combination of the coordinate projections $P\to F[Y]$.

For $Y$ empty this is the extension of invariant functionals in Lemma 1, since the summand totals are a basis of invariant functionals on $P$. For nonempty $Y$ use induction on the maximum input degree as in Section 3. In degree zero the assertion is immediate: there is no nonzero fixed output since each nonempty tuple of $Y$ contains a nonfixed point and the action preserves order.

Fix $y\in Y$ and $a$ among its entries. As before put $C=\operatorname{cl}(\{a\})$. Slice the output at $a$ in its specified position in $y$, retaining just that component after deleting $C$. This is an equivariant operation for $H_C$, with target the orbit module of the remaining entries of $y$. This slice of $f(u)$ depends only on $\sigma_a(u)$: if the input has no term containing $a$, the union of its entries is a closed support avoiding $a$, which must support its image too. By the observation after Lemma 1 that image has no term containing $a$. Thus there is an $H_C$-equivariant linear map on $\sigma_a(U)$ giving this output slice.

The induction hypothesis extends this map by a linear combination of projections from $P_a$. Evaluate at the tuple obtained by deleting $C$ from $y$. By the lifting calculation of Section 3, each coefficient read in that linear combination is a coefficient at $y$ of one of the original projection slots onto $Y$. The resulting linear combination of the original projections agrees with $f$ at the coefficient of $y$ for every input in $U$. Equivariance and transitivity then imply equality on $U$. This proves the extension assertion.

In particular the Hom space between two single orbit modules has the indicated projections as a basis: they are linearly independent by evaluating on one injective tuple, where distinct subsets give distinct outputs. The endomorphism ring of $F[Y]$ is $F$, so it is indecomposable.

The extension assertion implies injectivity in the **whole smooth category**. First let the domain be a submodule of a possibly infinite direct sum of orbit modules. Allow unknown projection coefficients separately for each input summand (finitely many per summand). The equations asserting agreement on the submodule, one per vector and output coefficient, involve finitely many unknowns each. Every finite subsystem is solvable by restricting to the finite input summands involved and applying the finite assertion to their intersection with the submodule. Hence all the equations are solvable: the assigned right sides define a linear functional on the span of their finitely supported rows, by finite consistency, and one extends it to the entire free row space. The solution defines a linear map on the direct sum since each input uses finitely many summands.

Any smooth module is a quotient of such a direct sum. For each chosen generator take a finite support, replace it by its closure and list it increasingly. Mapping the corresponding basis tuple to the generator and translating gives an equivariant map on its orbit module. Consequently to extend a map from a submodule of an arbitrary smooth module, pull it back to the full preimage in the presenting sum and apply the just proved extension result. The extension vanishes on the presentation kernel and descends.

Every simple smooth module is a quotient of some orbit module by choosing one nonzero generator. By Section 4 it is isomorphic to some $L(Y)$. A nonzero map $L(Y)\to F[Z]$ extends to $F[Y]$ by injectivity; all proper projections kill $L(Y)$, so $Z=Y$ and the map is a scalar multiple of the natural inclusion. This proves both nonisomorphism for distinct types and that the socle of $F[Y]$ is exactly $L(Y)$.

## 6. A finite description of each collection of types

Let $\mathcal T$ be a finite set of types closed under taking the allowed projections and put
$$
I=\bigoplus_{Y\in\mathcal T}F[Y],\qquad E=\operatorname{End}_H(I).
$$
The algebra $E$ has the coordinate projections as its block bases; multiplication is composition of the corresponding selections of positions for matching summands and zero for nonmatching ones. It depends only on the finite projection data and the field.

On the category of finite-length smooth modules whose composition factors lie among $L(Y)$ for $Y\in\mathcal T$, the functor
$$
V\longmapsto\operatorname{Hom}_H(V,I)
$$
is an anti-equivalence to finite-dimensional left $E$-modules, with $E$ acting by postcomposition. Here are details. The functor is exact by injectivity. Every such $V$ embeds in a finite sum $I^n$: embed its socle there and extend; a nonzero kernel would contain a simple submodule. By the layer calculation for $I$, the cokernel is still in the category, so we obtain
$$
0\to V\to I^n\xrightarrow{q}I^m
$$
exact through $I^n$. Applying the functor gives a finite free presentation. Conversely any finite free presentation of a finite-dimensional left $E$-module has its matrix map induced by precomposition with such a $q$, because the assertion is immediate on finite sums of $I$. The kernel of $q$ gives the required object. Faithfulness follows from the embeddings into sums of $I$. For fullness, lift a homomorphism of the presented modules to the free presentations, first on the free generators and then on the relations by exactness and freeness. These maps correspond to a commuting square between the two maps of sums of $I$, with direction reversed; restriction to kernels realizes the desired homomorphism.

Every finitely generated smooth module occurs in some such finite category, by taking the finitely many supporting tuple types for a generating set and their projections. Conversely every finite-length module is finitely generated since its simple factors are cyclic. This is a description of the ordinary smooth category in finite length, not an assertion of semisimplicity.

## 7. Examples and checks on the hypotheses

### Least supports via a two-point test

One can check (1) on the following test [BKL, Theorem 9.3]. For finite $A$ and distinct $c,d$ outside $A$, the group generated by $H_{A\cup\{c\}}$ and $H_{A\cup\{d\}}$ must act transitively on $H_A c$. This gives all of $H_A$ as it contains the stabilizer of $c$ there. The test suffices by induction on $|S\cup T|$: in the incomparable case choose $c\in S\setminus T$, $d\in T\setminus S$ and take $A=(S\cup T)\setminus\{c,d\}$. The two given stabilizers generate a group containing $H_A$ by the test. Apply induction first to $S,A$ and then to $S\cap A,T$; their latter intersection is $S\cap T$.

A convenient way to move $c$ to $c'\in H_A c$ in this test is to find $d'$ in the orbit of $d$ over $A,c$ such that $c,c'$ have the same orbit over $A,d'$. Indeed the proposed generated group contains the stabilizer of $A,d'$ by conjugation. A succession of moves of this sort is also valid: once $c$ has moved to $c_1$, conjugate the stabilizers and carry along the image of $d$.

### The generic poset with a linear extension

Take the homogeneous limit of finite posets with a distinguished linear extension. Its automorphism group is extremely amenable by [KPT, Theorem 4.8 and the discussion on pp. 66–67 of the preprint]. For the two-point test use a fresh $d'$ having the same relations to $A$ as $d$, and to **both** $c,c'$ as $d$ has to $c$. This is a valid one-point extension of $A,c,c'$. In the linear order, $c,c'$ are in the same cut over $A$, so choose the location on the requisite side of both. In the poset prescribe the same lower and upper sets on $A$ as for $d$, and place both $c,c'$ below, above, or incomparable to $d'$ as dictated by $c$ relative to $d$. The lower and upper sets stay disjoint, downward and upward closed respectively, and every member of the lower set lies below every member of the upper set: for comparisons with $A$ this follows from equality of the types of $c,c'$ there, and both new comparisons use the same choice. The chosen linear order extends this partial order. Homogeneity gives the required move.

Thus the exact length formula and projection description apply to this ordered poset, which is not a free-amalgamation example. The unordered random poset is its reduct [KPT]; restricting to the ordered subgroup also gives finite length there, without asserting the same individual orbit formula for the larger group.

### Generically ordered free amalgamation

For comparison, take a homogeneous limit of a free-amalgamation class of finite relational structures in a finite language, with all linear orders allowed. Its ordered Ramsey theorem and extreme amenability are standard; see [P, Section 3] and [KPT]. For the two-point test, first take $c_1$ of the same type as $c$ over $A$ free from $c,c'$ over $A$ in the original relational language, and in the common linear-order cut. We can move $c$ to $c_1$ as above: freely amalgamate two copies of $A,c,d$ over $A,d$, so the two copies of $c$ are free over $A$. Put them in their prescribed mutual order, both on the required side of the copy of $d$. This realizes a suitable $d'$ over $A,c,c_1$. Repeat with $c_1,c'$ and the transported $d$. This verifies the hypothesis of Theorem A and recovers the free-amalgamation conclusions on marginals and length mentioned at the start. The proof of Theorems A and B did not use a free-amalgamation cog-generation theorem.

### A case with nontrivial unary closure

Consider countably many convex classes, ordered as $(\mathbb Q,<)$, each itself a copy of $(\mathbb Q,<)$. Include their class names as a separate sort, so the domain is a disjoint union of $\mathbb Q$ (names) and $\mathbb Q\times\mathbb Q$ (points). Act by increasing bijections on the names and independently by increasing bijections within the corresponding fibres. This is oligomorphic by the finite order and incidence patterns. The group is extremely amenable: the base and fibre groups $\operatorname{Aut}(\mathbb Q,<)$ are extremely amenable by ordinary Ramsey and [KPT]; the normal product of fibre groups is extremely amenable by the finite product property and density of the finite-coordinate subgroups. Indeed finite products and extensions have the property by taking the fixed compact subspace of the normal subgroup first; for this product use the finite intersection property on those fixed subspaces. The quotient is the base group.

Closure adds just the names of classes of the points present, and is additive. For finite closed sets the stabilizer is generated by the pointwise stabilizer of their names in the base, acting without changes of second coordinates, and the product of the pointwise stabilizers of the marked points in each fibre. The intersection law follows from the corresponding law for $\operatorname{Aut}(\mathbb Q,<)$ on the base and each fibre, using density of the finite-coordinate subgroup and closedness of the generated group. For $\mathbb Q$ itself the two-point test is immediate by choosing $d'$ in its prescribed cut on the appropriate side of $c,c'$. Thus Theorem B applies. For $k$ increasing distinct points in one class, the length is $1+2^k$, counting the empty closed subset and those containing the name. The ordinary least-support law on the point sort alone would fail, since each point supports its class and no global choice fixes that class.

## References

* [BKL] M. Bojańczyk, B. Klin and S. Lasota, [Automata Theory in Nominal Sets](https://lmcs.episciences.org/1157/pdf#page=29), Logical Methods in Computer Science 10(3:4) (2014), Definition 4.11 and Theorem 9.3.
* [KPT] A. S. Kechris, V. Pestov and S. Todorcevic, [Fraïssé limits, Ramsey theory, and topological dynamics of automorphism groups](https://arxiv.org/pdf/math/0305241), Geometric and Functional Analysis 15 (2005), 106–189, Theorem 4.8 and the preprint's pp. 66–67.
* [E] D. M. Evans, [Permutation modules for Ramsey structures](https://arxiv.org/pdf/2603.29606v2), Question 1.2, Theorem 1.4, Corollary 1.5 and Theorem 1.8.
* [YBK] J. Yang, M. Bojańczyk and B. Klin, [The Finite Length Property of the Rado Graph and Friends](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.82/LIPIcs.LICS.2026.82.html), LICS 2026, Article 82, especially Sections 7–8.
* [P] A. Pongrácz, [Finite-length permutation modules for free-amalgamation structures of arbitrary arity](https://hexagonmath.org/2611.00356v1), November 2026 preprint, Theorems 1.1, 2.6, 6.1.
