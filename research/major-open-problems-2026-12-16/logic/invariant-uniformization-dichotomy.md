# A dichotomy for invariant uniformization with $K_\sigma$ sections

This addresses [Kechris–Wolman, *Invariant uniformization*, Problem 1.13](https://arxiv.org/pdf/2405.15111#page=7). Unlike the separate countable-selection question, here one must choose a **single** value invariantly.

**Theorem.** Let $E$ be a Borel equivalence relation on a Polish space $X$, $Y$ Polish, and $P\subseteq X\times Y$ Borel with nonempty $\sigma$-compact sections and $P_x=P_{x'}$ whenever $xEx'$. Exactly one holds:

1. There is a Borel $E$-invariant uniformization, i.e. a Borel $f:X\to Y$ constant on $E$-classes with $f(x)\in P_x$ for all $x$.
2. There is a continuous embedding $\pi:2^{\mathbb N}\to X$ reducing eventual equality $E_0$ to $E$ such that for **every** $y\in Y$ the set
$$
 \{a:y\in P_{\pi(a)}\}
$$
is meager (indeed a countable union of closed nowhere dense sets).

For lightface $\Delta^1_1$ data on Baire space, (1) holds iff a lightface $\Delta^1_1$ such map exists. The argument relativizes, so the set of codes for invariant Borel pairs with nonempty $K_\sigma$ sections admitting invariant Borel uniformization is $\boldsymbol\Pi^1_1$ in the coding of Kechris–Wolman. This is a different obstruction from Miller's stronger disjoint-section criterion for countable sections: no pairwise disjointness of sections is asserted.

The alternatives exclude one another by the topological zero-one law: an invariant Borel function on $2^{\mathbb N}$ for $E_0$ is constant on a comeager set (apply the law to a countable separating base in $Y$).

## 1. A hypergraph of finite intersection failures

By Arsenin–Kunugui–Saint Raymond [Kechris–Wolman, Theorem 2.2](https://arxiv.org/pdf/2405.15111#page=11) let $K_i:X\to\mathcal K(Y)$ be Borel compact-valued maps covering $P$, so $P_x=\bigcup_iK_i(x)$. Allow empty compact values. One can take increasing finite unions. Define a Borel relation $H\subseteq X^{\mathbb N}$ by putting $(x_j)_j$ in $H$ if all its entries are $E$-equivalent and
$$
 \forall i\ \exists F\subset\mathbb N\text{ nonempty finite}\qquad
 \bigcap_{j\in F}K_i(x_j)=\varnothing .
$$
Finite compact-intersection failure is a Borel test (one may embed $Y$ in a compact metric space). A set $A\subseteq X$ is $H$-independent, i.e. $H\cap A^{\mathbb N}=\varnothing$, iff for every $E$-class $D$ some $i$, possibly depending on $D$, gives the finite intersection property for $(K_i(z))_{z\in A\cap D}$. Indeed failure for every $i$ in the same class gives a countable sequence by concatenating the finite witnesses.

An invariant selector yields a Borel countable coloring of $H$, by choosing at $x$ the least $i$ with $f(x)\in K_i(x)$. We prove the converse effectively in §2. For the ordinary Borel conclusion one can simply relativize the effective argument with a real coding the data and the coloring; one does not need the lifting of Borel colorability to effective colorability in that case.

## 2. From a coloring to an invariant selector

Work first on Baire space with $\Delta^1_1$ data. We give details of the uniformity issues.

* We may take the compact cover jointly $\Delta^1_1$ by the effective $K_\sigma$ theorem [Kechris–Wolman, Theorem 2.2(4)](https://arxiv.org/pdf/2405.15111#page=11). Even if given only individual $\Delta^1_1$ maps, one can uniformize as follows. The natural-number indices of total $\Delta^1_1$ compact-valued functions $L$ with graph of section membership contained in $P$ form a $\Pi^1_1$ set of valid codes, by the usual effective coding of $\Delta^1_1$ sets and functions (code the compact by its possibly empty pruned tree of binary cylinders; totality is an arithmetic condition on the characteristic bits for each input, with no quantified choice of a real output). Every $(x,y)\in P$ admits a valid code with $y\in L(x)$, a $\Pi^1_1$ condition on the code and pair. Choose such an index by $\Pi^1_1$ uniformization into the naturals, hence $\Delta^1_1$ choice on the $\Delta^1_1$ domain $P$. The analytic range is contained in a $\Delta^1_1$ subset of the valid codes by effective separation. Evaluate those codes and take the empty compact for the rest. In this application use compact subsets of Cantor space after the usual effective embedding of Baire space as a $G_\delta$ (e.g. $a\mapsto 0^{a_0}1\,0^{a_1}1\cdots$), so compact values have standard real codes by their trees of cylinders, and containment is the universal test on points.
* If $H$ has a Borel countable coloring then it has a $\Delta^1_1$ one. This follows directly from the proof of [Lecomte, Theorem 1.6](https://arxiv.org/pdf/0707.1313#page=8): in the notation of his Lemma 2.3, whenever $U$, the union of the $\Delta^1_1$ independent sets, is not all of $X$, his proof constructs the continuous homomorphism in alternative (b), incompatible with Borel colorability. For uniformity, when $U=X$ use $\Pi^1_1$ choice of a natural-number code for an independent $\Delta^1_1$ set containing $x$. This is a $\Pi^1_1$ relation (failure of independence for a valid code has an analytic sequence witness). A total $\Pi^1_1$-graph function into the naturals is $\Delta^1_1$, and the selected indices are themselves colors.
* We use the standard second-reflection step, as in the end of the proof of [Thornton, Lemma 3.4](https://arxiv.org/pdf/2105.04063#page=8): a lightface analytic set satisfying finite-premise closure implications and avoiding finite forbidden configurations, with $\Delta^1_1$ tests (allow auxiliary real witnesses), has a $\Delta^1_1$ superset satisfying these same rules. In particular disjoint invariant analytic sets admit an invariant $\Delta^1_1$ separator by closing under $E$ and forbidding the other analytic set.

Let $A_n$ be the uniform $\Delta^1_1$ color classes. For each $(n,x)$ choose an $i$ such that $(K_i(z))_{z\in A_n\cap [x]_E}$ has the finite intersection property. Failure is analytic, witnessed by a finite tuple. Thus we first get a $\Delta^1_1$ choice as above. Make it invariant: for each $n,i$, saturate the set where that $i$ was chosen under $E$; the resulting analytic set avoids the invariant analytic set of failures for $n,i$. Separate invariantly as above, simultaneously on the space of triples $(n,i,x)$ with the relation retaining $n,i$. Taking the first separator containing $(n,i,x)$, in increasing order of $i$, gives an invariant $\Delta^1_1$ choice $i(n,x)$.

In the compact Cantor ambient space $Z$, define
$$
 L(n,x)=\bigcap_{z\in A_n\cap [x]_E}K_{i(n,x)}(z),
$$
with empty-family intersection $Z$. These compact sets are nonempty, by the chosen property. They need not be Borel in $x$. The relation
$$
 W(n,x,s):\quad L(n,x)\cap [s]=\varnothing,\qquad s\in 2^{<\mathbb N},
$$
where $[s]$ is a binary cylinder, is analytic by compactness, with finite witnesses. It is invariant in $x$, excludes the empty string, and contains a parent whenever it contains both children. Apply second reflection with just those rules to enlarge $W$ to a $\Delta^1_1$ set with the same properties. Starting at the empty string and always taking the first nonexcluded child gives an invariant $\Delta^1_1$ point $y_n(x)\in L(n,x)$, by compactness and containment of $W$ in its enlargement.

Whenever $A_n$ meets $[x]_E$, this point lies in $P_x$ by invariance. Some color certainly meets that class. We need not decide whether a color meets the class: take the first $n$ such that $(x,y_n(x))\in P$, an invariant $\Delta^1_1$ test (points outside the embedded Baire space fail). This gives (1).

The coanalytic bound on codes follows exactly as in [Kechris–Wolman, Proposition 4.25](https://arxiv.org/pdf/2405.15111#page=42): the standing hypotheses are coanalytic on codes by Hurewicz for the $K_\sigma$ condition and the effective projection theorem for nonemptiness, and the remaining condition is existence of a $\Delta^1_1$-in-the-codes invariant selector. For arbitrary Polish spaces in the noneffective direction one may use a compact metrizable ambient space for $Y$, refining by cylinders only after a Borel representation of the compact choices; alternatively use the following direct replacement for the bit recursion. At level $j$ take a finite closed cover of the compact ambient space by sets of diameter $\le 2^{-j}$. The finite tree of choices at each level becomes a finitely branching tree of strings, cylinders replaced by intersections of the chosen closed sets along the string. The same reflection uses all finitely many children (one can instead use binary splits encoding each finite cover, padding by repetitions). Every selected path has exactly one limit. All Borel inputs can be relativized after coding $X$ by a Borel subset of Baire space; the compact-valued tests are just Borel predicates on these codes.

## 3. A continuous obstruction independent of the compact cover

Suppose (1) fails. Then $H$ has no Borel countable coloring. By [Lecomte, Theorem 1.6 and Lemma 2.1](https://arxiv.org/pdf/0707.1313#page=3), on a dense $G_\delta$ subset of $\mathbb N^{\mathbb N}$ there is a continuous homomorphism $\phi$ to $H$ from the standard hypergraph whose edges are
$$
 (s_j{}^\frown i{}^\frown\gamma)_{i\in\mathbb N},\quad j\in\mathbb N,\ \gamma\in\mathbb N^{\mathbb N}.
$$
Here $s_j$ has length $j$ and the family is dense among finite strings: every finite string has an extension among the $s_j$. Restrict further to a dense $G_\delta$ subset $C$ invariant under eventual equality of sequences of naturals, on which every $K_i\circ\phi$ is continuous relative to $C$. This is possible by continuity on a comeager subspace for Borel maps and intersecting the translates of a dense $G_\delta$ by the countable group of finitely supported finite permutations of coordinate values.

On $C$ eventual equality implies $\phi(u)E\phi(v)$: one can change any one coordinate $j$ by first changing the earlier prefix to $s_j$, using the edge at $s_j$, then restoring the prefix. Induct on $j$; all intermediate points and all members of the edge belong to $C$. Also every nonmeager relatively Borel subset of $C$ contains an edge: it is comeager on a cylinder $[s_j]$, so choose a common tail $\gamma$ from the intersection of the countably many comeager sets of tails for each next symbol.

For each fixed $y$ and $i$ the set $\{u\in C:y\in K_i(\phi(u))\}$ contains no edge, so is meager. Hence the pullback $F=(\phi\times\phi)^{-1}E$ on $C$ has meager sections: for a given $u$ take any $y\in P_{\phi(u)}$ and use invariance and the countable compact cover. It is Borel and hence meager in $C^2$ by Kuratowski–Ulam. Cover it by relatively closed nowhere dense sets $F_j$, including as $F_0$ equality of $\phi$-values, a relatively closed subset of $F$.

We build a continuous coding $\psi:2^{\mathbb N}\to C$ using consecutive finite binary blocks. For each block assign to every possible block value a finite word of naturals, all words for that block of the same length and shared across all earlier prefixes. Concatenate the assigned words. At stage $j$ impose the following requirements:

* For every existing prefix of binary blocks and every $i\le j$, reserve finitely many continuations so that the corresponding $K_i(\phi(\cdot))$ have empty intersection, robustly on the chosen cylinders relative to $C$. Indeed inside the image-prefix cylinder take an edge of the source hypergraph. Its image is an $H$-edge so supplies finite witnesses for $i$. Empty intersection of finitely many compact sets is open in the product of the hyperspaces, hence survives restricting each witness to a small cylinder by continuity on $C$. Use distinct fresh block values for the finitely many witnesses of each task, choosing a sufficiently long binary block for all tasks together. The assigned words are the required continuations, with unused choices free.
* Require every resulting cylinder to lie in the first $j+1$ open sets defining $C$ in Baire space. Require the rectangles for each pair of distinct current block values, following any two old prefixes, to miss $F_0,\dots,F_j$ relative to $C^2$.

For the second step extend the assigned words simultaneously. The open-set requirements are dense open on the spaces of continuing tails, even after prefixing any old word. For each rectangle requirement the two distinct block values have independent continuing tails. Thus relative nowhere denseness in $C^2$ and density of $C$ allow refinements of both words to meet the requirement: prefixing a fixed old word maps an unrestricted continuation cylinder homeomorphically to an open cylinder. Process the finitely many requirements successively, retaining earlier refinements by extension. Finally pad to a common positive length. All the previous compact-intersection failures persist.

This gives $\psi$ with values in $C$. If binary inputs eventually agree so do their images, hence they map into $F$. If they differ in infinitely many blocks the images avoid every $F_j$. A difference even in one block excludes equality of $\phi$-values. Therefore $\pi=\phi\circ\psi$ is a continuous injection reducing $E_0$ to $E$, hence an embedding by compactness. For each fixed $y,i$ the set of inputs with $y\in K_i(\pi(\cdot))$ is closed and has empty interior: inside every cylinder pass to a sufficiently late block boundary, then the reserved continuations have empty joint intersection. Taking the countable union over $i$ proves (2).

## 4. Why not disjointness?

For $X=2^{\mathbb N}$, $E=E_0$ and $Y=X^{\mathbb N}$ compact, let
$$
 P_x=\{y:\exists j\ y_j E_0 x\}.
$$
The sections are countable unions of compact coordinate slices. Every countable subfamily of sections has nonempty intersection: enumerate its representatives in a sequence. Yet each horizontal section is countable, so the identity embedding gives (2) and no invariant Borel selector exists. Thus for arbitrary $K_\sigma$ sections the pairwise-disjoint obstruction in Miller's countable-section theorem cannot be required, even if weakened to some countable subfamily with empty intersection.
