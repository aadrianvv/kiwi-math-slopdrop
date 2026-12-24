# Ordered binary phylogeny: a separation argument for the named CSP

Research draft. This concerns a **convex** (plane) order on a binary hierarchy, not an independently superimposed order. No classification of the fully unnamed case is assumed.

Let $P$ be the homogeneous plane binary leaf structure, namely the limit of finite full binary rooted leaf trees with their left-to-right leaf order $<$. The old relation $C(x;y,z)$ says $x$ is outgroup to $y,z$, including $C(x;y,y)$ for $x\ne y$. In particular $C$ and $<$ jointly determine all finite diagrams. For the homogeneous ordered structure see [Bodirsky–Jonsson–Pham, Proposition 3 and Theorem 9](https://arxiv.org/pdf/1503.07310#page=12). Amalgamation here uses the binary bound: interleave the two sides' vertices on each common skeleton edge and its upper stem, retaining each new side branch on its prescribed side. At shared binary branchpoints both directions are already occupied. A finite bound follows from the unordered binary bound, the order axioms and convexity of clusters, all tested on boundedly many leaves. In any finite plane diagram we may enlarge a leaf to a full subtree of arbitrary finite height; likewise arbitrarily many exterior leaves can be added on either side of a finite clade. All constructions below are on finite plane diagrams and their extensions.

**Theorem.** Let $A$ be any finite-signature parameter-free FO reduct of $P$ for which $C$ and $<$ are pp-definable. Then $\operatorname{CSP}(A)$ is in P or NP-complete. There are no further assumptions on the mixed FO relations, including arity, disjunctions and equality alternatives.

## 1. Algebraic input and directed root words

Name the pp predicates. Endomorphisms are locally old automorphisms since they preserve the order and the outgroup of every distinct triple. Thus $A$ is an $\omega$-categorical model-complete core; tuple orbits are pp, by the finite positive diagram argument (if a tuple satisfies all pp conditions of another, take the finitely branching tree of homomorphic images of successive finite initial diagrams, modulo automorphisms fixing the target tuple, to obtain an endomorphism, then separate the finitely many competing orbits). A pinned pp interpretation of $K_3$ gives NP-hardness by guarding shared pins with their tuple orbit. NP membership uses one finite ordered leaf tree on the equality partition of the variables. In the remaining case [Barto–Pinsker, Corollary 4.4](https://arxiv.org/pdf/1602.04353#page=12) gives an actual six-ary polymorphism $s$ with
$$\alpha s(x,y,x,z,y,z)=\beta s(y,x,z,x,z,y)$$
for unary endomorphisms $\alpha,\beta$. These preserve both the rooted types and the order. We do not use 2-transitivity or a binary injective polymorphism.

For a nonempty parameter-free pp relation $R$ let $S(R)$ be the possible **directed** root words of member tuples together with the two constant Boolean words: at the actual first split of the tuple's distinct entries, assign 0 to its left part and 1 to its right part. No permission to interchange children is implicit.

Consider any $k$-ary operation $f$ preserving $C$ and $<$, on a product of finite plane leaf trees with nontrivial roots and at least two points in each child. The image has a nontrivial root. Its output digit is constant on each input child cell $c\in\{0,1\}^k$: for two representatives compare both to a single tuple in the coordinatewise opposite cell, using $C$ in each lane including repeats. This yields a nonconstant Boolean digit map $M$. It is monotone, since for $c\le d$ one can compare representatives of the two cells strictly in every coordinate, also when a digit is unchanged. For the product $U^6$ of one common tree and $s$, this $M$ cannot be a dictator. If it read just one slot, both Siggers words would span the same actual root but induce different root partitions on $U^3$, since the indicated slot reads different variables. Their images after old embeddings must agree, a contradiction.

Any nonconstant monotone Boolean nondictator has an AND or OR restriction with other slots fixed. If a minimal true support has at least two elements, leave two of its positions free, fix the others in the support to 1 and those outside to 0. Otherwise choose two different singleton true supports and fix all other positions to 0. Apply this to $U^6$ large enough that each root child fits arbitrary full witnesses of $R$. Put witnesses for two desired words into the two free lanes, and arbitrary witnesses concentrated in the fixed children elsewhere. Constant words use concentrated whole witnesses. The output of $s$ has the coordinatewise AND or OR word at the ambient image root. If nonconstant, that is also its actual root word. Thus $S(R)$ is closed under meet or join. The same choice works for any fixed finite catalogue of nonempty pp relations by first choosing one sufficiently tall $U$.

## 2. Independent dominance boxes

For any $f$ as above, in any $k$ prescribed sufficiently tall complete plane input trees one can select full plane subdiagrams $X_1,\ldots,X_k$ of any required fixed height and a lane $j$ such that any list of inputs in this product, **injective on its $j$th list**, gives a list of outputs with exactly that list's old plane type. Other lanes may have repetitions. Call this a box dominated by $j$.

For completeness, label a product of internal nodes, each at least two levels above the leaves, by the essential coordinate set of the Boolean output digit map on the product of their entire descendant leaf sets. Independently thin each tree to a strong subtree so the label is constant over the whole Cartesian product of selected nodes. This is the finite product of ordinary node Ramsey for full binary trees: the latter follows from finite Milliken by colouring height-two strong subtrees by the colour of their root and dropping the last level of a monochromatic tree; see [Dodos–Kanellopoulos–Tyros, Theorem 5](https://arxiv.org/pdf/1105.2419#page=8). For the product, first predetermine the first $k-1$ finite sizes sufficient by induction. Homogenize the last tree with its colours the finite vectors indexed by **all** node tuples in those first trees; now thin the first trees by induction. Sizes may be very unequal. Heights need not be synchronized. A strong subtree keeps at each new split one descendant in each original child direction.

If two slots $i,j$ were essential, take a sensitive edge in $j$ and shrink the $i$ node into its selected child with the fixed $i$ digit of that edge. The two endpoint digits are still realized so the same output root is spanned, but the new $i$ digit cannot affect that root. This contradicts constancy of the label. The common singleton therefore determines the output digit identically (not by reversal, by monotonicity). Choose original leaves below terminal selected nodes. At the least common ancestor of two or three distinct $j$ entries, retaining the selected roots for the other lanes, the actual output digits reproduce their order and outgroup. This proves the assertion.

## 3. Lower-child imposition and the gap law

Fix a nonconstant admitted word for $R$, with left part $T$ and right part $T^c$. We want to realize any specified **injective** plane type on $T$ witnessed by the projection $R|_T$, keeping this word. Its full extending witness need not have that word or be injective outside $T$. Assume for contradiction that this is impossible.

Call a leaf exterior below a finite set if it is lower in order and outgroup to every pair in the set, with the analogous meaning above. All inequalities between input cones used in the next argument can be realized by disjoint ordered subtrees of a finite diagram.

**Gap law.** Take any sufficiently large box $X$ dominated by slot $j$ for $s$; each selected subtree has height at least the arity of $R$. Take two columns $x,z\in P^6$ satisfying:
* $x_j$ is exterior below $X_j$, and for every $i\ne j$, $x_i$ is exterior above $X_i$;
* every $z_i$ is exterior above $X_i$.

Then $s(x)<s(z)$.

Suppose instead $s(z)\le s(x)$. Choose comparison column $a$ and high boxes $Y_i$ as follows:
* $a_j$ is exterior above $X_j$ and strictly below $z_j$. Set $Y_j=X_j$.
* For $i\ne j$, choose $a_i$ strictly above $X_i$ but below both $x_i,z_i$. Choose a full $Y_i$ tall enough for the entire tuple, exterior above $X_i,x_i,z_i,a_i$, so each of these lower points is an outgroup to every pair in $Y_i$.

These are finite extensions: for $a_j$ insert a new leaf just to the left of $z_j$ in its own small subtree, and use the analogous insertion to the left of the lower of $x_i,z_i$ for $a_i$. In particular every $a_i$ is exterior to the corresponding $Y_i$. For **all** columns $u\in\prod X_i$ and $v\in\prod Y_i$ the order comparisons are
$$s(u)<s(a)<s(z)\le s(x)<s(v).$$
Indeed $u<a<z$ and $x<v$ coordinatewise. For any two $u,u'$ the comparison $C(x_i;u_i,u'_i)$ holds in every lane, so $s(x)$ is outgroup to $s(u),s(u')$. Since $s(v)>s(x)$, the same outgroup statement holds with $s(v)$ in place of $s(x)$ by convexity of the cluster of $s(u),s(u')$. For any two $v,v'$ we have $C(a_i;v_i,v'_i)$ in every lane, so $s(a)$ is outgroup to $s(v),s(v')$. Every $s(u)<s(a)$ is therefore also outgroup to that pair. These two tests and the order give exactly a separated left-right split between the image of the lower box and the image of the upper box. **No dominance assumption on the upper box is used.**

In lane $j$ put a full witness extending the required $T$ type entirely in $X_j=Y_j$. In each other lane place a witness of the admitted word with its left part in $X_i$ and right part in $Y_i$. This is legal because the latter two sets are separated plane clades. The outputs have the prescribed root word and by lower-box dominance have the required type on $T$, a contradiction. This proves the gap law.

## 4. The gap law contradicts the Siggers identity and the outgroup predicate

First a box of §3 whose $j$th cone is strictly to the right of all the other cones, separated from them, cannot have dominant lane $j$. Suppose it did. Choose leaves $l,h$ such that $l$ lies exterior above each $X_i$ for $i\ne j$ but exterior below $X_j$, and $h$ lies exterior above every $X_i$. Such $l$ may be inserted as the immediate left sibling of the clade spanning $X_j$, with each other cone entirely outside that clade. Write
$$L(x,y,z)=(x,y,x,z,y,z),\qquad R'(x,y,z)=(y,x,z,x,z,y).$$
The variables at slot $j$ are different. Let $P_0$ assign $l$ to the variable read by $L_j$ and $h$ to both remaining variables. Let $P_1$ assign $l$ to the variable read by $R'_j$ and $h$ to both remaining variables. At lane $j$ the left word thus compares $l$ then $h$, while the right word compares $h$ then $l$. At every other lane **both** values $l,h$ are exterior above the corresponding cone, even at repeated occurrences of the distinguished variables. The gap law gives
$$s(L(P_0))<s(L(P_1)),\qquad s(R'(P_1))<s(R'(P_0)).$$
This contradicts the equality of the two word maps after the increasing embeddings $\alpha,\beta$. Here $R'$ denotes a word, not a relation.

Now arrange a finite plane diagram with disjoint clades
$$L_0\ <\ I\ <\ M\ <\ J\ <\ P_0'\ <\ H$$
in this order, with the first five entirely in the left child of its root and $H$ the right child. Make $I,J$ large enough for the following independent thinnings; denote single representatives of $L_0,M,P_0',H$ by $l,m,p,h$, respectively. Choose a box inside $I$ by §2 and let its dominant lane be $j$. In $J$ use six disjoint tall input clades with the $j$th one furthest right, and apply §2 there. Its dominant lane $k$ cannot equal $j$ by the preceding Siggers argument. All comparisons needed for the gap law are between different clades in the displayed diagram.

Use these three columns in the six lanes:
$$
\begin{array}{c|ccc}
\text{lane} & A_0 & B_0 & C_0\\ \hline
j & h & l & p\\
k & m & p & p\\
i\notin\{j,k\} & h & p & p
\end{array}
$$
In lane $j$ we have $C(h;l,p)$ by the prescribed root split. In every other lane $C(A_{0,i};p,p)$ holds by disequality. Thus $C(s(A_0);s(B_0),s(C_0))$. On the other hand $B_0$ is below the $I$ box only in lane $j$, and $A_0$ is above it in every lane, so the gap law gives $s(B_0)<s(A_0)$. Relative to the $J$ box, $A_0$ is below only in lane $k$ and $C_0$ is above in every lane, so $s(A_0)<s(C_0)$. An outgroup cannot be strictly between the other two leaves in a convex order. This contradiction proves lower-child imposition.

For upper-child imposition reverse the plane order throughout §§2–4. The reversed order is still convex, the operations and both post-embeddings preserve it, and every required realization uses only the original ordered diagram of its witness transported into the indicated clades. One does not reverse any single witness independently or require reversal to be an automorphism.

## 5. Patching both parts, without assuming a binary injection

Let $u,v$ be witnesses of the same nonconstant directed root word, with $u$ giving a prescribed injective type on the upper part, $v$ giving one on the lower part, as obtained in §§3–4. Choose a tall left clade and a tall right clade meeting at a new common root. Inside the right clade take a dominant product box for $s$, with dominant slot $j$. Inside the left clade take a three-factor dominant box for the minor $g_L(x,y,z)=s(L(x,y,z))$. It works also for $g_R(x,y,z)=s(R'(x,y,z))$ with exactly the same dominant variable, since the two output lists always have identical old plane type by the Siggers identity. Select the word in which lane $j$ does not read that dominant variable.

In the lanes of the dominant variable's group put $v$, and put $u$ in all other lanes. In the left clade choose the same lower list entry by entry within each group, using the three designated subtrees. This makes the output lower type the prescribed one from $v$. In the right clade choose each lane independently in its designated subtree, giving the required upper type of $u$ by lane $j$. Each row has its original witness type because it has the right directed root split and the two old internal diagrams. The two output parts retain their directed split by preservation of the order and of $C$ in both outgroup directions, since both parts were separated in every input row. Hence we can graft arbitrary injected projected types over every admitted nonconstant word. All statements apply to arbitrary nonempty parameter-free pp relations and projections.

This also handles forced ties despite the lack of 2-transitivity. If a nonempty pp relation has no universally equal pair of positions, it has an injective tuple. Prove this by induction on arity, trivial up to one position. A tuple with a nontrivial root split exists. Both projections on its two parts inherit the absence of universally tied pairs. They therefore have injective witnesses by induction, and the just-proved graft realizes them simultaneously. No hidden injection theorem is needed.

## 6. Decision

Use the finite catalogue of all identifications and per-atom projections of the input predicates. Reject false nullaries and empty identified tables, and discard true nullaries. When an atom on its distinct argument variables lacks an injective witness, identify a universally tied pair in the **whole instance** by §5 and restart. When this ends all atoms and their projections have injective witnesses.

On a set of active variables $W$ take the per-atom projections to positions in $W$. For $|W|\ge2$, seek a nonconstant Boolean word whose restriction to each projected atom belongs to its $S$. By §1 all these fixed-arity relations are closed under the same meet or the same join. Use Horn or dual-Horn satisfiability, trying all ordered pairs of variables pinned to 0 and 1 for this finite Boolean test. Explicitly for a meet-closed table containing the all-ones word, the implications from any set of positions declared 1 to all positions 1 in **every** such extension describe it: any Boolean support satisfying the implications equals the intersection of the table supports containing it. The join case is dual. This is a polynomial test on fixed tables.

If no nonconstant solution exists then every actual full solution is constant on $W$, since otherwise its real plane root split gives one, including constant restrictions on monochromatic atoms. Contract all of $W$ globally and restart. Otherwise recurse on the two classes, always using the separate per-atom projections. Singletons succeed. A successful descent constructs an injective solution by grafting the two child assignments in their selected left-right order. Atoms confined to one child were checked there; crossing atoms have admitted directed words and separately admitted injective child types, so §5 applies. All contractions were forced. There are at most $N-1$ strict contractions for $N$ variables and each descent has a linear-size binary recursion tree with polynomial work per node. This proves the theorem.

## 7. Prior scope

The polynomial reconstruction of positive ordered patterns is prior work. [Yiyuan Luo, *Phylogenetic Constraint Satisfaction Problems: Satisfiability, Approximation, and Local-Global Tradeoffs*, Chapter 2, Theorems 2.1.2, 2.1.5 and 2.2.1](https://escholarship.org/content/qt5k55d846/qt5k55d846.pdf#page=21) gives an oriented Aho algorithm for compatible ordered triplets and a linear reduction of a specified ordered rooted binary pattern to such triplets. The homogeneous ordered expansion is likewise used in the [Bodirsky–Jonsson–Pham binary phylogeny theorem](https://arxiv.org/pdf/1503.07310#page=12). Here the input template can also have arbitrary FO-defined disjunctions of ordered diagram types, with equality alternatives. The conclusion concerns all such expansions of the named old $C,<$, not just exact patterns. The ordered reconstruction problem itself is not claimed as a new result.
