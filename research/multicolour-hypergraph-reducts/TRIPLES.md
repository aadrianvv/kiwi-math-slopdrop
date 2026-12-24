# How many reducts does the random triple system have?

Research draft. A separate check of the binary case, independent of the Ramsey and gauge theorems in this folder.

## 1. The numerical issue

For the generic **unordered** 3-uniform hypergraph, with a single edge predicate, the proposed answer is **six** first-order reducts up to interdefinability. In particular it is not nine. The count $2^k+1$ for the random $k$-uniform hypergraph appears, for example, in [Pach–Pinsker–Pluhár–Pongrácz–Szabó, p. 2](https://dmg.tuwien.ac.at/pinsker/papers/randomposet/pinsker_poset.pdf#page=2), citing [Thomas, 1996](https://doi.org/10.1016/0168-0072(95)00061-5). Thomas's classification is prior work. We do not attribute a specific numerical claim to the original paper on the basis of this later citation. The discrepancy matters already at $k=3$ and we give a standalone check rather than count formal subsets of switch levels.

We use the ordinary Aldous–Hoover representation and a result of Gray about modules for infinite symmetric groups. In particular, we will not use a classification of reducts, ordered structural Ramsey theory, or a converse theorem about arbitrary, possibly nonabelian palettes.

On an infinite countable index set $\Omega$, let $E=\mathbb F_2^{[\Omega]^3}$ with the product topology. Write $C$ for its constant subspace and
$$
V=\{p:p_{xyz}=a_x+a_y+a_z\},\qquad
Q=\{p:p_{xyz}=b_{xy}+b_{xz}+b_{yz}\}
$$
for the vertex and pair spaces; all coefficients are arbitrary bits and pairs are unordered. Indices on any triple are distinct. All sums in diagrams are in $\mathbb F_2$.

**Claim.** The six reducts have the following orbit rules. For a tuple of distinct elements record the resulting triple diagram. On the same finite index set two diagrams are equivalent if and only if their difference belongs to the restriction of $P$, respectively for
$$
0,\quad C,\quad V,\quad Q,\quad V+Q,\quad E.                  \tag{1}
$$
Repeated entries simply require the same equality pattern before this test.

## 2. The translation subspace

By the usual oligomorphic correspondence it suffices to classify closed permutation overgroups $K$ of the automorphism group of the random triple system. Homogeneity gives an equivalence relation $\sim$ on labelled diagrams on each finite index set: equivalence means that some, or equivalently any, two realizing tuples are in the same $K$-orbit. The relations are invariant under relabelling and restriction. Any extension of the first diagram of an equivalent pair to a larger finite index set has an equivalent extension of the second: realize the first over its original tuple, then apply an element of $K$.

Let $P$ consist of all $p\in E$ such that for every finite index set $I\subseteq\Omega$ and every diagram $X$ there,
$$
X\sim X+p|_I.
$$
This is a closed $\operatorname{Sym}(\Omega)$-invariant subspace. We can interpret it on any countably infinite set by relabelling; restrictions to infinite subsets still qualify. By Gray's submodule theorem in the dual form recorded in [Evans–Pastori, pp. 6–7 and §4.2](https://arxiv.org/pdf/0909.0366#page=6), every such subspace is a sum of images of the incidence maps $\alpha_{j,3}$, $0\le j\le 3$: sum the values on the $j$-subsets of a triple. These four images are $C,V,Q,E$. Crucially $C\subseteq V$ and $C\subseteq Q$, by taking every vertex coefficient, respectively every pair coefficient, equal to the same bit. A triple contains an odd number of both. This gives just (1).

They really are distinct. The sum of the four triple values on $x,y,z,w$ vanishes on $Q$; on $V$ it is $a_x+a_y+a_z+a_w$, so $V\cap Q=C$. Both have nonconstant members. On a transversal cube (three disjoint pairs, one point from each) the sum of the eight values vanishes on $V+Q$ since each summand used in its definition depends on at most two choices. A single edge does not satisfy this.

What still needs proof is the central implication
$$
 A\sim B \text{ on } F\quad\Longrightarrow\quad A+B\in P|_F.   \tag{2}
$$
The closed submodule theorem **alone** does not imply (2). We may assume $P\ne E$. In particular there is a finite diagram $H$ and a distinguished triple $e$ such that $H$ is *not* equivalent to its single-bit flip at $e$: otherwise all diagrams on each index set would be equivalent.

## 3. Random extensions and conditional freedom

Fix an equivalent pair $A,B$ on finite $F$. There is a jointly exchangeable random pair $(X,Y)$ over countably many outside indices $O$, fixing the constants in $F$, such that

* $X|_F=A,\ Y|_F=B$;
* $X$ has independent fair bits on all remaining triples;
* almost surely the restrictions of $X,Y$ to every finite set are equivalent.

Indeed on $n$ outside indices sample $X$ as stated and choose any equivalent $Y$ extending $B$, using the extension property. Symmetrize by a uniform permutation of the $n$ indices. Take a diagonal subsequence of the laws on all finite initial segments and use consistency. Each requirement about finite restrictions is preserved.

For an outside set $S$ of size $s=1,2,3$, put
$$
 X_S=(X_{J\cup S}:J\in[F]^{3-s}),
$$
and likewise for $Y$. Regard this pair of vectors as the labels of a finite relational language on $O$. By [Aldous–Hoover, e.g. Crane–Towsner, Theorem 2.8](https://arxiv.org/pdf/1509.06733#page=7), each pair $X_S,Y_S$ is a measurable function of independent random blocks $U_T$ indexed by $T\subseteq S$, including a common block $U_\varnothing$. Any random ordering on a subset in that formulation is included in its own block. Indices of a set can be listed in increasing order. We need only that evaluations on equally sized sets use the same functions in these local coordinates.

**Uniformity fact.** Conditional on the proper blocks $U_T$ for $T\subsetneq S$, $X_S$ is uniform on its entire bit-vector space. At each fixed level $s$ the inputs on different $S$ are therefore conditionally independent uniform given *all* smaller blocks.

Indeed quantize each block of size $<s$ by a finite partition with at most $m$ cells, using identical local coordinates. On $n$ vertices let $Z$ be the resulting list, and let $Z_S$ be the sublist belonging to proper subsets of $S$. With base-two entropy and $d=\binom{|F|}{3-s}$,
$$
\binom ns d-O_s(n^{s-1}\log m)
\ \le\ H((X_S)_{|S|=s}\mid Z)
\ \le\ \sum_{|S|=s}H(X_S\mid Z_S).
$$
The left inequality uses independence of the unconditioned inputs and the entropy cost of the list. Each term on the right is identical and at most $d$. Letting $n$ tend to infinity gives equality to $d$ for every such finite partition, proving the assertion by approximation. Independence at level $s$ follows because the remaining blocks are disjoint. The same fact consequently permits arbitrary finite choices of **all** inputs at levels $>s$ after fixing the blocks at levels $\le s$, by sampling in increasing order.

We will freeze finitely many outside anchors and continue on the remaining infinite set, never changing $X$. For clarity, their internal blocks enter the common block; every block meeting both anchors and remaining indices is grouped with the block of its nonanchor part. Thus, e.g., $U_{\{i,x\}}$ with anchor $i$ enters the singleton block for $x$. The enlarged blocks on remaining indices are still independent, as they concatenate disjoint old blocks. We only use finitely many such steps and can take anchors first in the indexing order. The input on a remaining set $S$ still uses just its original blocks, so its conditional uniformity is unchanged. This convention also applies after earlier anchor choices.

## 4. Elimination on outside triples

Condition on all blocks of sizes zero, one and two. For each outside triple $S$, the two possible bits of $X_S$ must have disjoint conditional output supports almost surely. Otherwise a collision at a triple on an event of positive probability gives two realizations with identical output on a finite outside copy of $H$ and input differing precisely at its distinguished triple. In detail, on a conditional sample with that collision put the distinguished triple there, and set all other input bits to their prescribed values from $H$. Their conditional probabilities are positive, some output for each has positive conditional probability, and different triples use independent remaining blocks. Both resulting pairs have positive conditional probability, hence obey equivalence for almost every such sample. This contradicts the choice of $H$.

Consequently, almost surely,
$$
Y_{xyz}=X_{xyz}+p_{xyz}
$$
on outside triples, where $p_{xyz}$ depends only on proper blocks of that triple (obtain it from the conditional support). Conditional freedom of the input and restriction to outside indices show $p\in P$ almost surely: every finite input must be equivalent to its translate. We can correct $Y$ by an element of $P$ on the entire remaining domain so as to make outside triples unchanged. What matters is that this can be done while keeping the mixed outputs local in the enlarged blocks of §3:

* For $P=0,C$, use the constant itself, read on three anchors if needed.
* For $P=V,Q,V+Q$, choose outside anchors $i,j,k$, discard them after the following calculation, and, when $V\subseteq P$, use vertex coefficients
$$
a'_x=p_{ijx}+p_{ikx}+p_{jkx}.
$$
Otherwise take $a'_x=0$. For a vertex array the formula recovers $a_x$; for a pair array it adds the same constant $b_{ij}+b_{ik}+b_{jk}$ at every $x$. Thus the residual on remaining outside triples is zero for $P=V$, and lies in $Q$ if $Q\subseteq P$. When $Q\subseteq P$ use a further outside anchor $z$ for that residual $p'$ and pair coefficients $b'_{xy}=p'_{xyz}$. They generate the residual since the four-triple sum on $x,y,w,z$ is zero. Discard $z$. Extend all these coefficients by zero on vertices or pairs meeting $F$.

Each vertex coefficient depends only on the common and single-index blocks after grouping; each pair coefficient uses only blocks of its outside pair and its subsets. Therefore the corrected mixed outputs still use only the blocks belonging to their outside indices. On $F$ alone we have changed $B$ at most by a universal constant shift in $P$. All finite equivalences persist by definition of $P$.

## 5. Elimination on triples with one constant

Now condition on the enlarged common and singleton blocks. For each $J\in F$ and outside pair $x,y$, different input bits $X_{Jxy}$ must have disjoint conditional supports of the corresponding corrected output bit. To see this, restrict to $\{J\}$ and outside vertices and place $H$ with one point of its distinguished triple at $J$. Other components of the vector $X_{\{x,y\}}$ are invisible on this restriction. For each other pair prescribe the visible input and choose any simultaneous possible output, using independence of pair blocks. The outside triples can then have *any* desired input with positive conditional probability, and their outputs are identical to their inputs. Thus any overlap again realizes the two forbidden inputs with the same output. All these arguments about positive conditional probability concern finite patterns, so null exceptional events can be discarded simultaneously.

It follows that the shift on $Jxy$ is $q_J(x,y)$ depending only on the common and singleton blocks at $x,y$. Given the smaller blocks all visible inputs on $\{J\}\cup O$ are possible. Thus the array equal to $q_J$ on triples through $J$ and zero on outside triples lies in $P$ there.

Its possible forms are explicit:

* For $0,C$ it is zero.
* For $V$ it is a constant $c_J$ on the star of $J$ since vertex coefficients giving zero on all outside triples vanish there.
* For $Q$ it has the form $d_{Jx}+d_{Jy}$ by the four-triple identity.
* For $V+Q$ it has the form $c_J+d_{Jx}+d_{Jy}$. Indeed, its vertex summand restricts to $V\cap Q=C$ on outside triples, so all outside vertex coefficients are equal. The three-pair sum $q_J(x,y)+q_J(x,z)+q_J(y,z)$ is then constant, by taking the four-triple sum including $J$.

In the last two cases recover $c_J$ as the three-pair sum on three new anchors ($c_J=0$ for $Q$), and use $d'_{Jx}=q_J(x,z)$ with one of those anchors $z$. In the vertex-only case read $c_J$ on an anchor pair. Discard the anchors and regroup. Subtract the permitted vertex shifts at each $J$ and pair shifts at each $Jx$. These corrections do not interfere with each other on triples having exactly one constant. Once again the outputs on triples with two constants still depend only on the common and corresponding singleton blocks, and the change on $F$ is the restriction of an element of $P$ depending only on the common block.

## 6. Two constants and conclusion

For each pair of distinct constants $I,J$, condition on the common block. A collision of possible outputs from different bits on $IJx$ is impossible by exactly the finite witness argument: place two points of $e$ at $I,J$, prescribe all other visible singleton bits using independent singleton blocks, and fill all remaining inputs on this copy of $H$ arbitrarily, with outputs already unchanged on those triples. Thus the shift on $IJx$ depends only on the common block and is constant in $x$. The corresponding array supported on triples through $I,J$ belongs to $P$ on $\{I,J\}\cup O$ by conditional input freedom. A nonzero such array requires $Q\subseteq P$, since it is not a vertex array (evaluate first outside, then through one constant). Correct by these pair shifts. This leaves every triple off $F$ unchanged.

Finally, conditional on the common block every finite outside and mixed input pattern still has positive probability, and the corrected value $B'$ on $F$ is fixed. If $B'$ differs from $A$ on any triple, place just those three constants at $e$ and complete the rest of $H$ with outside vertices. The corresponding equivalent diagrams would be the forbidden single-bit flip. Hence $B'=A$. Since the total change on $F$ was from $P$, this proves (2).

Conversely each space in (1) really occurs. Define a permutation to be allowed when the edge discrepancy between the system and its image lies in that space. This is a closed group by invariance, additivity and compactness. For any permitted finite discrepancy choose its coefficients on that finite set and extend arbitrarily to new indices. One-point extensions of an allowed finite partial bijection in either direction can then be made by the random triple system's extension property, requesting exactly the prescribed triple bits over the old tuple. Back-and-forth realizes all such finite discrepancies. Distinct closed spaces have different finite restrictions. This proves the claim. $\square$

Thus there is no independent binary choice to adjoin global complementation once either all vertex switches or all pair switches are available. This check is about the numerical reading of the classification, not about priority for the classification itself.
