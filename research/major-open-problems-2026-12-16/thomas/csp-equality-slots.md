# Finite transitive slots over a pure set: a CSP dichotomy

**Theorem.** Let \(X\) be finite nonempty and \(K\le\operatorname{Sym}(X)\) transitive. Suppose \(A\) is a finite-signature relational template on \(I\times X\) where \(I\) is countably infinite. Assume:

* every permutation of the rows \(I\) and every independent choice of within-row actions in \(K\) preserve \(A\);
* every automorphism permutes the rows, and \(A\) is a model-complete core (equivalently here, every endomorphism agrees on finite sets with automorphisms).

Then \(A\) pp-constructs \(K_3\) and has NP-complete CSP or \(\operatorname{CSP}(A)\) is in P. Neither the row equivalence nor any within-row tests are assumed named or pp-definable.

This is an imprimitive setting for \(|X|>1\), not the primitive-action theorem [Bodirsky–Bodor](https://arxiv.org/abs/2501.03789). Pure matching, and more generally pure equal-size class equivalences, are among the earlier [Bodirsky–Martin–Pinsker–Pongrácz cases](https://arxiv.org/pdf/1602.05819#page=39); here the group on the slots need not be symmetric. For the structural theory of finite covers see also [Bodirsky–Bodor](https://arxiv.org/abs/1810.05657). We prove the statement under the displayed hypotheses, not for arbitrary reducts of arbitrary finite covers.

This is an independent proof of a known subcase of [Bertalan Bodor's 2021 thesis, Theorem 5.0.1](https://tud.qucosa.de/api/qucosa%3A77437/attachment/ATT-0/#page=127), which proves the dichotomy for all countable ω-categorical monadically stable structures. The wreath-product finite-slot reference structure is monadically stable by closure under infinite copies of finite structures; first-order reducts preserve monadic stability. The direct proof is included as a companion, not a novelty claim.

## 1. Reduction to the split group

The templates are oligomorphic; NP membership follows by guessing rows and slots up to renaming rows. We assume no pp-construction of \(K_3\). We use the [pp preservation theorem](https://doi.org/10.1093/logcom/exi083): nonempty relations preserved by all polymorphisms of a countable \(\omega\)-categorical template are pp-definable. Also use the finite-domain CSP theorem in its Siggers form (see [§1.1 here](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.83/LIPIcs.MFCS.2025.83.pdf)): on a finite structure with all constants, absence of pp-\(K_3\) gives an idempotent Siggers polymorphism of fixed arity, and the presence of such an operation implies polynomial time.

Write \(D(a,b)\) for distinct rows. This is a single orbit. Individual orbits are pp in our core: a tuple not reachable by an endomorphism fails some finite positive diagram about the specified source tuple, by compactness of the tree of partial homomorphisms modulo automorphisms fixing the target tuple. Intersect these tests over the finitely many other orbits. Thus any finite set of constants may be used for pp constructions: add parameters as extra coordinates constrained to their joint orbit and identified across each edge. This gives disconnected copies of the construction (and possibly isolated vertices), preserving the pp-\(K_3\) conclusion without parameters.

Increase \(K\) to the group of all actions supported on one row, independent of the row by symmetry. Its full product is present by closedness. After removing the pure row permutation from any automorphism, its slot actions \(\lambda_i\) differ only by \(K\): commute it with a pure row transposition to obtain the two differences supported on two rows. Fix one of the rows and move the other off to infinity by pure permutations; the limit realizes that difference on one row. Thus pinning every point of one reference row leaves on the other rows exactly
\[
                        K^I\rtimes\operatorname{Sym}(I)
\]
(up to renaming the remaining index set). Restrict to those other rows using the pp condition \(D(x,c)\) with a pinned point \(c\). On this domain name the orbit of a complete row enumerated in the order of its slots under \(K\), and the relation \(D\). These are pp available with the pins by the individual-orbit test applied to the concatenated tuple of pins and variables. The resulting template \(B\) has exactly the displayed automorphism group, and no pp-\(K_3\), since pp constructions with this pp domain transfer. Its endomorphisms locally agree with its automorphisms: the complete-row orbit forces one \(K\)-permutation per row, and \(D\) forces distinct image rows. An algorithm for \(B\) suffices for \(A\) by forgetting the new constraints and avoiding the pinned row, possible for every finite instance by pure permutations.

Write \([a]\) for the row of a point. We work with \(B\) throughout the proof.

## 2. A polymorphism separating rows

We claim that \(B\) has a binary polymorphism \(s\) with
\[
       D(a,a')\ \lor\ D(b,b')\quad\Longrightarrow\quad
                             D(s(a,b),s(a',b')).                         \tag{1}
\]
If not, by compactness a finite part of the positive diagram of \(B^2\) is inconsistent with some finite set of requested output \(D\)-pairs from (1). Indeed partial realizations on all finite sets would yield an infinite branch modulo the oligomorphic target group, with representatives matched by automorphisms. Choose an inclusion-minimal inconsistent list of \(D\)-requests; it has at least two by the two projections. Retain all but two, and existentially project the resulting system onto the two remaining pairs of variables. This gives a pp relation \(R(x_1,x_2,y_1,y_2)\) admitting no simultaneous \(D\) on both pairs, but with witnesses
\[
 \alpha:\ [x_1]=[x_2],\ D(y_1,y_2);
 \qquad
 \beta:\ D(x_1,x_2),\ [y_1]=[y_2].
\]
The two tuples may have other coincidences. Order each pair so that \(y_2\) in \(\alpha\) is outside the \(x\)-row, and \(x_2\) in \(\beta\) is outside the \(y\)-row.

For any binary polymorphism \(g\) set \(G(x,y)=[g(x,y)]\). For every two points \(x,t\), **either** \(G(x,\cdot)\) is constant outside row \([t]\), **or** \(G(\cdot,t)\) is constant outside row \([x]\). Otherwise choose two possible \(x_2^\beta\) outside row \([t]\) giving different \(G(x,x_2^\beta)\), and two possible \(y_2^\alpha\) outside \([x]\) giving different \(G(y_2^\alpha,t)\). Realize \(x_2^\alpha=x,\ y_2^\beta=t\). The other endpoints \(x_1^\alpha,y_1^\alpha,x_1^\beta,y_1^\beta\) can be kept fixed for all choices: use their prescribed same-row data and place any extra required rows away from the listed alternatives. The varying endpoint in each tuple is in its own row and can occupy any slot by transitivity. Applying \(g\) to \(\alpha,\beta\), the two independent choices now make both output pairs \(D\), contrary to \(R\).

A nonconstant section can be constant off at most one row. If neither direction had a globally constant section, taking three points in different rows on each axis gives a \(3\times3\) grid in which at most six cells are covered by the alternatives, impossible. Suppose \(G(x_0,\cdot)\) is globally constant. No section \(G(\cdot,t)\) is globally constant since they intersect at \(G(x_0,t)\), and \(g\) preserves \(D\) coordinatewise. If some \(G(x,\cdot)\) were nonconstant, all columns \(G(\cdot,t)\) for \(t\) outside at most one row would be constant off \([x]\). But there can be nonconstant first-direction sections only in **one** row: two from different rows would force a column constant off each of two different rows and hence everywhere. Thus there are globally constant first-direction sections in infinitely many other rows, with different constants on different rows by \(D\). No column can be constant off \([x]\), a contradiction. The dual case is symmetrical. We have proved that \(G\) depends on just one argument. Applying this also to the diagonal endomorphism shows that its output row is an injective function of that argument's row.

Every higher-arity polymorphism then acts on rows by an injective unary map on one coordinate as well. Choose a section whose output row varies with a first argument (permuting coordinates as needed, and using the nonconstant diagonal). For any two coordinatewise different-row tails, one can realize them at two values \(y,y'\) of distinct rows by independent automorphisms \(\alpha_j\) in the binary operation \(f(x,\alpha_2 y,\ldots,\alpha_n y)\). If one section has varying output row this binary operation must use the first coordinate on rows, so the two sections agree on output rows everywhere. An intermediate tail fresh in every coordinate connects the chosen section to any other tail.

This gives a uniformly continuous projective height-one clone homomorphism, assigning to each operation its unique controlling coordinate. Minors respect the assignment, and in every arity the coordinate can be read using only two fixed points in different rows: compare the all-first tuple to those with the second point in one position. By [Barto–Opršal–Pinsker, Theorem 1.8](https://www.dmg.tuwien.ac.at/pinsker/papers/doubleshrink/pinsker_doubleshrink.pdf#page=4), including projections into \(\operatorname{Pol}(K_3)\), this implies a pp-construction of \(K_3\). This contradiction proves (1).

## 3. The unsplittable equivalence and public labels

Define \(a\sim a'\) when replacing \(a\) by \(a'\) in one argument of **any** polymorphism, at arbitrary fixed values of the other arguments, never changes the output row. This is an equivalence contained in row equality, by the identity operation. It is preserved by every polymorphism: compose with an arbitrary outer test in the definition and change the inner inputs one at a time, keeping all other arguments fixed. Thus it is pp-definable by preservation. It partitions the slot set into classes \(Y=X/{\sim}\), identically in all rows.

Strengthen (1) to a binary polymorphism \(q\) which additionally separates output rows whenever \(a\not\sim a'\) and \(b=b'\), or vice versa. For a required pair of the first kind some operation with a suitable fixed context separates \(a,a'\) on rows. Feed the first input in the tested position and independent automorphism copies of the common second input to supply the desired context (the group is transitive). Use the dual substitution in the other case. Combine finitely many such witnesses and (1) with \(s\), preserving every separation already attained. Compactness gives a simultaneous operation as before. By preservation of \(\sim\) this works also when the other coordinates are merely \(\sim\)-equivalent.

Fix a row pair \(i,j\). On \(X^2\) in this cell, each graph \(y=gx,\ g\in K\), maps under \(q\) to a single full output row, in an order given by an element of \(K\), by the complete-row orbit of \(B\). The output row depends only on the two classes \(\bar x,\bar y\) in \(Y\). The induced transitive action \(\Gamma\) of \(K\) on \(Y\) is **regular**. Indeed two induced permutations agreeing at one class give the same output row on their entire graphs. They must then agree everywhere by the separation property with the first argument held fixed. Identify \(Y\) with \(\Gamma\) so the action is left multiplication. It follows that output rows are indexed injectively by
\[
                      (i,j,\bar y\bar x^{-1}).
\]
Distinct cells separate by (1), and different group elements separate at any common first class.

The **public label** of an ordered pair of points is \(\bot\) for different rows and \(\bar x^{-1}\bar x'\in\Gamma\) for slots in the same row. The public labels under \(q\) are the meet of the two input labels: identical group elements persist and any disagreement, or any \(\bot\), gives \(\bot\). Indeed for two inputs from the same cell the output row coincides exactly when \(\bar y\bar x^{-1}=\bar y'\bar x'^{-1}\), equivalently \(\bar x^{-1}\bar x'=\bar y^{-1}\bar y'\). Within one such output row the class of the result is given by left multiplication on \(\bar x\), using any one lift \(g\) of the common group element and the complete-row orbit. This uses no commutativity of \(\Gamma\).

## 4. A meet operation copying the first slots

First normalize \(q\) so its slot function \(Q(x,y)\) is independent of \(i,j\), preserves the first class \(\bar x\), and satisfies \(Q(x,x)=x\). The common table may be obtained by finite product Ramsey on the two row sets, coloring a cell by its entire finite slot table. Arbitrarily large monochromatic grids give one table for unbounded sizes. Equivalently one can build a new operation with this table and distinct output rows indexed as in §3: on any finite test the two inputs can be reindexed independently into such a grid and a pure output row permutation identifies the results. Hence it preserves every relation. For each \(\gamma=\bar y\bar x^{-1}\) choose one lift \(g\in K\), taking the identity for \(\gamma=1\). On the graph of \(g\) the slot output is \(h x\) for some \(h\in K\). Postcompose on every corresponding output row by \(h^{-1}\). This gives all the normalizations, by the class description in §3.

We show that there is a polymorphism whose public labels are still meet but whose **slot is exactly the first input slot**. Consider binary polymorphisms having the public meet rule and a uniform slot table \(F(x,y)\) returning the first class whenever the two classes agree. They include \(q\). These properties are retained in the compositions below when both input variables are used in the public meet; any \(k\) in the kernel \(K_0\) of the action of \(K\) on \(Y\) may act on a single input uniformly over all rows. The kernel is transitive within each class: transitivity of \(K\) and regularity on \(Y\) show this.

Minimize the positive integer
\[
                        |F(x,X_{\bar x})|,\qquad
                  X_{\bar x}=\{y:\bar y=\bar x\},
\]
over all such tables and all \(x\), say the minimum is \(m\) at \(F_0,x_0\). One table attains it simultaneously for all \(x\). Indeed, to shrink at a prescribed \(x\), the rank-minimizing argument must allow a \(K\)-permutation carrying \(x\) to \(x_0\), possibly moving its class. Conjugate \(F_0\) by this permutation on both inputs and its inverse on output; this is still an admissible table \(H\), now minimizing at \(x\), because the simultaneous left translation preserves all public labels. Replace the current \(F\) by
\[
                            H(u,F(u,v)).
\]
At \(u=x\) the rank drops to \(m\) and none of the other ranks can increase. Iterate over \(X\). On the diagonal this table gives a \(K\)-permutation by the complete-row orbit and the public meet rule, and it lies in \(K_0\). Undo it uniformly on the output to assume \(F(x,x)=x\).

Set \(R_x=F(x,X_{\bar x})\). For any \(u\) in the same class as \(x\), \(F(x,\cdot)\) maps \(R_u\) bijectively onto \(R_x\): indeed \(F(x,F(kx,y))\) for \(kx=u,\ k\in K_0\) cannot have rank below \(m\) on \(y\in X_{\bar x}\). Consequently for \(y\) in the same class as \(x\), putting \(a=F(x,y)\), the map
\[
                          b\longmapsto F(x,F(a,b))
\]
permutes \(R_x\). Start at \(b=x\in R_x\) and iterate \(|X|!\) times. This term still takes the meet of the two public labels (both variables occur under meet nodes), and its slot table \(P(x,y)\) equals \(x\) whenever the classes agree. Finally \(P(x,Q(x,y))\), interpreted as composition of the corresponding polymorphisms, takes public meet and returns slot \(x\) on **every** input, as desired. Below call this operation \(p\).

## 5. Solving the finite slot problems

For each basic relation, each partition of its positions into rows, and each prescribed class of every position, take the finite relation on slots \(X\) obtained by imposing exactly those data in fixed distinct rows. This is independent of the chosen row names. Include the unary class tests as well. This one finite template has polynomial-time CSP.

Indeed choose \(n\) distinct rows with every point named as a parameter. For each chosen row and class the finite slot domain \(X_y\) there is pp-definable by \(\sim\) to a representative. Take as a single finite pp domain the product of **all** these row-class sets. Name every constant of the product, equality of each individual coordinate between two product tuples, and all basic relations read on arbitrary designated coordinates of the product tuples. These are pp on the product, by projection with the named parameters. A pp-\(K_3\) for this finite template would transfer by §1. Thus the finite theorem yields an idempotent Siggers operation. By the coordinate equality tests it induces a Siggers operation separately on each row-class set. Group the resulting finite operation tables by row. As \(n\) is arbitrary and the arity fixed, sufficiently many rows have identical lists of operations to accommodate simultaneously any single basic scope (take at least the maximum arity). Their common class operations preserve every one of the finite slot relations: use different such rows for all prescribed different rows of the scope and the corresponding class coordinates. Combining these operations on the slot set gives a Siggers operation; on mixed-class arguments return any one fixed slot since the two sides of the Siggers identity use the same set of variables and sorted tests never mix classes at one position. This proves the claimed tractability by the finite theorem.

## 6. Algorithm

Keep one tentative public label per ordered pair of variables, initially \(\bot\) except for the identity on the diagonal. A group element records a requirement, \(\bot\) the absence of one. Close requirements under inversion and multiplication along paths, rejecting conflicts. For each occurrence, with variable repetitions respected, enumerate all legal local diagrams satisfying the current requirements. Reject if empty. If a pair has one and the same group label in all surviving diagrams, require it. Repeat to stability. The process is polynomial because the scopes are bounded and each new requirement fills a previously unspecified pair. All requirements are necessary.

At stability the tentative labels themselves are jointly realizable in each occurrence separately: take the meet of all its surviving diagrams using §3. They are globally realizable at the public level, since required pairs give disjoint rows with consistent group differences. Assign one actual row per component, fix a base class there arbitrarily, and obtain the other classes by right multiplication by the required differences. The slot CSP of §5 on these rows and classes is the final test.

To see completeness let a genuine assignment be given. Its rows may be coarser than the chosen ones. At each occurrence combine this assignment first with **any** local diagram realizing the tentative public labels second, using \(p\). This gives the tentative labels exactly, and still the original slots. Hence one common choice of slots, the original ones, works with the prescribed partition into rows. Their classes differ from the chosen classes by one common left translation per new row, so adjust by independent \(K\)-actions. This yields a solution of the final slot CSP. Conversely any such solution is genuine. The algorithm proves the theorem.
