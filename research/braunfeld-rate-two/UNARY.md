# Unary colourings and finite covers below the binary-tree bound

Research draft. Proposed proof conditional on [Tower](TOWER.md) §§2–4 and its dependencies. No use of the compact-fibre lemma or the reduct-count result in that paper is required.

## 1. Result

For a countably infinite $\omega$-categorical structure $M$ let $u_n(M)$ be the number of orbits on unordered $n$-sets. Say $M$ is small if there is **no** polynomial $p$ with $u_n(M)\ge\beta^n/p(n)$ at all positive $n$, for the unlabelled full binary tree base $\beta=2.483\ldots$ of [Gap](GAP.md).

**Theorem.** Let $X$ be the domain of a small structure, and $G$ its automorphism group. Let
$$
 \pi:\widetilde X\longrightarrow X
$$
be a surjection with nonempty finite fibres. Let $\widetilde G$ be a closed permutation group on $\widetilde X$ preserving the fibres as a family and inducing $G$ on $X$. Colour $\widetilde X$ arbitrarily and suppose the colour stabilizer $\widetilde H$ in $\widetilde G$ is oligomorphic. Then $\widetilde H$ contains the group of a finite-height ordered template, allowing finitely many dense colours at each dense branching. In particular
$$
 f_{\widetilde H}(n)\le C^n
$$
for some finite $C$, where $f$ counts unordered set orbits. The action even has a binary homogeneous Ramsey expansion, and its finite configurations under restrictions of its permutations are well-quasi-ordered with labels from any well-quasi-order.

In particular take $\pi$ to be the identity. **Every $\omega$-categorical unary expansion of a small structure has at most exponential orbit growth.** For several predicates the colouring is by complete unary patterns; there are only finitely many if the stabilizer is oligomorphic. The assertion here does not require the resulting exponential base to be small. Even on the rational order one may take arbitrarily many dense colours.

Compare the conjecture of Braunfeld recorded in [Bodor, AAA102 slides, p. 60](https://www.math.u-szeged.hu/aaa102/Slides/Bodor%2C%20Bertalan2.pdf#page=60) and [SSAOS 2023, p. 56](https://www.math.sk/ssaos2023/slides/Talk_Bodor_Bertalan.pdf#page=56), about this closure for *all* structures of at most exponential growth. This paper addresses the stated initial range and arbitrary finite covers thereof, **not** that general conjecture. For finite covers of reducts of the rationals compare [Bodor, §5](https://arxiv.org/pdf/2507.16985). The local linear-order input is the elementary direction of the [Mwesigye–Truss classification of countably categorical coloured linear orders](https://doi.org/10.1002/malq.200910005); we give the short argument for the conclusion used.

## 2. Templates

We use Tower §2 with arbitrary finite positive numbers of named dense colours, not just one or two: leaves of a finite-height recipe with singleton, finite ordered lists of distinguished child positions, and dense rational lists with one child template per colour and all colours dense. Automorphisms move positions by the full prescribed order and colour groups and act independently within children. The proofs there of binary homogeneity, the Ramsey property, the well-quasi-order assertion, the exponential bound and finite-label lifting apply verbatim with a finite list of colours of any length. On a nonempty invariant subset of template leaves, the closure of the induced action is again the group of a template. Indeed the subset is specified by the finitely many leaf-path types; prune unused children, deleting empty colours. Each surviving colour is still dense, and every map on the remaining colours extends on the full order **on any finite list** by finite back-and-forth matching. Accordingly the assertion here is for the **closure** of the induced action; we only require finite matching. The need for closure is genuine when a dense colour is removed.

A countable oligomorphically coloured linear order (meaning the full colour-preserving order group is oligomorphic) contains a template action. To see this induct on the number of orbits of ordered pairs including diagonal pairs. Finite orders are immediate. If there are neighbours, identify points at finite distance, meaning the closed interval between them is finite. These convex classes are uniformly finite by oligomorphicity, and are tagged by their finite ordered colour lists. If there are no neighbours, choose a nonempty open interval with endpoints in the order minimizing the number of colours present. All colours present occur densely there. Merge all open intervals of this kind, more generally all nonempty bounded open intervals whose occurring colours are all dense, whenever they overlap. Overlapping intervals have the same palette and their union has all its colours dense. The resulting classes are convex, open, without endpoints, and are dense orders with finitely many named dense colours. Put singletons elsewhere, tagging each class by its type. In either case there are finitely many tags, and the full action on the tagged order of classes contains the original quotient action and has strictly fewer pair orbits than the original group. Take a template there by induction. Substituting the indicated templates for the classes realizes a template in the desired order group, since the classes are convex and the tags specify the full coloured orders.

In general, closed actions on finite fibres over a countable set project to closed actions on the base. More precisely the projection of any closed subset of the fibre-preserving group is closed, relative to permutations of the base respecting fibre sizes. If base permutations converge to a permutation, choose a subsequence of lifts on which every individual fibre map eventually agrees; this is possible by finiteness. The limit is a lift and a permutation. We use this also for the resulting quotient-map property of the projection. All fibre sizes in the theorem are uniformly bounded since they are constant on the finitely many $G$-orbits.

## 3. Supported lifts and the finite ambiguity of exterior motions

Take the one-step partition $B$ of $X$ from Tower §3, with block set $Y$, and the transported groups $L_B$ supported in $G$. The possibilities are a trivial group on a finite set, or the full symmetric group, a preserving group of a dense linear or circular order with one or two dense colours (colours named), or the tournament automorphism group of $S(2)$. Their normalizer quotients are finite by Tower §4. Write $D_B=\pi^{-1}B$. On $D_B$ consider two groups:
$$
 R_B=\widetilde G_{\{D_B\}}|_{D_B},
 \qquad
 S_B=\{s\in\widetilde G[D_B]:\text{ the induced map of }B
                         \text{ lies in }L_B\}.
$$
Here the bracket means the action supported in $D_B$, i.e. extensions by identity must belong to $\widetilde G$. Thus $S_B$ is closed, normal in $R_B$, and transported with the blocks.

**Lemma.** The projection of $S_B$ is all of $L_B$, and $[R_B:S_B]$ is finite.

**Proof.** The finite case is immediate. Use the template inside $G$ built in Tower §4. This includes, independently in each $B$, a template subgroup $T_B\le L_B$ which is the full automorphism group of a dense linear order with one or two dense colours. It is obtained by an arbitrary ordering for the symmetric group, no change in the linear case, and cutting a base circle at a nonrealized position in the circular and local-order cases. By the finite-label lifting of Tower §2, after numbering the fibres of $\pi$ the entire template lifts preserving the numbers. Hence each $T_B$ lifts preserving numbers **and supported in $D_B$**.

The projection of $S_B$ is closed, contains $T_B$ and is normal in $L_B$, since every element of $L_B$ has some lift by the hypothesis on $\widetilde G$. In the symmetric case the closed normal subgroup generated by $T_B$ is the symmetric group: commute a nonidentity motion with a transposition not preserved by it, giving a nonidentity finitary element. From such an element obtain a 3-cycle by commuting with a transposition sharing just one moved point, and then use all conjugates and closure. In the linear case $T_B=L_B$. In the circular and local-order cases the conjugates contain the order- and colour-preserving motions supported in all sufficiently short chart intervals. Indeed the cut can be placed outside the interval: any two nonrealized base cuts are conjugate by the coloured-order back-and-forth on the cut-open order (in the local-order case, on corresponding half-circles of the cover). By the interpolation argument of Tower §3 these motions generate a dense subgroup of $L_B$. This proves surjectivity.

For finite index, it remains to bound the ambiguity in $R_B$ of motions inducing identity on $B$. A priori these may come from arbitrary changes outside $D_B$. Write each such motion $k$ in the numbering above as a family $(k_x)_{x\in B}$ of finite permutations. Let $J_x$ be the group of permutations supported over the single point $x$ which belong to $S_B$. This group is constant on each $T_B$-colour in the chosen numbering, and the full product $\prod_x J_x$ is in $S_B$ by closedness.

For $x,y$ of the same colour we claim that
$$
 k_x k_y^{-1}\in J_y. \tag{1}
$$
Choose an element of $T_B$ sending $x$ to $y$ with support in a bounded open interval containing them, and take its number-preserving lift $t$. The commutator $tkt^{-1}k^{-1}$ on $D_B$ belongs to $S_B$ by normality. It preserves each fibre, is supported above that interval and has coordinate $k_x k_y^{-1}$ over $y$. Conjugate by number-preserving lifts of $T_B$ fixing $y$ and squeezing the interval into arbitrarily small intervals around $y$. This uses only density of every colour. At the limit only the coordinate over $y$ remains, proving (1).

Consequently the ambiguity modulo $S_B$ is at most finite: it suffices to record $k_x$ for one $x$ in each colour, since two families agreeing there differ by an element of $\prod_x J_x$. As the projection of $R_B$ normalizes $L_B$, the finite normalizer quotient and the surjectivity just proved give the lemma. $\square$

In particular $R_B$ is closed (a finite union of cosets of the closed $S_B$), and $S_B$ is open in it.

## 4. The local coloured action

Let $U_B=\{s\in S_B:s\text{ preserves the colouring on }D_B\}$. It is oligomorphic there: the restriction of $\widetilde H_{\{D_B\}}$ is oligomorphic since the setwise stabilizer contains a point stabilizer, and $U_B$ is a finite-index subgroup of that restriction by §3. (Each of its motions extends by identity.) We prove that $U_B$ contains a template. Finite $B$ is immediate.

### Ordered actions

First suppose $L_B$ is an oriented linear, circular or local-order group. In the linear case leave all points unnamed. In the other two cases name one base point $a$, passing to the subgroup $S^*$ fixing the fibre over $a$ **setwise**; the coloured subgroup is still oligomorphic by the same point stabilizer observation. The induced base action on the remaining points is now the full automorphism group $D$ of a dense linear order with one or two named dense colours. Indeed for the circle cut at $a$, and for $S(2)$ use the open half-circle from the selected lift of $a$, taking the representative of each other point there with the bit specifying its selected lift. The order and colours are recovered from the tournament with $a$ named, and conversely determine it, as in [the rate-two proof, §9](PROOF.md).

Choose fresh numbers on the fibres by finite-label lifting so this base action, fixing $a$ if present, lifts into $S^*$ by identity on numbers; a named point can be a distinguished singleton child of the template. Let $K$ be the kernel on the base. As in (1), $K/\prod J_x$ is finite: perform the commutator on the ordered part, recording the finite action over $a$ separately if present. Thus
$$
 \left(\prod J_x\right)\rtimes D
$$
in these numbers has finite index in $S^*$. Its colour stabilizer is still oligomorphic.

Refine each base colour by the $J_x$-orbit of the colouring on its numbered fibre. The induced action of this last colour stabilizer on the ordered part is exactly the full group of the refined coloured linear order. Indeed transports may be corrected independently in $J_x$ if and only if the refined tags agree, and the named fibre may be fixed pointwise. The refined order is therefore oligomorphic. By §2 it contains a template group. Renumbering by $J_x$ at each position we may take the actual colour lists to agree within each refined tag. In these new numbers the motions of the template lift preserving numbers, since the changes of numbers were independent elements of the product. Insert finite rigid lists at the leaves and add a separate fixed finite list for the named fibre if present. This gives a template in $U_B$.

### Symmetric action

Now $L_B=\operatorname{Sym}(B)$. Use the one-colour rational order and numbering of §3. At each point take all numberings of its fibre modulo postcomposition by $J_x$, viewed as a finite set of frames. They are transported by $S_B$ because the $J_x$ are defined by support. The action on points and these frames has kernel $\prod J_x$ and is closed: lifts of converging permutations of the points and frames have convergent subsequences by finiteness of the original fibres. Moreover its kernel **over the base** is finite, and an element of this latter kernel fixing **one** frame at **one** point is identity by (1), since there is just one base colour.

Fix a point $a$ and one frame there. The stabilizer of this frame in the point-and-frame action projects isomorphically onto $\operatorname{Sym}(B\setminus\{a\})$. Indeed projection is injective by the preceding observation, and has closed finite-index image because the frame stabilizer has finite index in the stabilizer of $a$. There is no proper closed finite-index subgroup of the infinite symmetric group: such a subgroup would be open and so would its normal core, but an open normal subgroup is dense by moving the base of a finite stabilizer away from any finite matching. The isomorphism is topological by the closed projection property in §2.

It follows that a further point stabilizer fixes all frames at that point, since it is another infinite symmetric group and the action on frames there is continuous. Choose an equivariant frame at every remaining point by transporting one of them under this stabilizer-of-the-initial-frame action. Take representative numberings. Then **all** permutations fixing $a$ lift to $S_B$ by preserving these numbers, correcting independently by $\prod J_x$. As above, refine by the fibre colour lists modulo $J_x$ and choose representatives so these lists agree literally within each tag. The $J_x$ in these coordinates are identical off $a$ by equivariance. All permutations of each refined cell off $a$ therefore lift preserving the colours. Put a rational order on each infinite cell, distinguish the individual positions of finite cells and the fibre at $a$, and again insert rigid finite lists for the numbered fibres. This proves the local assertion.

## 5. Descent of the colours and induction

Induct on the number of orbits of $G$ on ordered pairs, **not** of the coloured group. If $X$ is finite the theorem is trivial. Otherwise let $Y$ be as in §3. For each block orbit choose one reference block $B_0$. At $B$ in this orbit take as frames the identifications $D_{B_0}\to D_B$ given by restrictions of elements of $\widetilde G$, modulo precomposition by $S_{B_0}$. These sets are nonempty finite by §3. Transport is by postcomposition. This action on the frame set $Z$ is continuous, since $S_B$ is open in $R_B$, and $Z\to Y$ is a finite cover.

The induced group $F$ on $Z$ is **closed**. In fact, let a proposed frame motion be approximated on finite sets. It respects the partition into frames above a block, inducing a permutation of $Y$, since this equivalence is invariant. At each $B$ separately take a transport realizing the motion of all the frames there by an actual restriction from $\widetilde G$. Put these transports together. They give a permutation of $\widetilde X$ which is in $\widetilde G$: on any finite list of blocks use one simultaneous approximant of the frame motion. Its transport on each listed block agrees with the chosen transport modulo $S_B$ on the source, by agreement on even one frame. Correct independently by the supported groups. Thus on any finite list of points the permutation is realized, as required. By §2 the projection of $F$ on $Y$ is closed too, so is the closure of the $G$-action on $Y$. It is small and has strictly fewer pair orbits than $G$, by Tower §4.

Tag a frame by its reference block and the pulled-back colouring on $D_{B_0}$ modulo $S_{B_0}$. These tags are well defined and there are finitely many: the $\widetilde H$-action on $Z$ has finitely many orbits, since $Y$ is an invariant quotient for this oligomorphic group and each frame set is finite. Its induced action is oligomorphic on all powers for the same reason.

The tag stabilizer in $F$ is **exactly** the image of $\widetilde H$. One direction is immediate. Conversely take a lift in $\widetilde G$ of a frame motion preserving tags. On each source block choose a frame. Equality of its tag with that of its transported frame allows us to precompose the block motion by an element of $S_B$ so that the resulting map preserves the actual colouring. These precompositions fix all frames by normality and can be made independently; even their full product belongs to $\widetilde G$ by closedness. This gives the required lift.

Apply induction to $Z\to Y$ and this colouring of $Z$. We get a template group $T$ on $Z$ contained in the tag stabilizer. Choose the lexicographically first frame over each $B$ in the template order. The set of these frames is $T$-invariant, since all template motions preserve order and respect the finite fibres over $Y$. Identify it with $Y$. By pruning as in §2 we obtain a template on $Y$ whose every motion on a finite list of blocks is realized by a member of $T$ on the corresponding first frames.

For each orbit of this last template on $Y$ choose representatives $j_B$ of the first frames giving **identical** pulled-back colourings throughout the orbit. This is possible by equality of tags and our freedom of precomposition. Thus $j_{B'}j_B^{-1}$ preserves the actual colours for any two positions of this orbit and conjugates $U_B$ to $U_{B'}$. Choose one local template by §4 and transport it coherently by these identifications to every position of the orbit. Substitute the resulting templates at the leaves of the template on $Y$.

For any finite list of its occupied blocks first realize the desired base motion on their first frames in $T$, then lift it into $\widetilde H$. On each listed block the lift differs from the prescribed colour-compatible identification by a member of $S_B$ preserving the colours, hence of $U_B$. Correct independently inside the blocks by the supported $U_B$, including any prescribed local template motions. This realizes every finite portion of the substituted template action. Since $\widetilde H$ is closed it contains that group. The conclusions follow from §2. $\square$
