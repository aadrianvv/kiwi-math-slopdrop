# Meunier's chromatic number for 3-stability with even surplus

**Theorem.** For \(k\ge3\), \(t\ge0\) even, and \(n=3k+t\), the graph on cyclically 3-separated \(k\)-subsets of \(\mathbb Z/n\mathbb Z\), with disjointness as adjacency, has chromatic number \(t+3\).

This is a parity range of Meunier's conjecture (2011), not its full assertion. [Chen, Parker and Zerbib, arXiv:2607.12912](https://arxiv.org/abs/2607.12912) give the 3-stable case for large \(n\) and for \(k=3\); \(k=2\) is known too. We use the interval homotopy results of [Daneshpajouh and Osztényi, arXiv:1904.08219](https://arxiv.org/pdf/1904.08219), Theorems 7 and 9. The point here is that two signed packing tests at a cyclic seam give a homological obstruction controlled by a four-label crossing calculation. No lower bound for odd \(t\) beyond previous work is asserted here.

## 1. Packing spaces and the reduction

Use the cubical complex on a line of slots, whose cells are words in \(+,-,*\), i.e. faces of a cube with the stars free. A sign set is the set of its **fixed** slots. We retain cells satisfying specified increasing conditions on both sign sets; fixing more slots preserves these conditions. A linear demand of rank \(a\) in an interval means that the sign set contains \(a\) slots there at successive gaps at least 3. Rank zero is automatic. A wrap-2 demand on the whole line further forbids the witness from containing both distinct ends.

On \(N=3k+t-1\) slots \(1,\ldots,N\) put

* \(L(k,t)\): rank \(k\) linear for both signs;
* \(X(k,t)\): rank \(k\) wrap-2 for both signs;
* \(M(k,t)\): rank \(k\) linear for \(+\), wrap-2 for \(-\).

For \(k\ge2\) and \(t\ge0\) the spaces \(X,L\) have the homotopy type of \(S^t\) by the cited Theorems 7 and 9: the face posets are precisely the opposites of their signed pair posets. This includes \(k=1\) directly (the signs must both occur; in the cube center the coordinates by subtracting their mean and normalize to identify this set with a sphere). We use \(L(k,-1)=\varnothing=S^{-1}\), since at length \(3k-2\) there is only one possible rank \(k\) witness. All chain calculations use reduced/augmented cubical chains, so \(\widetilde H_{-1}(\varnothing)\) has rank one.

The inclusions \(X\hookrightarrow M\hookrightarrow L\) induce isomorphisms on mod-2 homology. Indeed there is an equivariant map from the antipodal \(S^t\) to \(X\) by \((t-1)\)-connectivity, defining it on successive pairs of hemispheres. There is also an equivariant map \(L\to S^t\): give every witness the color of its least label (\(\le t+2\)), and at a barycentric subdivision vertex take the difference of the two uniform probability vectors on the sets of colors of witnesses in the respective signs. On a chain all supports on opposite sides are disjoint, by inclusion in the two largest respective sign sets. Extend linearly and normalize in the coordinate-sum-zero space. Here equivariance means exchanging signs on the packing complexes. The composite \(S^t\to S^t\) has odd degree. Hence \(X\to L\) is a mod-2 homology isomorphism. The relative chains of \(L/X\) (notation for the pair) split according to which sign fails wrap-2. Both cannot fail, since failure requires both ends, and fixing extra slots cannot turn success into failure. Thus the two relative summands, one of which is the chain complex of \((M,X)\), are separately acyclic.

When \(k\ge2\) call \([3,N-2]\) the core. Put \(W\subset X,\ Z\subset M\) by requiring in addition rank \(k-1\) linear for \(+\) in the core. Set \(Z(1,t)=M(1,t)\). We will show, with mod-2 coefficients, that
\[
  H_t(W(k,t))\longrightarrow H_t(X(k,t))\quad\text{is onto for even }t\ge2,\ k\ge3. \tag{1}
\]

To see sufficiency, use a cube with the additional cyclic slot 0, and let \(P\) impose cyclic rank \(k\) on both signs. With 0 free the corestriction to the other slots is precisely \(X\) (only the pair \(1,N\) is too close around the seam). Include \(X\) at coordinate \(x_0=0\). A coloring with \(t+2\) colors gives an equivariant \(P\to S^t\) by the same probability-vector construction, now using those colors since opposite witnesses are adjacent. Consequently \(X\to P\) is nonzero on mod-2 \(H_t\). But at \(x_0=+1\) the inclusion of \(W\) factors through \(E\), the space requiring just rank \(k-1\) positive in the core and rank \(k\) negative wrap-2 on the original line: the positive witness can use 0. The inclusions of \(W\) at 0 and at \(+1\) are homotopic in \(P\). We check below that \(E\) is contractible. This contradicts (1). For \(t=0\), three residue classes give a triangle. The upper bound in all cases is by least slot using labels \(0,\ldots,t+2\).

## 2. Two interval contractions

In a common line suppose demands of the two signs are combined monotonically (unions and intersections) within each sign. If no start of a positive-demand interval coincides modulo 3 with a start of a negative-demand interval, the space when nonempty contracts by sweeping from the left. Prescribe each slot of each sign's start residues to that sign, and the unused residues arbitrarily. Move coordinates one at a time in this order to the prescribed endpoints. For an opposite-sign interval, before changing a slot at or after its start, the prefix already contains every opposite-sign greedy choice starting at that start with step 3. If a witness uses the current slot, replace its prefix through this slot by equally many greedy choices, all strictly earlier (the current residue is different); the suffix is still valid. This works also during interpolation when the slot may be free, and for all demands at once. In particular every individually feasible demand holds at the resulting vertex. One can sweep from the right by reversal.

**Slack lemma.** Suppose one sign \(B\) needs rank \(b\ge1\) in the entire line of length \(m\), with slack \(s=m-(3b-2)\ge0\). The other sign \(A\) requires a monotone combination, true when all demands are true, of positive linear demands whose starts are among \(1,2,3\) and whose slacks (interval length minus \(3a-2\) for rank \(a\)) are at least \(s+1\). Then the complex is nonempty and acyclic over the integers.

Fixing the first slot to \(B\) changes that demand to rank \(b-1\) starting at 4: a witness can always use the available first point. An \(A\) start at 1 moves to 2, costing one slack. All these demands are feasible and their start residues are disjoint from \(B\)'s; sweep (rank zero is dropped). If \(s=0\) this is the only branch. Otherwise fixing to \(A\), or leaving the first slot free, yields \(B\) starting at 2 with slack \(s-1\). Under fixation to \(A\), each \(A\) demand starting at 1 consumes that point and restarts at 4 with rank lower by one and unchanged slack, or is discharged. Under the free choice such a start moves to 2 at the cost of one slack. Thus after deleting the first slot both branches satisfy the lemma inductively, allowing also an automatic \(A\)-condition. The complex is the two fixed-sign ends joined by the cylinder of the free branch; Mayer–Vietoris gives the assertion.

For \(E\), first set all four outer slots \(1,2,N-1,N\) negative, which cannot hurt any condition. A negative witness may use an outer slot on each side, at either \((1,N-1)\) or \((2,N)\): replace its extreme points, favoring 1 if it has no \(N\), and otherwise using 2. The remaining rank \(k-2\) negative must be possible on the core trimmed by \((1,2)\) or \((2,1)\) at left and right respectively. These start residues are disjoint from the untrimmed positive demand; sweep. The demands are feasible for \(t\ge2\).

## 3. The four-slot reduction

For \(k\ge2,\ t\ge1\), put \(r=k-1,\ u=t-1\); the core has length \(m=3r+u-1\). We claim
\[
 H_i(M,Z)\ \cong\ H_i(X,W)\ \cong\ \widetilde H_{i-1}(Z(r,u)) \qquad(i\ge1). \tag{2}
\]
The identifications come from the relative subcomplex over the **one** outer pattern \(v=(-,+,+,-)\) read at \(1,2,N-1,N\).

Indeed, fix a ternary outer pattern and consider its core complex. If one side lacks outer positive slots, the extra core demand for \(Z,W\) holds already since a witness can use at most one slot from either side. Otherwise at least one positive slot is available at each side. Enumerate the legal choices of outer slots in a witness; a chosen left slot 1 or 2 trims the core by 1 or 2 on that side, and symmetrically at the right. The remaining rank drops by the number chosen. The two extreme outer slots \(1,N\) may only be used together for a linear demand. These rules just express all constraints; even for rank two the chosen opposite slots have sufficient linear distance here.

If some negative outer slot occurs, other than the pattern \(v\), reverse if needed to place one on the left. The negative demand can require using that slot: there is no incompatible negative outer slot across the seam, and one can replace the first witness point by the given left point if necessary. Thus if its index is \(i=1\) or 2, all negative core demands start at \(i+1\); every positive one starts at 1 or \(4-i\), including the extra core demand. The sweep applies. The extra rank \(r\) on length \(m\) is feasible, hence both complexes are empty together or both contractible.

With no outer negative, the negative demand is full rank \(k\) on the core. If impossible both complexes are empty. In the positive condition it suffices to allow choices using at least one outer slot, since an entirely interior witness can replace its first point by an available left outer slot. Each such choice uses \(j=1,2\) outer slots and costs at most \(2j\) in trims, hence has at least \(j\) more slack than the negative demand (ignore rank zero). The extra rank \(r\) has three more slack. The slack lemma applies to both complexes.

At \(v\) the original positive demand uses both 2 and \(N-1\), hence is rank \(r-1\) on the core trimmed by 2 at both ends. The negatives can use either 1 or \(N\), not both, giving rank \(r\) on the core trimmed by 1 on one of the two sides. This is precisely core wrap-2. All these demands are feasible, and the starts have disjoint residues, so the original fiber is contractible. With the extra demand it becomes \(Z(r,u)\).

In the relative cubical chain complex filter by the number of free outer slots. The successive quotients split by pattern and are shifts of the core relative chain complexes, since boundaries fixing outer slots lower the filtration. The only possible homology is thus in the pattern \(v\), at filtration zero, giving (2) by inclusion and the exact sequence of its core pair.

It follows that
\[
 \widetilde H_i(Z(k,t))=0\quad(i>t),\qquad
 \widetilde H_t(Z(k,t))\to\widetilde H_t(M(k,t))\text{ is injective}. \tag{3}
\]
Indeed use (2), the sphere homology of \(M\), and induction. For \(k=1\) this is immediate. For \(t=0\), on \(3k-1\) slots the only disjoint pair of linear witnesses up to order consists of the slots congruent to 1 and to 2 modulo 3. To see it, the \(j\)-th choice in either witness must be \(3j-2\) or \(3j-1\); each sequence of offsets is nondecreasing and the two are complementary. The remaining multiples of 3 can be set positive to meet the extra condition, which requires precisely these multiples. Thus \(Z\) meets the two components of \(M\) in contractible sets.

For (1) it remains by (2) to show
\[
 H_t(Z(k,t))=0\qquad (k\ge2,\ t\text{ odd}). \tag{4}
\]

## 4. A linking coefficient on four labels

Fix \(r\ge1\) and **even** \(u\ge2\). Use \(m=3r+u-1\) core slots as before. Let \(D=\{A_L,A_R,B_L,B_R\}\) be ordered as displayed, with \(A\) denoting positive and \(B\) negative. At each end choose trim lengths for the two colors, one 1 and the other 2. Write \(a,b\in\{1,2\}\) for the trims of \(A\) at left and right, respectively.

For \(I\subseteq D\) form a core complex \(K_I\) by the following rule independently for each color.

* No label of this color in \(I\): full linear rank \(r\).
* One: rank \(r\) on the line trimmed at that end by the designated length.
* Both: full linear rank \(r+1\).

These are nested, \(K_J\subseteq K_I\) for \(I\subseteq J\), since a trim of length at most 2 costs at most one witness point. The same applies to a trim of 3. We have
\[
 K_\varnothing=L(r,u),\qquad K_D=L(r+1,u-3).
\]
Every other \(K_I\) is nonempty and integrally acyclic. Indeed a single trim on either side distinguishes the colors' start or end residues, so the sweep applies (each linear demand fits). With one color untrimmed at rank \(r+1\) and the other at \(r\), use the slack lemma.

Use integral augmented chains. Choose a generator cycle \(c_D\) of \(\widetilde H_{u-3}(K_D)\), taking \(1\) in degree \(-1\) if \(u=2\). Descending by cardinality, fill chains \(c_I\) of dimension \(u+1-|I|\) for all proper nonempty \(I\), by the rule
\[
 \partial c_I=(\delta c)_I
 :=\sum_{j\notin I}(-1)^{|\{i\in I:i<j\}|} c_{I\cup\{j\}} .
 \tag{5}
\]
Here all inclusions are understood. Since \(\delta^2=0\) and \(\partial\) commutes with \(\delta\), these fillings exist. The final cycle \((\delta c)_\varnothing\) in \(K_\varnothing\) defines an integer \(F_{ab}\) using a fixed generator there. This depends only on the chosen top class, linearly. Indeed for a difference of two systems with homologous top cycles, first choose \(d_D\) bounding that difference. Recursively write the differences \(c_I-c'_I=\partial d_I+(\delta d)_I\) for proper nonempty \(I\); the residual after subtracting \((\delta d)_I\) is a cycle, hence bounds. The final difference is then a boundary. This works over \(\mathbb F_2\) as well, so reducing the integer gives the mod-2 coefficient.

We will prove
\[
                         F_{22}\text{ is odd}. \tag{6}
\]

### Symmetries

Exchanging colors acts on either endpoint sphere by the antipodal degree \((-1)^{d+1}\) in dimension \(d\), by the fixed-point-free involution and the Lefschetz formula. This includes the empty complex with \(d=-1\), on whose augmented homology it acts by the identity. The permutation of labels is even, giving
\[
 F_{ab}=-F_{3-a,3-b}.
\]
In general a diagram symmetry permuting labels by \(\pi\) transports (5) with the restricted ordering sign of \(\pi:I\to\pi I\) in each degree. Thus for an even label permutation the only overall signs come from the actions at \(K_D,K_\varnothing\).

For reversal on \(L(q,d)\) the degree is
\[
                    (-1)^{\,d+\lfloor(d-1)/2\rfloor}.
\]
In fact the reversal-fixed words, on \(h=3q+d-1\) slots, are described by the first half, with the center included when present. For \(q=2s\) they need rank \(s\) of each sign on the first \(\lfloor(h-2)/2\rfloor\) slots. Sufficiency follows by reflection. For necessity the middle two points of a witness have gap at least 3, so either the first \(s\) are in this left segment or the last \(s\) are in its mirror. For \(q=2s+1\), rank \(s+1\) is required on the first \(\lceil h/2\rceil\) slots: use pigeonhole and reversal, and conversely reflect the first \(s\) points to complete such a witness. Unused middle coordinates are free. The fixed space has the homotopy type of \(S^{\lfloor(d-1)/2\rfloor}\) by the linear rank calculation, including the empty case when \(d=0\). The formula follows by Lefschetz; here, for example, on barycentric subdivisions each setwise invariant simplex is fixed pointwise, so the trace equals the Euler characteristic of the fixed set. For \(d=-1\) the formula is immediate. The ratio between dimensions \(u,u-3\) is \(+1\) for even \(u\). Reversal also permutes the four labels evenly, hence \(F_{ab}=F_{ba}\). In particular
\[
                             F_{12}=F_{21}=0.
\]

### Crossing the two left trims

We show \(F_{22}-F_{12}=1\) modulo 2. Write \(J=\{A_L,B_L\}\). Keep right trims fixed, and compare the two diagrams with opposite left lengths through a stronger diagram (both left lengths 2) and a weaker one (both length 1). The stronger diagram includes into both of interest, which include into the weaker. In either auxiliary diagram every proper nonempty complex other than \(J\) is still nonempty and acyclic by exactly the same sweep or slack argument.

We use the following ordinary suspension test. In the equal-rank linear complex on a line, the two subcomplexes where respectively \(A\) and \(B\) can meet their demand avoiding the first slot cover it: both signs cannot require that slot. Their intersection requires both to avoid it. That slot is free as a cube factor of the intersection, and the two subcomplexes are acyclic by the sweep whenever the two demands fit. Consequently filling a generator from the intersection separately in the two subcomplexes and adding the fillings modulo 2 yields a generator in the whole space, by the reduced Mayer–Vietoris isomorphism. This remains true for empty intersection at a zero-sphere: the two fillings of the augmented unit are points on the two sides. The test applies equally after ignoring a fixed initial segment for both signs.

Work over \(\mathbb F_2\). Choose the chains of (5) in the stronger diagram through all triples and all pairs except \(J\), the same for the two intermediate diagrams. At \(J\) the prescribed boundary
\[
         z=c_{J\cup\{A_R\}}+c_{J\cup\{B_R\}}
\]
is a generator in the stronger \(K_J\), which is the sphere of dimension \(u-2\) ignoring the first two slots, times the ignored cube factor. Indeed, ignoring the first **three** slots at rank \(r\) contains \(K_D\) since any three consecutive slots cost at most one point. This inclusion induces a mod-2 isomorphism in dimension \(u-3\): both complexes have that sphere type and the map is equivariant, so use the same antipodal argument as in §1 (project away the extra free slots and color by least remaining label). For \(u=2\) both are empty, and we take the augmented unit. The two triple fillings of \(c_D\) lie on the appropriate sides of the ordinary suspension test for the third slot, since the rank \(r+1\) demand implies rank \(r\) after skipping the first three. This proves the assertion about \(z\).

Fill \(z\) in each of the two intermediate \(K_J\)'s. Their sum is a generator in the weaker \(K_J\), of dimension \(u-1\), by the ordinary suspension test for the second slot: each intermediate demand skips this slot for one color in addition to the ignored first slot. Now finish (5) for both diagrams, taking identical singleton fillings in the stronger diagram for the two singleton labels outside \(J\), whose boundaries agree. For each of the other two singleton labels, summing its two fillings gives a chain in the weaker singleton complex with boundary the generator just obtained. Applying the same test to the **first** slot shows the sum of the two final cycles is a generator in \(K_\varnothing\). This is the claimed crossing, and proves (6).

## 5. The odd-surplus vanishing

Suppose first \(t\ge3\) is odd, \(k\ge2\), and a mod-2 \(t\)-cycle in \(Z(k,t)\) represents a nonzero class. By (3) and §1 it gives a generator also in \(L(k,t)\). Use \(v=(-,+,+,-)\) and \(r=k-1,\ u=t-1\) as in §3.

For each subset \(I\) of the four labels take from the cycle those cells whose outer word is \(v\) with exactly the slots indexed by \(I\) changed to stars. Label a slot by its sign and the **opposite** end: erasing the left positive, for example, leaves the right positive and therefore gives the right-hand trim. Drop the outer coordinates to obtain a core chain \(c_I\) of dimension \(t-|I|\).

These chains are carried by the diagram \(K_I\) with \(a=b=2\). The positive core rank \(r\) holds throughout. With one positive outer lost we must pack \(r\) after trimming 2 at the remaining positive end, or have the stronger full rank \(r+1\); with both lost we must have full rank \(r+1\). Similarly the negative rank \(r\) is necessary because both extreme slots cannot occur together, with trim 1 at the remaining end if one negative is lost, and full rank \(r+1\) if both are lost. Thus the diagram contains the required chains even if some actual fibers impose further conditions.

The mod-2 cubical cycle equation at each such pattern is exactly (5), now also at \(I=\varnothing\), since any outer boundary giving this pattern comes from changing a star to its specified sign. If \(t\ge5\), the chain \(c_D\) represents the generator in dimension \(t-4=u-3\). Indeed, in the linear complex retaining the cells free at one terminal slot and dropping that slot induces the ordinary suspension isomorphism to the linear complex on one fewer slot. To see this directly, split a cycle into the two fixed-sign ends and the cylinder chain. Each end is acyclic: the fixed color needs one fewer point starting after a trim of 2 on the remaining line, while the other demand is untrimmed. Their boundary equations identify the cylinder chain with the connecting class. Apply this four times, removing the outermost slot on either end at each step. The core after four deletions is precisely \(K_D\).

For \(t=3\) take \(c_D=1\) in degree \(-1\). To check the augmentation equations, remove three terminal slots successively in the linear complex, leaving one of the original inner two boundary slots as an endpoint. The resulting reduced zero-cycle is a generator on \(3k-1\) slots, so the terms with the prescribed sign at that endpoint have odd total coefficient by the two-component description in §3. Hence one of the triple chains \(c_I\) has augmentation 1. Every pair-chain has boundary the sum of its two neighboring triple chains, so all four triple augmentations agree.

Equation (5) at the empty set now says that the final cycle in §4 is a boundary. This contradicts (6).

For \(t=1\), on \(3k\) slots write \(C_1,C_2,C_3\) for the three residue classes in their natural order, and \(C_i^0\) for their intersections with the core. Each \(C_i\) is a valid wrap-2 witness. The two special core vertices above \(v\) given by
\[
      (A,B)=(C_2\cup C_3^0,\ C_1\cup\{N\})
      \quad\text{and}\quad
      (C_2\cup C_1^0,\ C_3\cup\{1\})
\]
are in opposite components of its \(Z(k,1)\)-fiber \(Z(k-1,0)\), since the extra positive class is respectively the first and the second residue in the core. Join them inside the contractible \(M(k,1)\)-fiber over \(v\). They can also be joined in \(Z(k,1)\): from the first vertex release \(N\) from \(B\), then add it to \(A\); now release \(C_2\) from \(A\), arriving at \((C_3,C_1)\). From the second do the reverse-end analogue to arrive at \((C_1,C_3)\). These latter pairs are joined via
\[
            (C_3,C_1),\ (C_3,C_2),\ (C_1,C_2),\ (C_1,C_3),
\]
switching one sign at a time by adding the new class before releasing the old one. Throughout these exterior paths \(A\) contains \(C_1^0\) or \(C_3^0\), hence the extra demand holds. The combined cycle represents the nonzero class of \(H_1(M,Z)\) by the relative identification in (2). Therefore \(H_1(M)\to H_1(M,Z)\) is onto between one-dimensional groups. By (3) this gives \(H_1(Z)=0\), proving (4) and the theorem. \(\square\)