# Planar subgroup Hadwiger invariants: the exact missing group

Research draft, 16 December 2026. The proof has been independently checked; research priority remains provisional. The explicit negative answer to Grepstad–Lev §7.1 is proved independently in the companion two-parallelogram note.

**Full planar result (Theorems 1–3).** For every translation subgroup \(\Gamma\subset\mathbb R^2\), two polygons with equal rank-zero and rank-one \(\Gamma\)-Hadwiger invariants have a well-defined difference symbol in
\[
 W_\Gamma=\bigwedge\nolimits^2_{\mathbb Z}\Gamma
 \big/\langle a\wedge b:\det(a,b)=0\rangle .
\]
This symbol is a sum of oriented parallelogram areas taken in the indicated **integral** group, not merely their real determinants. A finite polytopal dissection by \(\Gamma\)-translations exists exactly when the symbol vanishes. Thus ordinary area and the flags are complete exactly when real determinant is injective on \(W_\Gamma\). Rank four is the smallest rational rank of a planar subgroup where completeness fails. The argument neither rationalizes the quotient nor assumes it has no torsion.

## 1. Statements

Let \(\Gamma\subset\mathbb R^2\) be an additive subgroup. Write \(\mathcal P\) for the abelian group of finite integer combinations of bounded polygon indicators, modulo equality almost everywhere, and
\[
 \mathcal P_\Gamma=\mathcal P\,/\,\langle (T_\gamma-I)P:\gamma\in\Gamma,\ P\in\mathcal P\rangle,\qquad
 T_\gamma P(x)=P(x-\gamma).
\]
This quotient encodes additive relations and possible cancellation, not by definition actual dissection equivalence. Define
\[
 W_\Gamma=\bigwedge\nolimits^2_{\mathbb Z}\Gamma
 \big/\big\langle a\wedge b:a,b\in\Gamma,\ \det(a,b)=0\big\rangle .
\]
Equivalently use symbols \(a\wedge b\), biadditive and alternating, and kill the collinear ones. Real planar determinant induces a map \(D:W_\Gamma\to\mathbb R\).

**Theorem 1.** For every subgroup \(\Gamma\), the common kernel in \(\mathcal P_\Gamma\) of all rank-zero and rank-one \(\Gamma\)-Hadwiger invariants is naturally isomorphic to \(W_\Gamma\). The symbol \(a\wedge b\) corresponds to the oriented parallelogram on \(a,b\) (indicator times the sign of the determinant). The area homomorphism on this kernel is \(D\).

**Theorem 2.** If \(\Gamma\) is dense in \(\mathbb R^2\), two polytopes represent the same class in \(\mathcal P_\Gamma\) if and only if they are equidecomposable by finitely many polytopal pieces and translations in \(\Gamma\). Consequently, for these groups, given equal flag invariants the sole remaining obstruction to such a dissection is the class of their difference in \(W_\Gamma\). The ordinary area together with all the \(\Gamma\)-Hadwiger invariants forms a complete system **if and only if \(D\) is injective**.

The flags have the convention of [Grepstad–Lev, §§5.1–5.2 and §7.1](https://arxiv.org/pdf/1404.0165#page=26), with sums over distinct translates of an affine flag. The lattice result is [Lev–Liu](https://arxiv.org/abs/1804.09920). The algebraic approach is related to the classical description of scissors congruence by oriented chains and the bar complex, as in [Dupont, Chapters 2 and 4](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/Dupont_Scissors_congruences.pdf#page=36). We give elementary proofs. Dense cancellation also follows from a known general theorem; see [the priority note](riesz-grepstad-lev-plane-priority.md) for precise comparisons with Dupont, projection tiling coinvariants, and polygonal cancellation.

## 2. Line chains detect precisely the boundary data

Let \(C_0\) be the free abelian group on points, and \(C_1\) the direct sum over affine lines of directed segments on that line subject to
\([p,q]+[q,r]=[p,r]\) for collinear points, \([p,p]=0\). In particular \([p,q]=-[q,p]\). On each line \(L\) the endpoint map
\(d[p,q]=[q]-[p]\)
is an isomorphism onto the zero-sum point chains in \(L\): its inverse cones the chain from a fixed point of \(L\). On the direct sum take \(d:C_1\to C_0\) by forgetting the line labels.

An oriented triangle \(\Delta(p,q,r)\) is its indicator with coefficient \(+1\) or \(-1\) according to orientation, and zero if degenerate. Its boundary is \([p,q]+[q,r]+[r,p]\). The map \(\partial:\mathcal P\to C_1\) defined this way is well defined and injective, with image \(\ker d\). Indeed finite common planar refinement cancels all interior edges and subdivides exterior edges by the stated relations. On a subdivision into open cells a zero boundary says that the adjacent integer values agree across every subedge. A generic polygonal path to the unbounded cell then gives zero everywhere off the walls. Conversely any cycle is the boundary of the sum obtained by replacing each \([p,q]\) by \(\Delta(0,p,q)\), since the cone edges telescope by \(d=0\).

We claim that all proper flag sums of \(P\) vanish if and only if
\[
 \partial P\in\langle(T_\gamma-I)b:\gamma\in\Gamma,\ b\in C_1\rangle .
 \tag{1}
\]
The reverse implication holds by translation invariance of the following descriptions. For each orbit of lines align all the contributions to \(\partial P\) into a single line \(L\), translating by vectors of \(\Gamma\). Call their sum \(b\). All choices agree modulo the differences on the right of (1). Fix an orientation on \(L\). The rank-one sum, up to a global sign convention, is the total signed length of \(b\). The rank-zero sums are, up to sign, the sums of coefficients of \(db\) in each point orbit modulo \(H=\Gamma\cap\operatorname{dir}L\). To check the latter, use the positive side to the left of the oriented line and one fixed positive direction in the line. Each boundary edge contributes opposite endpoints; reversing the edge changes its side sign, exactly as in \(d\). A point of an aligned flag runs through a single \(H\)-orbit, with distinct points counted once. These statements follow for general \(P\) by additivity.

If these sums vanish, pair the positive and negative endpoint units of \(db\) inside their respective \(H\)-orbits. The linewise isomorphism gives
\(b=\sum_i[p_i,p_i+h_i]\) with \(h_i\in H\). The length condition gives \(\sum_i h_i=0\). Modulo \(H\)-translation differences the class of \([p,p+h]\) is independent of the base point \(p\) on the line, since
\[
 [p,p+h]-[q,q+h]=[p,q]-[p+h,q+h].
\]
Move the base points consecutively so the segments telescope to displacement zero. This proves (1) without any discreteness assumption on \(H\).

## 3. Reduction to parallelograms

In \(\mathcal P_\Gamma\) put
\[
 T(a,b)=[\Delta(0,a,a+b)],\qquad
 R(a,b)=T(a,b)-T(b,a),\qquad a,b\in\Gamma .
\]
Here brackets mean polygon classes. The latter is the oriented parallelogram. The quadrilateral identity
\[
 T(a,b)+T(a+b,c)=T(a,b+c)+T(b,c)
 \tag{2}
\]
holds by comparing boundaries, translating the last triangle by \(a\) before passing to the quotient. Thus \(R\) is biadditive: substitute (2) into \(R(a+b,c)\) and use (2) again for \(T(a,c)+T(a+c,b)\) to get \(R(a,c)+R(b,c)\). Alternation is immediate, and collinear symbols give zero. Opposite edges correspond by translations in \(\Gamma\), so \(R\) has zero proper flags. This defines a homomorphism \(W_\Gamma\) into the claimed kernel.

To show surjectivity let \(P\) have zero proper flags. By (1),
\[
 \partial P=\sum_\gamma (T_\gamma-I)b_\gamma,\qquad
 z_\gamma=db_\gamma,\qquad
 \sum_\gamma (T_\gamma-I)z_\gamma=0,
 \tag{3}
\]
where all supports are finite. Write \(z_\gamma(x)\) for the point coefficients; each \(z_\gamma\) has total mass zero. Replace \(b_\gamma\) by \(b_\gamma^0=\sum_x z_\gamma(x)[0,x]\). Their difference is the boundary of a polygon chain by §2, so this changes \(P\) only by translation differences. In fact the new representative of \(P\) is
\[
  \sum_{\gamma,x}z_\gamma(x)\,\Delta(0,\gamma,x+\gamma).
 \tag{4}
\]
Its boundary equals \(\sum_\gamma(T_\gamma-I)b_\gamma^0\): the edges \([0,\gamma]\) vanish after summing coefficients, and (3) identifies the sums of \([0,x+\gamma]\) and \([0,x]\). Use injectivity of \(\partial\).

Regard (3) as a conserved integer flow on finitely many points, with \(z_\gamma(x)\) signed units moving \(x\to x+\gamma\). Reverse negative units. In (4) the negative of \(\Delta(0,\gamma,x+\gamma)\) is congruent modulo translation to \(\Delta(0,-\gamma,x)\), by translating by \(-\gamma\) and reversing the first two vertices. Thus we have directed unit edges with their corresponding triangles. Decompose this finite balanced graph into directed cycles.

On a cycle write \(x_i=x_0+a_i\), \(a_i\in\Gamma\), \(a_0=a_m=0\), and \(s_i=a_{i+1}-a_i\). Translate each \(\Delta(0,s_i,x_{i+1})\) by \(-a_{i+1}\) to get \(\Delta(-a_{i+1},-a_i,x_0)\). In the sum over this cycle the last vertex may be replaced by 0: either cone has the same boundary. Its terms now are \(T(-a_{i+1},s_i)\). For the resulting list of symbols \(T(a,b)\), we have the formal edge balance
\[
 \sum\big(\langle a\rangle+\langle b\rangle-\langle a+b\rangle\big)=0,
 \tag{5}
\]
in the abelian group on letters \(\langle g\rangle\), \(g\in\Gamma\), with only \(\langle0\rangle=0\) and \(\langle-g\rangle=-\langle g\rangle\) imposed. Indeed in each cycle the first and last terms telescope, leaving the steps \(\langle s_i\rangle\); these cancel across cycles because \(\sum_x z_\gamma(x)=0\) separately for each \(\gamma\).

Let \(A\) be \(\mathcal P_\Gamma\) modulo the subgroup generated by all \(R\). The images \(\overline T\) are symmetric, with identity (2). On \(\Gamma\times A\) the operation
\[
 (a,u)+(b,v)=(a+b,u+v+\overline T(a,b))
\]
therefore defines an abelian group: associativity is (2) and inverses are ordinary negatives since \(T(a,-a)=0\). Map each letter \(\langle g\rangle\) in (5) to \((g,0)\). The image of a parenthesis is \((0,\overline T(a,b))\). Thus the class of (4) is zero in \(A\), proving generation by the parallelograms.

## 4. Injectivity, including integral torsion

First let \(\Gamma\) be finitely generated, hence free abelian, and fix a basis \(g_1,\ldots,g_m\). Define a biadditive map \(B:\Gamma\times\Gamma\to W_\Gamma\) by
\[
 B(x,y)=\sum_{i<j}x_i y_j(g_i\wedge g_j).
\]
Then \(B(a,b)-B(b,a)=a\wedge b\). On each line stabilizer \(H\) this is zero, so \(B|_{H\times H}\) is symmetric. We need not assume it vanishes and cannot simply divide by two.

The subgroup \(H\) is free abelian of finite rank. In its own basis \(h_1,\ldots,h_r\), put
\[
 Q_H\Big(\sum n_i h_i\Big)=
 \sum_i\binom{n_i}{2} B(h_i,h_i)
 +\sum_{i<j} n_i n_j B(h_i,h_j).
\]
Here \(\binom n2=n(n-1)/2\) is integral also for negative integers. Then
\(Q_H(h+k)-Q_H(h)-Q_H(k)=B(h,k)\).

Choose point representatives modulo \(\Gamma\), with displacement \(F(x)\in\Gamma\) satisfying \(F(x+\gamma)=F(x)+\gamma\). On a representative line \(L\) of each orbit, choose representatives \(x_0\) modulo its stabilizer \(H\), and define
\[
 f_L(x_0+h)=B(h,F(x_0))+Q_H(h).
\]
Consequently \(f_L(x+h)-f_L(x)=B(h,F(x))+Q_H(h)\). For \(p,q\in L\) and \(\gamma\in\Gamma\) define the directed-segment value
\[
 c(p+\gamma,q+\gamma)
 =f_L(q)-f_L(p)+B(\gamma,F(q)-F(p)).
\]
This is well defined: changing \(\gamma\) to \(\gamma+h\), \(h\in H\), subtracts \(h\) from both point representatives, the two \(Q_H\) terms cancel, and the remaining changes cancel by biadditivity. The definition telescopes on every line. On translating by \(\gamma\), the segment value on \([p,q]\) changes by \(B(\gamma,F(q)-F(p))\), a point coboundary. Thus \(c(\partial P)\) gives a well-defined homomorphism \(\mathcal P_\Gamma\to W_\Gamma\), because endpoint terms cancel around every polygon. On the oriented parallelogram \(R(a,b)\), comparison of opposite edges gives
\[
 B(a,b)-B(b,a)=a\wedge b.
\]
This proves injectivity for finitely generated groups.

For any \(\Gamma\), a finite sum of symbols whose parallelogram image vanishes has a finite certificate in the quotient: a finite integer sum of translation differences exhibiting zero. The subgroup generated by all symbol vectors and all translating vectors in this certificate is finitely generated. The same relation holds there, so the sum of wedges vanishes in its \(W\) by the preceding argument, and maps to zero in \(W_\Gamma\). This proves injectivity in general. Signed area on \(R(a,b)\) is \(\det(a,b)\), completing Theorem 1.

## 5. From an additive certificate to a finite polytopal dissection

We give a direct argument in the plane. Dense cancellation in fact follows from [Kupers et al., Proposition 5.5](https://arxiv.org/pdf/2408.08081#page=33) using their property (Z) for oriented polygon pieces; this part of the proof is not a novelty claim.

Suppose \(\Gamma\) is dense and \(A,B\) have equal classes. Their indicators differ by a finite sum of translated differences of signed integer polygon functions. If their common area is zero the dissection is vacuous; otherwise each has nonempty interior.

Choose a full-rank lattice \(\Lambda_0\subset\Gamma\). On the compact torus \(\mathbb R^2/\Lambda_0\), finitely many translates by elements of \(\Gamma\) of the projected interior of \(A\) cover the torus, by density and compactness; similarly for \(B\). Let \(\Gamma_0\) be generated by a basis of \(\Lambda_0\), the finitely many covering translations, and all translations in the additive certificate. Saturate the lattice by taking
\[
 \Lambda=\Gamma_0\cap\operatorname{span}_{\mathbb Q}\Lambda_0.
\]
This is finitely generated of rank two with rational coordinates in the original lattice chart, hence is a lattice containing \(\Lambda_0\) with finite index. Saturation implies \(\Gamma_0/\Lambda\cong\mathbb Z^k\) for some \(k\ge0\). Its translation action on \(X=\mathbb R^2/\Lambda\) is free: an element fixing a point lies in \(\Lambda\). No density of this finitely generated subgroup is needed; the finite covering property descends to \(X\). In particular the argument includes dense groups such as \(\mathbb Q^2\) that need not contain a finitely generated dense subgroup.

Fold \(A,B\) over \(X\), keeping separate labels for the finitely many points above each torus point and their integer counts \(a,b\). These are polytopal data in a fixed fundamental box. Periodizing the certificate gives
\[
 a(x)-b(x)=\sum_{j=1}^m\big(q_j(x)-q_j(x-t_j)\big),\qquad t_j\in\mathbb Z^k ,
 \tag{6}
\]
with bounded integer polytopal \(q_j\). Here \(x+t\) means translation by the action of \(t\in\mathbb Z^k\). Discard the countable invariant union of all translates of the null exceptions to (6) when arguing orbitwise. If \(k=0\), counts coincide and one just matches the ordered labels in each fibre. Otherwise interpret (6) as bounded integer directed unit flows on each orbit, sending \(q_j(x)\) units from \(x\) to \(x+t_j\), reversing the direction for negative values. The net outgoing count is \(a-b\).

### 5.1. Uniform finite tiles of the orbit lattice

Use Euclidean norm on \(\mathbb Z^k\). Let \(R\) be a sufficiently large positive integer, specified by the estimates below. There is a polytopal marker set \(M\subset X\) such that on each orbit its marker sites have pairwise distances \(>2R\) and every site has a marker within distance \(2R\). Indeed each of the finitely many nonzero translations of norm \(\le2R\) moves every point a positive torus distance. Partition the torus into finitely many sufficiently small half-open polytopal cells so no cell meets any of its own translates by these elements. Go through the cells in order, adding to \(M\) all points of the current cell not within an orbit step of norm \(\le2R\) of a previously selected marker. These are finite polytopal operations. Separation and covering follow immediately.

In each orbit assign every lattice site to a nearest marker, breaking ties lexicographically using marker displacements from the site. This is invariant under changes of orbit origin. The finite tiles have radius \(\le2R\) around their markers. The corresponding closed continuous Voronoi cells in \(\mathbb R^k\) contain the ball of radius \(R\) around their markers and are contained in the ball of radius \(2R+\sqrt k\): round any continuous point to a lattice site and use the covering radius. The discrete cell is the lattice points thereof up to ties; all strictly interior lattice sites belong to it.

For any fixed radius \(s\), the number of sites of a tile \(D\) with some lattice point outside \(D\) within distance \(s\) is
\[
 O_k((s+\sqrt k)/R)\,|D| .
 \tag{7}
\]
For a direct verification, center the continuous cell \(K\) at its marker. By convexity and \(RB\subset K\), where \(B\) is the Euclidean unit ball, its outer \(h\)-offset is contained in \((1+h/R)K\), and \((1-h/R)K+hB\subset K\) for \(0<h<R\). The disjoint centered unit cubes about the counted boundary sites lie in the outer offset and outside the strictly inner region with \(h=s+2\sqrt k\): each counted site lies within \(s\) of \(\partial K\), including the possibility of a tie. The volume of this shell is at most
\(\big((1+h/R)^k-(1-h/R)^k\big)|K|\).
Also \(|D|\ge(1-2\sqrt k/R)^k|K|\) by rounding points of that scaled inner cell to the nearest lattice site in the strict interior. Taking \(R\) large relative to \(s+\sqrt k\) proves (7).

### 5.2. Enough genuine slots and the matching

By the two finite covers above there is a fixed \(s_0\) such that every site of every orbit has a site of positive \(a\) within \(s_0\), and likewise for \(b\). All sites of \(D\) except the boundary sites of (7) for \(s=s_0\) have these witnesses inside \(D\). A witness can serve at most \(\#(\mathbb Z^k\cap s_0B)\) sites. Hence, for all sufficiently large \(R\), each tile has
\[
 \sum_{x\in D}a(x)\ge c|D|,\qquad
 \sum_{x\in D}b(x)\ge c|D|
 \tag{8}
\]
for a fixed \(c>0\). The covering translations and \(c\) are chosen before \(R\).

Only sites in the boundary of (7) for \(s=\max_j |t_j|\) are endpoints inside \(D\) of flows crossing its boundary. Each site is incident to at most \(2\sum_j\|q_j\|_\infty\) flow units, hence for sufficiently large fixed \(R\), fewer than \(c|D|\) units enter or leave \(D\) across its boundary. In view of (8), assign distinct real source slots of \(D\) to all its outgoing units and distinct real target slots to all its incoming units, in fixed lexicographic order. Match each assigned outgoing slot to the target assigned to the same unit in the neighboring tile. Summing (6) over \(D\) shows that the remaining source and target counts in \(D\) are equal. Match them within \(D\) in fixed order.

All these assignments are finite-range polytopal rules. A site locates its marker within \(2R\); to enumerate the tile one checks assignments of sites within \(2R\) of that marker, each by another \(2R\) search. A crossing flow has bounded length, so the same bounded searches enumerate the neighboring tile. Relative lattice displacements, flow labels and unit indices allow intrinsic lexicographic ordering with no choice of global orbit origin. There are finitely many possibilities. Their tests involve only finitely many translates of the marker, label, and integer flow regions. Thus the resulting matched displacement is constant on pieces of a finite polytopal partition up to null seams. Choose a lift in \(\Gamma_0\) of each displacement, then refine at the finitely many encountered fundamental-domain walls to unfold the matched slots in \(A,B\). The extra corrections are lattice translations in \(\Lambda\), so all displacements lie in \(\Gamma\). This yields the desired finite polytopal dissection. The converse follows by adding the relations of the pieces.

If \(D:W_\Gamma\to\mathbb R\) is injective, equal area and flags give equality in \(\mathcal P_\Gamma\) by Theorem 1, and hence actual equidecomposition for dense \(\Gamma\). Conversely, a nonzero element of \(\ker D\) can be represented as a finite signed sum of oriented parallelograms; separate the positive and negative ordinary indicators in that sum by auxiliary translations in \(\Gamma\) to make each list disjoint. These two planar polytopes have equal area and zero proper flags but different classes by Theorem 1. This proves Theorem 2. \(\square\)

## 6. Rank and parallelogram consequences

If each line stabilizer has rational rank at most one, \(W_\Gamma=\bigwedge^2_{\mathbb Z}\Gamma\). In this case the positive-area parallelograms with edge pairs in \(\Gamma\), ordered with positive determinant and placed at arbitrary base points, are \(\Gamma\)-equidecomposable if and only if their two oriented wedges agree. The necessity follows from Theorem 1: changing the base point of one such parallelogram does not change its class, since it is a fundamental parallelogram of the edge lattice, and any translate can be recut into that fundamental domain by its own lattice shifts, finitely many on a bounded set.

For the converse no density is needed. In \(\operatorname{span}_{\mathbb Q}\Gamma\) equal nonzero decomposable wedges have the same two-dimensional rational supporting plane: the plane of \(a\wedge b\) is exactly \(\{z:z\wedge a\wedge b=0\}\), by extending the pair to a rational basis. The subgroup generated by the four edge vectors is a rank-two lattice in the real plane since it lies in rational combinations of either real-independent pair with bounded common denominators. Each parallelogram periodizes to its edge-lattice index on this common lattice. Those indices agree by equality of areas; matching the finitely many folded slots over the common lattice gives the required polytopal dissection.

Moreover \(D\) is always injective if \(\operatorname{rank}_{\mathbb Q}\Gamma\le3\), even without the line hypothesis. A given bivector comes from a finitely generated free subgroup of rank at most three. Every integral bivector there is decomposable over the integers: in rank three, identify \(\bigwedge^2\mathbb Z^3\) with the dual lattice by the volume pairing, write the corresponding nonzero covector as a positive integer times a primitive one, and choose a basis in which the primitive covector is the last coordinate (Bézout). The bivector is then an integer multiple, up to sign, of the wedge of the first two basis vectors. Lower ranks are immediate. Determinant zero therefore makes the representative a collinear wedge, which is killed in \(W_\Gamma\). In particular rank four is minimal among **dense planar** subgroups exhibiting incompleteness, by Theorem 2 and the explicit counterexample in the companion note. The cancellation argument above makes no general assertion for nondense groups.

## 7. Context for the two steps

* [Dupont, *Scissors congruences, group homology and characteristic classes*, Chapters 2 and 4, especially Proposition 4.7 and (4.8)](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/Dupont_Scissors_congruences.pdf#page=38), describes scissors groups by chains and identifies the homology of torsion-free abelian groups with exterior powers, with parallelepipeds as geometric representatives. Chapter 4 treats the full translation group of the vector space. The argument above specializes these algebraic ideas to arbitrary subgroups of the real plane, identifies which boundary data the affine flags detect, and gives a direct integral proof without taking a homology computation as a black box.
* [Matui, Lemma 6.3 and Theorem 6.12](https://arxiv.org/pdf/0909.1624#page=19), gives a Voronoi proof of almost finiteness for free integer-lattice actions on zero-dimensional spaces and identifies equality in degree-zero homology with equivalence of full clopen sets in the almost-finite setting. The marker and boundary-flow argument of §5 is the polytopal, labelled version of that mechanism; the general cancellation principle is not claimed as new. The two finite covers ensure the relevant fullness even if the selected finitely generated subgroup is not dense. Compare also [Lev–Liu, Theorem 5.1 and Remark 5.2](https://arxiv.org/pdf/1804.09920#page=19), which explicitly distinguish a statement in the polytope group from actual dissection.
* [Etkind–Grepstad–Kolountzakis–Lev, §5.8](https://arxiv.org/pdf/2511.21148#page=18), give a higher-dimensional cut-and-project counterexample to inferring a polytopal dissection from bounded-distance equivalence. Their two windows there are distinguished by a codimension-one invariant of Grepstad–Lev type. Here the hypotheses instead include equality of **all** the indicated flags. Questions about allowing arbitrary measurable pieces are distinct.

## 8. Planar completion: nondense subgroups

The density restriction in Theorem 2 can in fact be removed **in dimension two**, by treating thin horizontal fibres separately. This section is independent of any unproved general cancellation principle in higher dimensions.

**Theorem 3.** For every additive subgroup \(\Gamma\subset\mathbb R^2\), equality of polygon classes in \(\mathcal P_\Gamma\) is equivalent to an actual finite polytopal dissection by \(\Gamma\)-translations. In particular, area and the affine \(\Gamma\)-flags are complete precisely when \(D:W_\Gamma\to\mathbb R\) is injective. This always holds for nondense planar subgroups. Hence rank four is minimal among *all planar subgroups* exhibiting incompleteness, and the dense two-parallelogram example attains it.

**Proof.** The dense case is Theorem 2. For a discrete subgroup, fold along that subgroup, using a fundamental strip if its rank is one. Compact supports encounter only finitely many translates of the strip or cell. The additive certificate gives identical multiplicities by periodization, and sorting labels on their finite common polytopal partition gives the dissection. For the trivial group equality of the indicators suffices.

Suppose \(\Gamma\) is neither dense nor discrete. Its closure contains a line: take nonzero elements tending to zero with unit directions converging to a vector \(e\); integer multiples approximate every \(te\). Choose the line horizontal. The closed subgroup is a product of this line and a closed subgroup in the second coordinate, since the horizontal direction can be subtracted. As it is proper, the latter subgroup is either zero or discrete cyclic. In the latter case the second-coordinate projection of \(\Gamma\) is the whole cyclic group by density in its closure. Scale and shear so one element projecting to the positive generator is \((0,1)\). In either case we have
\[
 \Gamma=G\times J,\qquad J=\{0\}\ \text{or}\ \mathbb Z,\qquad
 \overline G=\mathbb R.
\]
Indeed approximation to points on the horizontal line eventually uses second coordinate zero. Invertible changes of real coordinates preserve additive certificates and polytopal dissection by the transformed group.

Take a finite additive certificate for \(1_A-1_B\). If \(J=\mathbb Z\), first fold in the vertical coordinate to \(0\le y<1\), keeping separate labels for the copies of \(A,B\). If \(J=\{0\}\), retain the bounded vertical range encountered. In both cases the resulting nonnegative integer multiplicities \(a(x,y),b(x,y)\) on the strip satisfy
\[
 a-b=\sum_i\big(q_i(x,y)-q_i(x-g_i,y)\big),\qquad g_i\in G,
 \tag{9}
\]
for compactly horizontally supported, piecewise-polytopal integer \(q_i\). The identity follows by vertical periodization in the first case. As usual all seams can be ignored.

Triangulate all pieces and cut the vertical range at finitely many levels so on each resulting nonempty open interval \(I\) every labelled horizontal slice is a fixed finite list of intervals with affine endpoints \(f(y)\), \(y\in I\). For the \(q_i\) signed labels are allowed. In (9) include the translated copies as well. Refine at all isolated coincidences of the finitely many endpoint graphs. Integrating (9) in \(x\) gives a common total length \(L(y)\) on both sides, counting multiplicities of \(A,B\). It is affine on \(I\); equality a.e. thus gives equality throughout \(I\). Moreover, for each class of endpoint functions modulo addition of a constant in \(G\), the signed number of endpoints in \(a\) equals that in \(b\), with sign \(+1\) for a left endpoint and \(-1\) for a right endpoint. To see this, take the horizontal jumps of (9). Distinct affine graphs do not meet inside \(I\), except when identical, so coefficients of each graph agree. In every class the jumps from \(q_i\) and its translate cancel. This is an identity of affine **functions**, not merely pointwise equivalence for some varying displacement.

If \(L=0\) identically there is nothing to match. Otherwise there are two cases.

* **Uniformly positive length.** If \(\inf_I L>0\), on each side and at every level there is an interval of length at least a fixed \(\epsilon>0\), since the number of labelled intervals is bounded. Choose any positive \(g_0\in G\). On the circle \(\mathbb R/g_0\mathbb Z\), a sufficiently fine finite net from \(G\) meets every translate of every interval of length \(\epsilon\), uniformly over the vertical parameter. Thus finitely many horizontal translations of each projected support cover the whole cylinder \((\mathbb R/g_0\mathbb Z)\times I\). Generate a finite-rank group from the certificate shifts, \(g_0\) and this net, and saturate \(g_0\mathbb Z\) within it as in §5. The covering property persists. The free quotient action is purely horizontal, and (9) folds into the bounded integer flow of (6). The proof in §5 applies verbatim: markers can be chosen using a finite partition of the horizontal circle into small intervals times \(I\); the flow, label and all finitely translated decision regions on this bounded cylinder are polytopal. In quotient rank zero just pair the slots. Hence there is a finite labelled matching by horizontal translations in \(G\).

* **Vanishing length at one endpoint.** If \(\inf_I L=0\), affine nonnegativity and nontriviality imply \(L(y)\to0\) at one endpoint \(y_0\) of \(I\). Every labelled interval on either side collapses to one base point there, as its length is bounded by \(L(y)\). With \(s=|y-y_0|>0\), its endpoints are \(c+\alpha s,\ c+\beta s\), \(\alpha<\beta\), with the same \(c\) for both endpoints. The affine endpoint class modulo \(G\) is exactly the pair \((c+G,\text{slope})\). For each of the finitely many base classes \(c+G\), translate all its labelled intervals on both sides by fixed elements of \(G\) so that their bases coincide. This is a legitimate temporary alignment of **labelled copies**, allowing overlaps. The signed endpoint counts at every slope now agree. Hence the two multiplicity functions for that base class coincide on every horizontal slice, since they have identical jumps and vanish far to the left. Match the aligned slots by sorting them on each cell between the finitely many affine graphs. Undoing the alignments gives an actual piecewise translation matching by \(G\).

Finally put the finitely many slabs together and unfold the vertical labels. The latter adds only elements of \(J\) to the vertical displacements. This proves cancellation in the nondense case.

It remains to check the assertion about \(D\). In the discrete case rank is at most two. For \(G\times\{0\}\) every wedge is collinear, so \(W=0\). For \(G\times\mathbb Z\), every symbol modulo collinear wedges is
\[
 (x,m)\wedge(y,n)=(nx-my,0)\wedge(0,1).
\]
Sums combine by additivity and the determinant reads off \(nx-my\). Thus \(D\) is injective. A coordinate change merely rescales all determinants by the same nonzero factor. Theorem 1, §6 and the explicit rank-four counterexample give the final claims. \(\square\)
## 9. Actual torsion of every order, witnessed by two rectangles

Fix \(N\ge2\), let \(u=(1,0),v=(0,1)\), \(\alpha=\sqrt2,\ \beta=\sqrt3\), and use the rank-four dense subgroup with basis
\[
 a=u,\qquad b=\alpha u,\qquad
 c=(v-u)/N,\qquad d=(\beta v-\alpha u)/N .
\]
Indeed \(a,b,a+Nc=v,b+Nd=\beta v\) form a rational basis of the same span, and the subgroup contains the two dense axis subgroups generated respectively by \(1,\alpha\) and \(1,\beta\). To avoid confusion, lowercase \(d\) in this section is a vector.

For the closed rectangles
\[
 A=[0,1]\times[0,\beta/N],\qquad B=[0,1/N]\times[0,\beta]
\]
and any positive integer \(m\), **\(m\) copies of \(A\) are \(\Gamma\)-equidecomposable to \(m\) copies of \(B\) by finite unrestricted polytopal pieces if and only if \(N\mid m\)**. Copies can be treated as labelled or concretely placed disjointly, for example by translating copy \(j\) by \(3j a\) on either side. These placements and their reversals use \(\Gamma\)-translations.

For the proof, \(A\) is equivalent to \(P(a,d)\): every horizontal section of that parallelogram is a unit interval, and wrapping its first coordinate modulo 1 by multiples of \(a\) produces \(A\). Similarly translate \(P(\beta v,c)\) by \(-c\), so the horizontal range is \([0,1/N]\), and wrap each vertical interval of length \(\beta\) by multiples of \(\beta v=b+Nd\), obtaining \(B\). These are finite polytopal cuttings by the finitely many grid lines meeting the parallelograms. Both ordered generating pairs have positive determinant \(\beta/N\).

Write
\[
 U=a\wedge b,\qquad V=(a+Nc)\wedge(b+Nd)
\]
in the integral exterior square before quotienting. The entire subgroup generated by collinear wedges is precisely \(\mathbb Z U+\mathbb Z V\). To see this use the rational basis \(a,b,v,\beta v\). The four mixed determinants \(1,\beta,\alpha,\alpha\beta\) are rationally independent, as follows from the basis of the biquadratic field \(\mathbb Q(\sqrt2,\sqrt3)\). Thus any determinant-zero bivector is in the rational span of \(U,V\); if decomposable it lies on one of the two axes of this span, by the two-row minor identity (or by squaring it in the exterior algebra). Both \(U,V\) are primitive in the integral exterior square: each has coefficient 1 at \(a\wedge b\) in the original basis. An integral vector on either rational line therefore is an integer multiple of the indicated generator, and both are collinear wedges.

The difference of the rectangle classes corresponds, by Theorem 1, to
\[
 Z=a\wedge d+c\wedge(b+Nd)=(V-U)/N .
\]
This has exact order \(N\) in \(W_\Gamma\): \(U,V\) are rationally independent, so \(mZ\in\mathbb Z U+\mathbb Z V\) precisely for \(N\mid m\). This proves necessity. Sufficiency also has a direct construction. For \(j=0,\ldots,N-1\), shift copy \(j\) of \(A\) by \(jd\), then wrap horizontally modulo 1 by multiples of \(a\). The resulting horizontal strips make \([0,1]\times[0,\beta]\). Shift copy \(j\) of \(B\) by \(-jc\), then wrap vertically modulo \(\beta\) by multiples of \(\beta v\); the resulting vertical strips make the same rectangle. Repeat in batches of \(N\).

In particular every real-valued additive \(\Gamma\)-invariant agrees on \(A,B\), by the \(N\)-copy dissection, yet one copy cannot be dissected to the other even with arbitrary polygonal cut directions. This is a failure of removing a common *multiplicity*, not of cancellation of a common additive summand as in Theorem 3.

**Comparison.** [Laczkovich, *Invariant signed measures and the cancellation law*, Example 1](https://doi.org/10.1090/S0002-9939-1991-1036988-2), as described in [Kiss–Laczkovich, discussion following Corollary 1.2](https://arxiv.org/pdf/2507.08608#page=3), already gives failure of the corresponding multiplicity law for a translation subgroup in the ring generated by axis-parallel rectangles. In particular the two-rectangle motif and the idea of doubling are not claimed as new. Here all directions in the polygonal dissection are allowed, the group is finitely generated, and the order can be prescribed arbitrarily. Indeed a group containing a full line presents a different planar situation: after coordinates it is \(\mathbb R\times G\), and for any nonzero \(g_0\in G\) the relation
\[
 (t,0)\wedge(0,g)
  =(tg/g_0,0)\wedge(0,g_0)
\]
holds in \(W\), by expanding the collinear wedge of \((t,g_0)\) and \((tg/g_0,g)\). Thus determinant is injective for that group, so the rectangle-ring obstruction for such a group cannot automatically persist when arbitrary polygonal pieces are allowed.
