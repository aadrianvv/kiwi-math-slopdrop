# The generic first self-intersection window of the depth-two Tverberg region

Independently checked companion to the [depth-two projective-type manuscript](tverberg-depth-two-projective-type.md). The projective parametrization of the Radon region is due to [Soberón, arXiv:2605.21305, §2](https://arxiv.org/html/2605.21305v2); the new assertions concern the topology and the first finite-collision regime.

For \(n\) labelled points in \(\mathbb R^d\), put \(r=n-d-1\ge2\). A generic configuration here means one in a fixed Zariski-open dense set of configurations for the specified \(n,d\), described explicitly by rank conditions below.

**Theorem.** For generic configurations the following hold.

1. If \(n\ge3r\), the depth-two Tverberg region \(D_2\) is homotopy equivalent to \(\mathbb RP^{r-1}\).
2. If \(n=3r-1\) and \(r\ge3\), then
\[
             D_2\simeq \mathbb RP^{r-1}\ \vee\ \bigvee_{j=1}^b S^1
\]
for a finite nonnegative integer \(b\). More exactly \(b=\sum_y(\#\Phi^{-1}(y)-1)\), over fibers \(y\) of the projective Radon map \(\Phi\) containing a pair without a common signed part. These exceptional fibers are finite and there are only finitely many of them. There is a nonempty Euclidean-open set of configurations where the generic rank conditions hold and \(b\ge1\).

Neither assertion purports to classify all configurations below the corresponding threshold nor to compute \(b\).

## 1. Rank conditions for pairs of partitions

Keep the notation \(A,A_0,L\) from the projective-type manuscript: \(L\) is the nullspace of the augmented point matrix \(A\), and \(\Phi([u])=A_0|u|/\|u\|_1\) parametrizes all \(D_2\). Let \(B\) be an \(n\times r\) Gale matrix with column span \(L\), and \(a_i\in\mathbb R^r\) its rows, regarded as vectors. They sum to zero. Write \(u=B U,v=B V\) for two normalized representatives with the same image. Then \(|u|-|v|\in L\), so there is \(W\in\mathbb R^r\) with, for some assignment of the four joint sign types \((\epsilon_i,\eta_i)\),
\[
             \langle a_i,\epsilon_i U-\eta_i V-W\rangle=0
                       \qquad(1\le i\le n).
\tag{3}
\]
Choose either sign at a zero. If any sign type occurs at least \(r\) times, ordinary affine general position and the main manuscript's support argument prove that suitable orientations of \(u,v\) have exactly the same negative part. It is thus enough to consider assignments in which every type occurs fewer than \(r\) times.

For each such assignment, the rank of the system (3) is generically \(\min(n,3r)\) whenever \(n\ge3r-1\). Here is an explicit zero-row-sum witness. Write \(c_{\epsilon,\eta}=(\epsilon,-\eta,-1)\). Any two or three distinct \(c\)'s are independent. If \(n\ge3r\), choose \(3r\) indices, with numbers of the four types \(a_\alpha'\le r\). Distribute these across the \(r\) coordinate axes, three different types per axis. This is possible by omitting type \(\alpha\) from exactly \(r-a'_\alpha\) axes; all omissions total \(r\), one per axis. On each axis put the three corresponding Gale rows \(e_j,e_j,-2e_j\). Unchosen rows are zero. On each coordinate the three scalar constraints are independent, and the witness rows sum to zero. If \(n=3r-1\), allocate all the indices across the axes, two different types on one axis and three on every other. The total number of omissions is \(r+1\), and every type is omitted at least once, so first omit two different types on one axis, then allocate one remaining omission at every other axis. On the two-row axis use \(e_j,-e_j\), and use the same three-row scheme elsewhere. This gives rank \(3r-1\).

The nonvanishing minors from these witnesses, over finitely many sign assignments, prove a Zariski-open dense condition in the space of Gale matrices whose rows sum to zero. Ordinary affine general position can be imposed simultaneously: nonvanishing of every \(r\)-row minor of \(B\) is another nonempty Zariski-open condition (for any one \(r\)-subset put unit rows there and carry their negative sum in an unused row). The algebraic condition descends to configurations: ranks are invariant under a change of basis of \(L\), and on the open chart where the first \(d+1\) columns of \(A\) are independent, a Gale basis is a rational function of the point coordinates. Every rank-\(r\) Gale subspace in \(\mathbf 1^\perp\) arises from choosing a basis of its annihilator including \(\mathbf 1\) for the augmented rows; the simultaneous full-spark Gale condition ensures the resulting point array is in that chart. Thus the rational minors are not identically zero and define a Zariski-open dense subset of point arrays.

## 2. From finite exceptional identifications to the wedge

Call two projective representatives related if, after choosing their unit-\(\ell^1\) signs separately, they have the same negative part. A distinct related pair has negative support of size at most \(r-1\) by affine general position. This short side, if it exists, has a unique orientation: both sides of size at most \(r-1\) would force \(n\le3(r-1)\) since at most \(r-1\) coordinates vanish. Therefore relatedness is an equivalence relation, and a nonsingleton class is precisely the polytope \(E(b)\) in the main manuscript for its common negative part. Every class lies in a single fiber of \(\Phi\).

For \(n\ge3r\), any not-related pair would satisfy a full-rank (3), which is impossible for nonzero representatives. Every fiber is therefore one contractible class, and the Lacher argument in the projective-type manuscript applies.

For \(n=3r-1\), every not-related pair belongs to one of the systems (3) with one-dimensional kernel. Each such kernel determines at most one projective pair, even allowing zero coordinates and different assignment conventions. Thus there are finitely many such pairs. Any fiber containing one has at least two equivalence classes. If one class in this fiber had more than one point, it would be a nontrivial convex polytope, hence would give infinitely many not-related pairs with any point in a different class. Therefore exceptional fibers are finite sets of isolated points. All nonexceptional fibers are one contractible class.

For clarity, the topological step can be done without any general quotient-decomposition theorem. Triangulate the finite polyhedron \(D_2\) with all exceptional \(y\) as vertices. Around such a vertex with \(\ell=\#\Phi^{-1}(y)\), choose mutually disjoint open neighborhoods \(V_1,\ldots,V_\ell\) of its \(\ell\) preimages, and a sufficiently small conical star \(U\) of \(y\) so that \(\Phi^{-1}(U)\subset\bigcup_i V_i\). This is possible by properness. The open sets \(\Phi^{-1}(U)\cap V_i\) are also relatively closed in \(\Phi^{-1}(U)\), being a disjoint cover. On \(U\setminus\{y\}\) every fiber is connected, so the sets of points whose preimages lie in \(V_i\) give a clopen partition there (restriction of the quotient map to an open saturated preimage is still quotient). Each group is a union of link components, and none is empty: near each preimage \(x_i\) there are other projective points not mapping to \(y\), since that fiber is finite and \(r\ge2\). Use disjoint such stars, and split each exceptional apex into \(\ell\) separate apices, coning from them over the corresponding partition of the link. Denote the resulting finite polyhedron by \(D'_2\).

The map \(\Phi\) lifts continuously to \(D'_2\), with \(x_i\) going to the corresponding split apex. Indeed, near \(x_i\) all images other than the apex lie on the appropriate branch and approach its vertex, while away from exceptional fibers the lift is just the original map. The lift is onto and has contractible compact fibers. Lacher again gives \(D'_2\simeq\mathbb RP^{r-1}\). The original \(D_2\) is obtained by identifying the \(\ell\) apices in each split class. For each class add \(\ell-1\) edges forming a tree on those apices, and then collapse the tree to a point. Adding each edge to the connected polyhedron wedges on one circle up to homotopy, by choosing paths of its endpoints to a common basepoint. Collapsing each contractible tree subcomplex is a homotopy equivalence. This proves the wedge formula.

## 3. Actual crossings in the critical residue

For \(r=3,n=8\), take two Gale rows in each type \((\epsilon,\eta)\):
\[
           a=(\epsilon x,\eta y,x-y),\qquad (x,y)=(1/2,1),(3/2,1).
\tag{4}
\]
The column sums vanish, their signs against \(U=e_1,V=e_2\) are strictly of the designated type, and they satisfy (3) with \(W=e_3\). For each type the two rows span the plane perpendicular to \(c_{\epsilon,\eta}\). Thus any solution \((U',V',W')\) must send each \(c_{\epsilon,\eta}\) into its own line by the matrix with these three columns. Any three of the \(c\)'s are independent and their unique dependence has all coefficients nonzero, so such a matrix is scalar. This proves rank eight of (3).

For \(r>3\), embed these rows in the first three coordinates and, for each extra coordinate \(j\), add \(e_j,e_j,-2e_j\) with any three distinct types, increasing \(n\) by three. Rank increases by three each time. Every type still occurs at most \(r-1\) times. To make the extra rows strictly of their assigned sign types against \(e_1,e_2\), add \((\epsilon\delta,\eta\delta,0)\) in their first three coordinates, with \(\delta>0\) small. Their first-three-coordinate sum can be canceled by slightly rescaling the core rows, which span \(\mathbb R^3\). Rescaling preserves their planes and strict signs, and the added first-three entries obey (3) with \(U=e_1,V=e_2,W=e_3\). The total row sum is zero, the rank \(3r-1\) persists, and the described triple is still in the kernel.

There is an open neighborhood of this witness among all zero-row-sum Gale matrices in which that system has a one-dimensional kernel, with some triple close to \((e_1,e_2,e_3)\) by solving a fixed nonzero minor. All prescribed signs stay strict there and \(U,V\) remain independent. Hence \(|BU|-|BV|=BW\), which by the zero column sums gives \(\|BU\|_1=\|BV\|_1\). Normalizing both gives two distinct projective points with equal \(\Phi\) image. All four strict sign types occur, so they cannot have one common signed part under any orientations. The neighborhood intersects the simultaneous generic set from §1, and its intersection is still open, furnishing the stated configurations with nonzero \(b\). These conditions also hold on a nonempty open set of point configurations: at any such full-spark Gale subspace choose an augmented realization, then vary the points slightly and choose a continuous Gale basis equal to the selected basis at that realization.
