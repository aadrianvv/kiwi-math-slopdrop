# Five, not four, on the sphere products of Raanes

**Scope.** [Raanes, arXiv:2608.07818v1](https://arxiv.org/abs/2608.07818v1), Lemmas 2.6, 3.4–3.6 and Theorem 3.7, proposes four colors for a family of products of two generalized Borsuk graphs, while both individual chromatic numbers grow. [Zeiss, arXiv:2610.41977, §3.1 footnote](https://arxiv.org/pdf/2610.41977#page=10) reports a gap and a correction giving five colors, crediting communication with Raanes. We claim no priority for that upper bound. Our main result is the **opposite bound** for this witness family: four colors are impossible, irrespective of how a coloring is constructed. This does not decide the unrestricted four-color assertion for other graph families.

For an isometry \(R\) of a sphere use \(B_R(X,\epsilon)\) with vertices \(X\) and adjacency if one endpoint lies within angular distance \(<\epsilon\) of the \(R\)-image of the other endpoint. We only need \(\epsilon>0\) smaller than the minimum displacement, to avoid loops. For an odd prime \(p\), write \(Jx=-x\) on \(S^m\) and \(Ky=e^{2\pi i/p}y\) on a complex unit sphere \(S^n\) with \(n\) odd. Use the categorical product, i.e. adjacency in both factors.

**Theorem.** Suppose
\[
  m>2p,\qquad n\ge4p+5.
\]
Then
\[
 \chi\big(B_J(S^m,\epsilon)\times B_K(S^n,\epsilon)\big)\ \ge\ 5.
\]
If \(p\ge11\), equality holds for all sufficiently small \(\epsilon>0\) (depending on the dimensions). This also holds with independent sufficiently small radii. In particular for each sufficiently large fixed prime the products in the high-dimensional construction are not four-colorable. Finite subproducts requiring five colors exist by compactness, though of course not every subproduct requires five.

## 1. The target of a hypothetical coloring

Write \(H=\operatorname{Hom}(C_{2p},K_4)\) in its polyhedral model. Its points are \(2p\)-tuples \(P=(P_i)_{i\in\mathbb Z/(2p)}\) of probability vectors on four colors with \(\mathrm{supp}(P_i)\cap\mathrm{supp}(P_{i+1})=\varnothing\). This is a finite complex, a union of products of simplex faces. Since the sizes of consecutive supports sum to at most four, \(\sum_i|\mathrm{supp}(P_i)|\le4p\) and \(\dim H\le2p\). The shift \(T:P_i\mapsto P_{i+1}\) (meaning \((TP)_i=P_{i+1}\)) acts cellularly. Put \(A=T^p,\ B=T^2\), of orders dividing 2 and \(p\).

On \(X=S^m\times S^n\) put \(T=(J,K)\), so \(A=(J,1), B=(1,K^2)\). A proper four-coloring induces a continuous equivariant map \(F:X\to H\). Indeed, take a finite partition of unity subordinate to small balls in the product maximum metric, of radii less than a third of the smaller graph radius and small enough that the centers of balls at \(x\) and \(Tx\) differ in each coordinate. At \(x\) take the color distribution of the chosen centers weighted by the partition. Supports at \(x\) and \(Tx\) are disjoint by adjacency of all relevant pairs of centers. Read off these probability vectors at \(x,Tx,\ldots,T^{2p-1}x\). No regularity of the original coloring is needed.

## 2. The parity cover

Map \(H\) continuously to loops in \(S^2\), regarded as the unit sphere of the coordinate-sum-zero space in \(\mathbb R^4\). For \(t=i+s,\ 0\le s\le1\), let
\[
 \gamma_P(t)=
 \frac{(-1)^i\big(P_i-[(1-s)P_{i-1}+sP_{i+1}]\big)}
 {|P_i-[(1-s)P_{i-1}+sP_{i+1}]|}.
\]
The two distributions in the difference have disjoint support; endpoints match between successive formulas. Identify \(t\) modulo \(2p\) with \(e^{\pi it/p}\) on the circle. Then
\[
  \gamma_{AP}(z)=-\gamma_P(-z),\qquad
  \gamma_{BP}(z)=\gamma_P(e^{2\pi i/p}z).
\]

Over \(P\) take the two classes of disk fillings \(f:D^2\to S^2\) of \(\gamma_P\), where two fillings are equivalent if gluing them along their boundary has even degree. Fillings exist by simple connectivity, and both parities occur by inserting a degree-one sphere in a small interior disk. Parity differences add by canceling the common filling in the relative fundamental chains modulo 2. This defines a double cover \(\widehat H\to H\): near a given boundary loop transport fillings to any uniformly close loop by adding a collar of shortest geodesics. On sufficiently small neighborhoods three such collars compose up to homotopy, since three nearby corresponding points lie in a geodesically convex ball. Thus these are local trivializations with locally constant transition permutations. Write \(D\) for the sheet involution.

There are commuting lifts
\[
 \widehat A f(z)=-f(-z),\qquad
 \widehat B f(z)=f(e^{2\pi i/p}z)
\]
over \(A,B\), respectively, commuting with \(D\) and satisfying \(\widehat A^2=\widehat B^p=1\). They preserve the equivalence relation, and geodesic transport proves continuity. We need two facts:

* **\(\widehat A\) is free.** Over an \(A\)-fixed point, gluing a filling \(f\) and \(-f(-z)\) along their common boundary gives an antipodal map of \(S^2\) to \(S^2\) in the two-hemisphere model with antipode exchanging disks and sending \(z\) to \(-z\). Its degree is odd by the odd-map theorem. Hence the sheets are exchanged.
* **\(D\widehat A\) swaps two distinguished pieces of the \(\widehat B\)-fixed set.** Over a \(B\)-fixed point the vectors alternate between two values. Its loop is constant, and the constant filling gives a continuous preferred sheet. Both sheets are fixed by \(\widehat B\), as it has odd order on each two-point fiber, and there are no other fixed points. The constant sheet and its other sheet thus form two disjoint closed pieces. Since \(\widehat A\) preserves the constant sheet, \(D\widehat A\) exchanges them.

As \(X\) is simply connected, \(F\) lifts to \(\widehat F:X\to\widehat H\). Since \(X\) is connected and \(\widehat B\) has odd order, this lift is necessarily \(B,\widehat B\)-equivariant: a deck discrepancy would be uniform and would persist after the \(p\)-th power. For \(A\) it intertwines either \(\widehat A\) or \(D\widehat A\). In the first case restriction to \(S^m\times\{y\}\) gives a \(\mathbb Z/2\)-map from \(S^m\) to the free involution complex \(\widehat H\) of dimension at most \(2p<m\), contradicting Dold's theorem. Triangulations here and below can be obtained by subdividing the polyhedral complex equivariantly and lifting simplices to the double cover. Thus we must have equivariance with \(A'=D\widehat A\).

## 3. The odd-primary obstruction

Choose disjoint open neighborhoods \(W_+,W_-\) of the two closed pieces of \(\widehat H^{\widehat B}\), exchanged by \(A'\) and each invariant by \(\widehat B\). This is possible in a metric averaged over the finite group, with closures also disjoint. Away from the fixed set, \(\widehat B\) acts freely since \(p\) is prime.

Work over \(\mathbb F_p\) and form
\[
 Y=X/\langle B\rangle = S^m\times L_p^n .
\]
Let \(u\in H^2(Y;\mathbb F_p)\) be the reduced first Chern class from the character sending the generator of this cyclic cover to \(e^{2\pi i/p}\). This is a nonzero scalar multiple of the usual lens-space generator, so \(u^{2p+2}\ne0\) since \(n\ge4p+5\). For example \(S^n/C_p\to\mathbb CP^{(n-1)/2}\) is the circle bundle of Chern class \(p\) times a generator up to sign, so pullback in mod-\(p\) cohomology is injective by the Gysin sequence. The tautological line pulls back to the character line for the scalar action up to duality; using \(K^2\) changes the generator by a unit.

Let \(U_\pm=\widehat F^{-1}(W_\pm)/\langle B\rangle\), disjoint open subsets exchanged by \(A\). On \(Y\setminus(U_+\cup U_-)\), our cyclic cover is pulled back from a free-action locus of \(\widehat H\), via equivariance. The latter quotient has cohomology zero above \(2p\). Indeed after subdivision the fixed set is a subcomplex, and its complement equivariantly retracts to the subcomplex on vertices of the barycentric subdivision corresponding to faces not contained in the fixed set (renormalize their barycentric weights). Its free quotient has dimension at most \(2p\). It follows that \(u^{p+1}\) vanishes outside \(U_+\cup U_-\).

Consequently
\[
  u^{p+1}=a_++a_-,
 \quad a_\pm\in\operatorname{im}\big(H^{2p+2}(Y,Y\setminus U_\pm)\to H^{2p+2}(Y)\big).
\]
For the support decomposition, lift to the relative class by the exact sequence and split by relative Mayer–Vietoris, since the complements of the two neighborhoods have interiors covering \(Y\) (their closures are disjoint before taking complements). The relative cup product gives \(a_+a_-=0\), since the complements cover \(Y\). As \(A\) preserves \(u\), average this decomposition with its swapped pullback under \(A\) so \(a_-=A^*a_+\), using \(2\ne0\) in the field. For odd \(m\), \(A\) is isotopic to the identity and hence \(a_-=a_+\). For even \(m>2p\), we may from the start restrict the first sphere to its odd-dimensional equator \(S^{m-1}\), still of dimension \(>2p\). Thus in either case \(u^{2p+2}=4a_+a_-=0\), a contradiction. This proves the lower bound.

## 4. Attaining five

We give a proof of the five-color upper bound for completeness. The correction reported by Zeiss already gives the five-color scale; the representation below only needs a standard obstruction argument with compatible Sylow homotopies.

Put \(G=C_{2p}=P\times Q\) with \(P\) of order 2, \(Q\) of order \(p\). Let its generator act on \(V=S^3\subset\mathbb C^2\) by
\[
  R(z,w)=(-z,e^{2\pi i(p-1)/(2p)}w).
\]
The two Sylows have fixed points \(v_P=(0,1)\) and \(v_Q=(1,0)\), and \(G\) acts trivially on homotopy groups because the rotations are isotopic to the identity and \(V\) is simply connected.

**Extension claim.** Every finite-dimensional free simplicial \(G\)-complex (with no nontrivial simplex stabilizers) maps equivariantly to \(V\).

Use \(E\) the countable join of copies of \(G\) with diagonal translation, ordering by the copies. Its augmented simplicial chains give a free resolution for \(G\) and for each subgroup, exact by coning finite cycles to a fresh copy. A barycentrically subdivided free complex as above maps equivariantly into the corresponding skeleton of \(E\), by mapping each face to its orbit label in the copy numbered by the face dimension.

For any abelian group \(M\) with trivial action and \(k>0\), combined restriction
\[
 H^k(G;M)\longrightarrow H^k(P;M)\oplus H^k(Q;M)
 \tag{*}
\]
is an isomorphism. Indeed the restriction/transfer composites back on \(G\)-cohomology are multiplication by the respective indices, which are coprime. In the other direction, the restriction of transfer from the same Sylow is also multiplication by its index (the group is abelian, coefficients trivial), invertible since positive cohomology of a finite group is killed by its order. Cross terms vanish by the two coprime annihilators. These transfer identities follow also by summing cochains over coset representatives in the join resolution: each translation by a group element gives a subgroup-equivariant chain map lifting the identity and hence induces the identity on the subgroup cohomology.

### Simultaneous construction

Solve one extension problem on the following cellular system. Keep a \(G\)-map on \(E\). On a copy of \(E\times[0,1]\) for each Sylow \(H=P,Q\), use \(H\)-maps, matching \(f\) on the bottom and prescribed constant \(v_H\) along the top. Filter by total cell dimension, with the tops prescribed from the start. In degree \(k\) the cochains for the unprescribed cells are
\[
 C^k_G(E;M)\ \oplus\ C^{k-1}_P(E;M)\ \oplus\ C^{k-1}_Q(E;M)
\]
(the last two entries count the open prism cells). With interval first and a consistent sign this is the shifted mapping cone of the combined restrictions: the coboundary sends
\[
 (a,b)\longmapsto(\delta a,\operatorname{res}a-\delta b),
\]
up to reversing the signs of both prism components. Thus in degrees \(k\ge2\) its cohomology vanishes by (*) in degrees \(k-1,k\).

Start on vertices and edges, using paths for the prism edges to the two prescribed constants. Fill two-cells by simple connectivity. At degree \(k\ge3\), use \(M=\pi_{k-1}V\). On each \(k\)-cell the attaching map represents an element of \(M\), unambiguous by simple connectivity and invariant under the appropriate subgroup. They form a cocycle for precisely the complex above: the boundary of each \((k+1)\)-cell is a sphere, where removing balls from interiors of the \(k\)-faces lets the partial map be extended by retraction over the punctured faces. The oriented boundary classes sum to zero (by the wedge of spheres model of a punctured sphere). Prescribed top faces contribute zero; the bottom incidence in a prism is restriction. Since the cohomology vanishes, correct on representative \((k-1)\)-cells by pinching off interior spheres of the needed classes and translate on the orbits. This changes exactly the obstruction by a coboundary, with shared bottom cells changing all incident prisms as well. Then fill the \(k\)-cells. This proves the claimed equivariant map in all finite dimensions, and avoids any use of connectedness of spaces of maps.

Apply the extension claim to \(X\) with generator \(T=(J,K)\), a free action, using joins of polygonal circle models for the complex sphere, an antipodal triangulation for the first sphere, and subdivision of the product cells. Obtain \(f:X\to S^3\) with \(f(Tx)=R f(x)\). Both \(R,R^{-1}\) are within \(2\sin(\pi/(2p))\le\pi/p\) in displacement of the antipodal map. For \(p\ge11\) this is \(<1/\sqrt5\). By uniform continuity, for sufficiently small radii every product edge has images whose sum has norm \(<1/\sqrt5\): the product edge is close to either \(T\) or \(T^{-1}\) because the first factor's move is its own inverse. Identify \(\mathbb R^4\) isometrically with the sum-zero space in \(\mathbb R^5\) and color by a largest coordinate. If \(a\) is that maximum, then
\[
 1+5a^2=\sum_i(a-v_i)^2\le\left(\sum_i(a-v_i)\right)^2=25a^2,
\]
hence \(a\ge1/\sqrt{20}\). Equal colors would give sum norm at least \(1/\sqrt5\), proving the upper bound. \(\square\)

**Finite witnesses.** The lower bound yields a finite subgraph requiring at least five colors by the de Bruijn–Erdős compactness theorem. Projecting its vertices onto the factors and taking the product of those finite induced subgraphs preserves the obstruction. For fixed \(p\) and arbitrarily large individual chromatic targets, enlarge dimensions as in Raanes Lemma 3.4 and include finite individual obstructions as well. This recovers finite products with five colors and unbounded individual chromatic numbers, but does not exclude other finite products with only four colors.

For two odd cyclic factors, see the [diamond-grid companion](hedetniemi-odd.md), which also proves a sharper geometric coloring margin.
