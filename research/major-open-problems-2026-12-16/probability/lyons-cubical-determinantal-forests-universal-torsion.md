# All finite torsion orders occur in the intermediate cubical determinantal forests

**Theorem.** In the standard cubulation of \(\mathbb R^d\), let \(\mathfrak F_k\) be Lyons's determinantal \(k\)-subcomplex: it contains the whole \((k-1)\)-skeleton and the random set of \(k\)-cells sampled from his common cubical matroidal measure \(\mathbf P_k\). For every \(2\le k\le d-2\), almost surely each of
\[
 H_{k-1}(\mathfrak F_k;\mathbb Z),\qquad
 \check H^{\,k}(\mathfrak F_k\cup\{\infty\};\mathbb Z)
\]
contains a subgroup isomorphic to
\[
       \bigoplus_{m=2}^{\infty}(\mathbb Z/m\mathbb Z)^{(\aleph_0)}.
 \tag{1}
\]
For any fixed \(m\), the classes in the ordinary homology can be chosen with positive asymptotic density of pairwise disjoint, fixed-size boxes supporting the classes and their finite bounding multiples. Here \(\check H\) denotes Čech cohomology of the one-point compactification. We do not identify either full group or its rational part.

**Scope and prior.** This determines a large torsion subgroup in both of the cubical-lattice questions first posed in [Lyons 2003, §12, p. 207](https://www.numdam.org/item/10.1007/s10240-003-0016-0.pdf#page=41) and repeated in [*Random complexes and \(\ell^2\)-Betti numbers*, 2009, end of §4, author PDF p. 18](https://rdlyons.pages.iu.edu/pdf/betti.pdf#page=18). The latter already treats \(k=1\) and \(k=d-1\), and gives the middle-dimensional duality. This argument concerns all intermediate \((d,k)\) in the determinantal law, not Bernoulli cubical percolation as in [Kahle–Paquette–Roldán's random cubical complexes](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/topology-of-random-2dimensional-cubical-complexes/0C13EA097E0A9E98B4A66F0CF713A9BC), nor finite complete-complex hypertrees. We use Lyons's construction and duality, and the new part is the positive-probability local event that forces a torsion class to survive every exterior completion. Targeted searches for the named cubical-lattice homology problem and this torsion statement did not locate an earlier answer.

## 1. A finite lattice fixture of exact order \(m\)

For any \(m\ge2\), the Moore space \(M(\mathbb Z/m,1)\) embeds as a compact finite polyhedron in \(\mathbb R^4\). Here is an explicit topological embedding. Embed the solid torus \(S^1\times D^2\) in the hyperplane \(\mathbb R^3\). Inside it take the map
\[
 (\theta,r)\longmapsto (e^{im\theta},r e^{i\theta}),\qquad
 \theta\in\mathbb R/(2\pi\mathbb Z),\quad 0\le r\le1.
\]
Away from \(r=0\) it is injective; at \(r=0\) the only identifications are those of the degree-\(m\) circle map. Its image is therefore the mapping cylinder of this covering. Cone the \(r=1\) boundary circle to a point above \(\mathbb R^3\) in the fourth coordinate. The cone meets the cylinder only on that boundary and is injective away from its apex, by the height coordinate and affine homothety on each positive cross-section. Attaching the cone gives the mapping cone of the degree-\(m\) map, with reduced \(H_1=\mathbb Z/m\). A piecewise-linear degree-\(m\) covering on abstract triangulated circles gives the usual finite-polyhedron model; the displayed embedding need not itself be piecewise linear.

Taking \(k-2\) suspensions, coning above and below the previous hyperplane at each step, yields a compact embedded finite polyhedron \(M\subset\mathbb R^{k+2}\) with \(H_{k-1}(M;\mathbb Z)=\mathbb Z/m\). Include it in \(\mathbb R^d\). A compact embedded finite polyhedron is a retract of a neighborhood: for instance, extend the barycentric coordinates of a homeomorphism to a finite simplicial model by Tietze, normalize near the polyhedron, and then retract the open star of that model in the barycentric subdivision of the surrounding simplex onto the model by dropping the other vertex weights and renormalizing. The model is a full subcomplex in that subdivision, so this last projection is well-defined.

Take a sufficiently fine cubulation and let \(W\) be the finite union of closed cubes meeting \(M\), with all their faces. Then \(M\subset W\) and \(W\) lies in the retracting neighborhood. Thus \(H_{k-1}(W;\mathbb Z)\) contains a class of exact order \(m\), because inclusion followed by retraction is the identity on \(M\). Rescale the grid to the standard unit cubulation. Represent this class by an integral cellular \((k-1)\)-cycle \(z\) in \(W\), and choose a subset \(A\) of its \(k\)-cells whose boundary columns form a basis over \(\mathbb Q\) of the span of all \(k\)-boundaries of \(W\). In the quotient of cycles by \(\sum_{e\in A}\mathbb Z\partial e\), the order \(M_0\) of \(z\) is finite: \(m z\) is a boundary in \(W\), and hence \(z\) belongs to the rational span of these basis columns. Moreover \(m\mid M_0\), by mapping to \(H_{k-1}(W;\mathbb Z)\). Replacing \(z\) by \((M_0/m)z\), we henceforth have
\[
       z\text{ of exact order }m\text{ modulo }\sum_{e\in A}\mathbb Z\partial e.
 \tag{2}
\]

## 2. Insulation from the exterior, with positive cylinder probability

Enclose \(W\) strictly inside a finite lattice cube \(K\); write \(S=\partial K\). In the relative cellular complex \(C_*(K,S)\), the columns from \(A\) are still independent: their absolute boundaries are supported off \(S\), so projecting away the boundary does not affect any relation on their span. Extend those columns to a rational basis of the image of the relative \(k\)-boundary map, using \(k\)-cells \(B\) of \(K\) not contained in \(S\). Let \(D\) be all other \(k\)-cells of \(K\) not contained in \(S\).

In the relative subcomplex with \(k\)-cells \(B\) and all lower cells, \(z\) still has exact order \(m\). Its rational coordinates in the independent \(B\)-boundary columns are its original coordinates on \(A\) and zero on \(B\setminus A\). Their integer multiples are integral at exactly the same multiples as in (2). There is a chain map from the full lattice cellular complex to \(C_*(K,S)\), keeping cells of \(K\) and taking their classes modulo \(S\), while sending cells outside \(K\) to zero. A cell outside \(K\) can have faces in \(K\) only on \(S\), so the map commutes with boundary. Thus on the finite-pattern event
\[
            \mathcal E_K=\{B\subseteq\mathfrak F_k,\ D\cap\mathfrak F_k=\varnothing\},
 \tag{3}
\]
\(z\) has exact order \(m\) in global homology: \(m z\) is already bounded by a chain on \(A\), and any global smaller multiple would map to a forbidden relative boundary. The argument neither restricts nor conditions on cells outside the prescribed interior slots.

To show (3) has positive probability, write \(P\) for the projection onto \(\mathcal H=\overline{\operatorname{im}\partial_k^*}\) on square-summable \(k\)-chains. This is Lyons's wired lower space, giving \(\mathbf P_k\) on the lattice where all four measures coincide ([2009, §4, pp. 10–13 and p. 18 of the author PDF](https://rdlyons.pages.iu.edu/pdf/betti.pdf#page=10)). The bounded lattice boundary operator gives \(\mathcal H^\perp=\ker\partial_k\). The compression \(P_{BB}\) is positive definite, since no nonzero chain supported on \(B\) is even a relative cycle, and thus none is an absolute cycle.

Also \((I-P)_{DD}\) is positive definite. For each \(e\in D\), the relative basis supplies a real chain \(b\) on \(B\) with \(\partial(e-b)\) supported on \(S\). This boundary is a cycle, and \(H_{k-1}(S;\mathbb R)=0\) because \(S\) is a \((d-1)\)-sphere and \(1\le k-1<d-1\). Fill it by a real \(k\)-chain \(w\) on \(S\). The finite cycle \(e-b-w\in\mathcal H^\perp\) has coefficient 1 at \(e\) and zero at every other member of \(D\). Any chain supported on \(D\) and belonging to \(\mathcal H\) must therefore vanish, proving definiteness. Inclusion–exclusion in the determinantal marginals and a Schur complement now give
\[
 \begin{split}
 \mathbb P(\mathcal E_K)
   &=\det\begin{pmatrix}P_{BB}&P_{BD}\\-P_{DB}&I-P_{DD}\end{pmatrix}\\
   &=\det(P_{BB})\det(I-P_{DD}+P_{DB}P_{BB}^{-1}P_{BD})>0 .
 \end{split}
 \tag{4}
\]
The first equality is the expansion in the negative identity entries on \(D\), followed by changing the signs of the \(D\)-rows. This local event is not a general finite-energy claim.

## 3. Infinitely many independent copies, and duality

The lattice projection is translation-equivariant. For two fixed finite cell sets separated by a translation tending to infinity, their cross kernel entries go to zero, since each column of \(P\) is square-summable. The inclusion determinants, and then inclusion–exclusion for arbitrary cylinder events, show mixing under translations, equally on a fixed coarse sublattice. Apply the ergodic theorem on a sublattice spaced farther apart than the diameter of \(K\). For each \(m\), the pattern (3) occurs on a positive-density set of these pairwise disjoint boxes almost surely. Independently of any stochastic dependence between the boxes, the relative chain projections show algebraic independence: projection to one box preserves the exact order of its class and annihilates all cycles supported in other chosen boxes. There are countably many \(m\), and one can choose disjoint boxes for all orders simultaneously, enumerating the orders with repetitions and at each step avoiding the finitely many previous boxes. This proves (1) for ordinary homology.

Finally let \(F=\mathfrak F_k\). The complement \(\mathbb R^d\setminus F\) deformation retracts to the complementary dual subcomplex \(F^\vee\): in barycentric chains of incident cells, discard the weights on primal cells in \(F\) and renormalize the remaining weights. The denominator is positive on the complement, and straight interpolation gives the deformation. The subcomplex has the full \((d-k-1)\)-skeleton, with dual \((d-k)\)-cells exactly at missing primal \(k\)-cells. By [Lyons's duality for the free/wired measures, §4](https://rdlyons.pages.iu.edu/pdf/betti.pdf#page=10), and their lattice equality, it has law \(\mathbf P_{d-k}\). Alexander duality in \(S^d\) for \(F\cup\{\infty\}\) gives
\[
        \check H^k(F\cup\{\infty\};\mathbb Z)
              \cong H_{d-k-1}(F^\vee;\mathbb Z).
\]
The index \(d-k\) is again intermediate, so this also proves (1) for compactified Čech cohomology. This use of duality is across complementary dimensions; no assertion about singular cohomology at the compactification point is needed.
