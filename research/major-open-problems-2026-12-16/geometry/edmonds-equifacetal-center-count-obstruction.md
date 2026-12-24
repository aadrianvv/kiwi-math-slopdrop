# Many continuous simplex centers are necessary

Let \(n=d+1\ge3\). A center has the meaning of Edmonds [*The center conjecture for equifacetal simplices*, Adv. Geom. 9 (2009), §3.1 Definition 1](https://doi.org/10.1515/advgeom.2009.027): it lies in the affine span, is continuous, is invariant under relabeling, and is equivariant under isometries. Suppose a list of \(L\) such functions is meant to have all its values coincide **if and only if** a \(d\)-simplex is equifacetal. Necessarily
\[
 L\ \ge\
 \begin{cases}
  \lfloor n/2\rfloor+1,& n\text{ has an odd prime divisor},\\
  n/2,& n\text{ is a power of }2.
 \end{cases}
 \tag{1}
\]
In particular the one-center-versus-centroid version formulated by Prieto-Martínez [arXiv:2301.09945v2, §5](https://arxiv.org/html/2301.09945v2#S5) fails for continuous centers in every \(d\ge4\). The result is a lower bound, not an exact minimum. It is consistent with existence of a longer finite list in Edmonds's Version 2.

## 1. Distance parameters and equivariant barycentric differences

Write \(P=I-\mathbf1\mathbf1^\top/n\). Any symmetric hollow matrix \(D\) near the matrix \(\mathbf1\mathbf1^\top-I\) of regular-simplex squared distances is the squared-distance matrix of a nondegenerate simplex. Indeed \(G=-PDP/2\) is positive definite on \(\mathbf1^\perp\) near \(P/2\), and \(G_{ii}+G_{jj}-2G_{ij}=D_{ij}\). For example a uniform off-diagonal perturbation of at most \(1/(4n)\) has operator norm at most \(1/4\). Take the columns of \(G^{1/2}\) in the fixed Euclidean space \(\mathbf1^\perp\) as a continuous realization. Permutations of distance labels act by reindexing the columns and by ambient orthogonal coordinate permutations. The barycentric vector of each center is therefore a continuous equivariant function of \(D\), with coordinate sum one, and every distance-preserving vertex permutation fixes it. Affine independence makes equality of centers exactly equality of their barycentric vectors. We use differences to the first center, regardless of whether the first center is the centroid.

Equifacetality is equivalent to transitivity of the distance-preserving vertex permutations, by Edmonds [*The geometry of an equifacetal simplex*, Thm. 3.3](https://arxiv.org/abs/math/0408132). We construct small parameter spheres where no simplex is equifacetal.

## 2. An odd prime divisor

Assume \(p\mid n\) is an odd prime and put \(r=\lfloor n/2\rfloor\). Label vertices cyclically by \(\mathbb Z/n\). Each unordered edge has a step \(j\in\{1,\ldots,r\}\); write it as \(\{i,i+j\}\). The representation is unique except for the diameter \(j=n/2\) if \(n\) is even. Give each step its own distinct baseline squared length, close to one. For each step perturb its length by a very small multiple of \(u_j(i\bmod p)\), where \(u_j\) ranges over the zero-sum vectors of \(\mathbb R^p\). For a diameter this is well-defined because \(p\mid n/2\), so the two possible starts have the same residue. On the unit sphere in
\[
 U^{\oplus r},\qquad U=\{z\in\mathbb R^p:\textstyle\sum z_i=0\},
\]
fix a sufficiently small common perturbation factor so that all step intervals remain disjoint and §1 applies.

Any length-preserving permutation preserves the step-one cycle, hence is dihedral. A transitive subgroup of the dihedral group has its rotation subgroup of index at most two; since cyclic rotations act freely on the \(n\) labels, its rotation subgroup has order at least \(n/2\). It therefore contains the rotation by two steps. On the \(p\)-periodic parameter patterns, rotation by two acts transitively on the residues of the start \(i\). Invariance would make every \(u_j\) constant, hence zero; no point of the parameter sphere is equifacetal.

Rotations by \(p\) steps are symmetries of every simplex in the family. Consequently barycentric differences between the \(L\) centers and the first center are constant on each residue class mod \(p\). Since all residue classes have equal size and the differences sum to zero, the differences belong to \(U^{\oplus(L-1)}\). The ambient cyclic rotation by one step moves the parameter and these barycentric differences by cyclic permutation of their residue coordinates; replacing the generator by its inverse, depending on label convention, makes no difference. These are exactly the reduced regular \(\mathbb Z/p\)-representations. Their unit spheres have free actions, since any nonidentity rotation generates the prime-order group and has no nonzero fixed vector in \(U\).

If all center values never coincided on this sphere, the stacked differences could be normalized to give an equivariant map
\[
 S^{r(p-1)-1}\longrightarrow S^{(L-1)(p-1)-1}.
\]
For \(2\le L\le r\), the target dimension is at most \(r(p-1)-2\), the connectivity of the source. This is forbidden by [Dold's 1983 generalization of Borsuk–Ulam](https://doi.org/10.1090/CONM/019/711043), in its cyclic version proved also by [Hanke–Sanyal–Schultz–Ziegler](https://arxiv.org/abs/0710.0050): there is no equivariant map from an \(s\)-connected free cyclic space to a free cyclic complex of dimension at most \(s\). These linear free sphere actions admit equivariant triangulations, or one can use the free topological space formulation. For \(L=1\), common coincidence is automatic and the same family already contradicts the required criterion. This proves the first lower bound.

## 3. A power of two

Write \(n=2m\) and take \(H=(\mathbb Z/2)^a\) of order \(m\). Use two copies \(A,B\) as vertex labels. The cross squared length \(D(A_x,B_y)\) is \(1+\rho_{x+y}\), with the \(m\) numbers \(\rho_t\) all distinct, positive and small. Within either block the baseline squared length is \(1\). For each displacement \(t\ne0\) perturb its squared length by \(+\epsilon u_t\) in \(A\) and \(-\epsilon u_t\) in \(B\), on the unit sphere in \(\mathbb R^{m-1}\). Since \(t=-t\), all within-block labels are well-defined without orientation. Take \(\epsilon\) small enough that all internal squared lengths remain separated from all cross squared lengths, and keep all values in the neighborhood from §1.

The internal edges form two recognizable cliques. A block-swapping isometry \(A_x\mapsto B_{f(x)}, B_y\mapsto A_{g(y)}\) would preserve each distinct cross color, so \(f(x)+g(y)=x+y\) for all \(x,y\). This forces both maps to be translation by the same group element. It preserves each displacement and therefore cannot swap the opposite perturbations unless \(u=0\). In particular the sphere contains no equifacetal simplex. Diagonal translations by \(H\) are actual symmetries, so each barycentric difference is a constant on \(A\) and its negative on \(B\). The formal interchange of all \(A,B\) labels takes \(u\) to \(-u\) and negates this one difference coordinate. The \(L-1\) difference coordinates thus form a continuous odd map \(S^{m-2}\to\mathbb R^{L-1}\). Borsuk–Ulam forces a zero whenever \(L\le m-1\), including the vacuous case \(L=1\). This proves the second lower bound.