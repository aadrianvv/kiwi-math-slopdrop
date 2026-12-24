# Steinhaus sets for every planar lattice not similar to an integral lattice

**Theorem (ZFC).** If a full-rank planar lattice is not similar to a lattice with integral Gram matrix, it has a set meeting every isometric image in exactly one point. Reflections and arbitrary translations are included. No regularity of the set is asserted.

This completes the nonintegral branch of the planar existence problem formulated by [Jackson–Mauldin, *Survey*, §4](https://doi.org/10.2178/bsl/1058448676) and [Chan–Mauldin, §1](https://sites.math.unt.edu/~mauldin/papers/no140.pdf#page=1). Together with the companion rank-three theorem, it reduces the general planar decision to integral Gram matrices up to similarity, a countable collection of shapes. It does not answer the entire planar problem: for example, the rectangular lattice \(\mathbb Z+\sqrt{-3}\mathbb Z\) does not admit a Steinhaus set by the three-rotate Klein-four obstruction in the [ideal-lattice companion, §4](steinhaus-imaginary-quadratic-ideal-lattices.md), while the square, the imaginary-quadratic maximal-order ideal lattices, and several integral rectangles do. The 2003 survey's Theorem 2.11 assumes integer rectangular side lengths with specified prime factors; no nonintegral case follows by rescaling it. A targeted search for exact irrational/nonintegral planar variants did not locate an earlier theorem of this scope.

## 1. Two rational quadratic forms control the exceptional branch

Normalize as in the companion [*Steinhaus sets for all planar lattices with independent Gram entries*](steinhaus-generic-planar-lattices.md): the first Gram entry is 1, the positive-definite Gram matrix is \(G\), \(Q(x)=x^{\mathsf T}Gx\), and \(D=Q(\mathbb Z^2\setminus\{0\})\). Rational rank of the three matrix entries is invariant under similarity and integral basis change. Rank one means the matrix is rational after normalization, which is equivalent to being similar to an integral lattice. Rank three was handled in the companion. Assume rank two in the rest of this proof.

Write \(G=P+\theta H\) with \(\theta\) irrational and \(P,H\) independent rational symmetric matrices, choosing \(P\) positive definite: add a rational multiple of \(H\) close to \(\theta H\) to \(P\) and subtract it from \(\theta H\). Let \(Q_0(x)=x^{\mathsf T}Px\), \(Q_1(x)=x^{\mathsf T}Hx\). Choose an invertible real matrix \(M\) for which
\[
 Q_0(x)=(Mx)_1^2+(Mx)_2^2,\qquad
 Q_1(x)=\lambda_1(Mx)_1^2+\lambda_2(Mx)_2^2,\qquad \lambda_1\ne\lambda_2.
\]
Such a choice follows by whitening \(P\) and diagonalizing the resulting self-adjoint matrix for \(H\); its two eigenvalues are distinct because \(H\) is not proportional to \(P\). One can choose \(M\) over the real algebraic numbers: the positive square root of the rational positive-definite matrix and orthonormal eigenvectors of the resulting real symmetric algebraic matrix are obtained by adjoining algebraic roots. In particular \(M\) belongs to the real closed coefficient field used in §4. Put \(T=M^{-1}\operatorname{diag}(1,-1)M\). Thus \(T\) preserves both forms, is an involution of determinant \(-1\), and \(B T B^{-1}\) is a Euclidean reflection when \(G=B^{\mathsf T}B\). Equality of both \(Q_0,Q_1\) on two vectors is exactly equality of both squared \(M\)-coordinates, so the four possibilities are given by \(I,-I,T,-T\). In particular, for rational \(d\),
\[
 Q(d)\in D\quad\Longleftrightarrow\quad
 d\ne0,\quad d\in\mathbb Z^2\cup T\mathbb Z^2.
 \tag{1}
\]
Indeed \(Q(d)=Q(m)\) for integral \(m\) splits into two rational equations by irrationality of \(\theta\).

In coordinates of any isometric image \(L\) of the lattice, a distance from a candidate \(u\in\mathbb Z^2\) to a fixed point has squared length \(Q(z+u)\) for some fixed offset \(z\). Set \(W=\mathbb Q+\theta\mathbb Q\). As in the companion, unless \(Q(z),(Gz)_1,(Gz)_2\) are all in \(W\), the condition \(Q(z+u)\in W\) cuts out at most a line in the candidate grid (or is impossible). If all three are in \(W\), comparing their rational coefficients in \(Q(z+u)=Q(m)\) gives
\[
 Q_i(m)=Q_i(u)+\ell_i(u)+c_i,\qquad i=0,1,
 \tag{2}
\]
where \(\ell_i\) are rational linear forms, \(c_i\) rational constants, and \(\ell_0+\theta\ell_1=2(\,\cdot\,)^{\mathsf T}Gz\). Linearly solving for the two squared \(M\)-coordinates gives \((Mm)_j^2=(Mu)_j^2+L_j(u)+C_j\) with real linear \(L_j\) and real constants \(C_j\).

Take \(u/k\to v\) for positive integers \(k\to\infty\) and a fixed \(v\) with both \((Mv)_j\ne0\). For any sequence satisfying (2), the individual signed square roots give one of four expansions
\[
 m=E\big(u+d_z(v)\big)+o(1),\qquad
 E\in\{I,-I,T,-T\},\qquad
 d_z(v)=M^{-1}
 \begin{pmatrix}
  L_1(v)/(2(Mv)_1)\\
  L_2(v)/(2(Mv)_2)
 \end{pmatrix}.
 \tag{3}
\]
Here the finite choices may vary along the sequence; the error tends to zero uniformly over them for the given sequence \(u/k\to v\). Indeed the roots matching the sign of \((Mu)_j\) are \((Mu)_j+L_j(u)/(2(Mu)_j)+O(k^{-1})\). Formula (3) is homogeneous of degree zero in \(v\) and real rational in its slope. If \(d_z(v)\) is constant on any interval of slopes, this constant is \(z\): from \(L_j(v)=2(Mv)_j(Md)_j\), valid on that interval, follow the linear identities \(\ell_i(v)=2v^{\mathsf T}G_i d\) for \(G_0=P,G_1=H\), and hence \(Gd=Gz\). In particular, for a nonconstant \(d_z\) the slopes on any interval away from its poles with \(E d_z(v)\) in a specified affine translate of \(\mathbb Z^2\) form a countable set. For each possible value, a nonconstant rational component can take that value only finitely often on such an interval.

## 2. The irrational reflection case: individual choices

If \(T\) is not a rational matrix, then the group \(H_T=\overline{\{Tu+\mathbb Z^2:u\in\mathbb Z^2\}}\) in \(\mathbb R^2/\mathbb Z^2\) is infinite. A finite subgroup would have bounded exponent, implying a common integer multiple of both columns of \(T\) is integral.

Given an actual lattice image and finitely many forbidden points outside it, choose a direction \(v=(1,r)\) away from the two pencil eigenlines and all finitely many geometric exclusion-line directions. Also arrange \(d_z(v)\notin\mathbb Z^2\) for each of the nonconstant functions in (3) by avoiding the countable bad sets. For a constant \(d_z=z\) the same nonintegrality follows because the point is outside the lattice image. Choose \(\xi\in H_T\) different from all finitely many values \(-T d_z(v)+\mathbb Z^2\), and choose a relative open neighborhood \(U\) of \(\xi\) whose closure misses all of them. There is a finite set of integer corrections \(f\) such that every \(h\in H_T\) has \(h+Tf+\mathbb Z^2\in U\) for one of these \(f\): density gives an open cover of the compact group \(H_T\) by those translates. Round \(kv\) to an integer vector and choose such a bounded correction to produce \(u/k\to v\) with \(Tu+\mathbb Z^2\in U\) for every \(k\).

Neither \(I,-I\) nor \(T,-T\) can give (3) along an unbounded subsequence: the former contradict the chosen nonintegral shift; the latter contradict the uniform positive torus distance of \(Tu+Td_z(v)\) from the integer lattice. The branches cut out by the preliminary \(W\)-test, and the other geometric lines and points, exclude only finitely many of the sequence because \(v\) is not parallel to them. This proves the companion's local finite avoidance principle for this case.

## 3. The rational reflection case: complete one finite matching at a time

Assume now \(T\) is rational. In the coordinates of an actual isometric image \(L\), let \(L_1^{\rm dir}=\mathbb Z^2\), \(L_2^{\rm dir}=T\mathbb Z^2\). The two lattices are commensurable and have equal covolume; translated back to Euclidean coordinates both are isometric to \(\Lambda\). Their sum \(J=L_1^{\rm dir}+L_2^{\rm dir}\) is discrete and contains each with finite equal index. A block is a translate of \(J\), equipped with these two directions, transformed by the original isometry. We only demand blocks coming this way from isometric images of \(\Lambda\); coincident geometric blocks with different direction data may both be processed.

Within a fixed block, take the two lists of direction cosets of \(L_1^{\rm dir}\) and \(L_2^{\rm dir}\). The lists have the same finite cardinality, and any pair of cosets from opposed lists intersects by the definition of the sum \(J\). Their intersection is a cell, a coset of \(\mathbb Z^2\cap T\mathbb Z^2\). A distance-compatible set of already selected points in the block occupies a partial matching in this complete bipartite incidence graph. Any extension of that matching remains internally compatible: any two selected points in distinct cosets of each list have a rational-coordinate difference outside \(\mathbb Z^2\cup T\mathbb Z^2\), so (1) applies. Conversely, the partial matching condition holds initially because two points from the same direction coset would have a forbidden squared distance. Thus arbitrary prior compatible selections in the block cause no obstruction. Complete the matching between its still-unoccupied opposite cosets.

For each cell \(a+\mathbb Z^2\cap T\mathbb Z^2\) in a translated block, we need points avoiding distances to finitely many points *outside* that block, plus arbitrary finitely many geometric lines and points. Work in the \(\mathbb Z^2\)-coset containing the cell, so candidates \(u\) are integral, the cell is \(u_0+(\mathbb Z^2\cap T\mathbb Z^2)\), and each outside point has incompatible offset \(z\) in (2). Fix an integer \(h>0\) with \(h\mathbb Z^2\subset \mathbb Z^2\cap T\mathbb Z^2\) and \(hT\mathbb Z^2\subset\mathbb Z^2\). Seek \(u=u_0+h\lfloor kv/h\rfloor\), with rounding in each coordinate, so \(u/k\to v\) and \(Tu\) is constant modulo \(\mathbb Z^2\). Choose \(v\) off excluded directions and so that for nonconstant \(d_z\) both \(d_z(v)\) and \(T(u_0+d_z(v))\) avoid \(\mathbb Z^2\), using (3). In the constant case \(d_z=z\), neither \(z\) nor \(T(u_0+z)\) can be integral. The first would place the old point in the \(\mathbb Z^2\)-coset containing the cell; the second would place it in the \(T\mathbb Z^2\)-coset through \(u_0\). Either is inside the block. Here \(z+u\) is candidate minus old point, so \(u_0+z\in T\mathbb Z^2\) means precisely the latter assertion. Consequently (3) is impossible along an unbounded subsequence for every old outside point. Preliminary line and point exclusions are handled by the choice of \(v\) as before. Each cell therefore supports the required local avoidance for the outside points; its comparisons to points *inside* the block are guaranteed by the matching, not by a point-by-point greedy claim.

## 4. Assembly at all positions and orientations

Use the hull and grade definitions of the rank-three companion §2, with \(K\) the real algebraic closure of the field generated by the Gram entries and \(F=K(i)\). Use the same two invariants and the same single chronological sequence of home-pool candidates. There is no change in the proof of finitely many old-grade forbidden lines: each candidate cell is a subset of an actual lattice image, so its three trial points are at squared distances in \(D\), whereas three earlier centers cannot have a squared distance in \(D\). Candidates still avoid \(K\)-valued squared distances to old-grade points and earlier candidates off their home hull, a stronger exclusion than avoiding \(D\).

For irrational \(T\), the companion's assembly now works with the local principle of §2 above. For rational \(T\), all block direction data and cells in one hull are countable: each starts from an actual lattice image, specified by its images of two generator points and its orientation sign, and the companion direction and the block it belongs to are determined from this data. Also \(T\) rational ensures every block and all its cells lie in the home hull of the starting image. In each grade list infinitely often each home-hull cell together with each finite set of points of its home hull outside that cell's block. Make this pool demand using §3's local avoidance and the old-grade and prior-candidate line exclusions. Thus there are infinitely many admissible pool points for every such pair of a cell and finite outside set. As in the companion, each hull has at most one visitor from earlier grades or other pools combined; remove the finitely many visitors of already processed hulls and use any already selected own visitor.

Now enumerate the blocks of this hull and complete their matchings in sequence, skipping any matched cosets. Only finitely many points in the hull have been chosen at any finite block-processing index, since each block is finite as a matching problem, plus at most one entering visitor. Points inside the current block define an allowable partial matching and cause no conflicts in its matched new cells. Points outside the block are the finite outside set for which the required cells have infinitely many pool choices after finite deletion. This keeps all intra-hull squared distances outside \(D\). Every actual lattice image is a direction coset of its block, so it is hit. Pairs in different hulls and preservation of the future-hull invariant follow unchanged from the chronological \(K\)-distance exclusion and the finite deletion of visitors. Taking the full union through the well-order gives the desired \(S\).

No rational-rank-one assertion is used in either local principle. In particular this proof does not infer existence for an arbitrary rational Gram matrix.
