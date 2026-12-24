# Riesz bases on a parallelogram with hinged triangular patches

Let \(H\subset\mathbb R^3\) be a nondegenerate parallelogram. Let \(P_1,\ldots,P_t\) be nondegenerate triangular patches, each sharing a side of \(H\) as one of its full sides, with the supporting planes of \(H,P_1,\dots,P_t\) pairwise nonparallel. Then the union with two-dimensional Hausdorff measure admits an exponential Riesz basis. In particular this is true for the boundary of every nondegenerate pyramid over a parallelogram. All plane intersections have zero area, and the argument also allows positive bounded and bounded-away-from-zero densities. This statement concerns surface measure, not the volume of the pyramid.

Choose ordinary affine unit-square coordinates on \(H\) and on each triangle choose affine coordinates \(0\le u\le v\le1\) whose diagonal side is the common side with \(H\). Parameter measures are equivalent to the given area measure. Use integer Fourier exponentials on the square, and \(e(ju+kv)-e(ku+jv)\), \(j<k\) integers, as the triangle reference basis (\(e(a)=\exp(2\pi i a)\)). As in the [triangle–box theorem](../../results/analysis-probability-and-optimization/s1085-polyhedral-boundary-riesz/riesz-triangular-prism.md), the latter is an orthonormal basis by antisymmetric extension to the square. Later use actual ambient exponentials for unreserved Fourier indices on \(H\). Extend their phases via a fixed affine projection onto \(H\) whose kernel direction is transverse to all the other planes. This is possible by avoiding finitely many two-dimensional subspaces. These direct columns restrict to separated frequencies on every triangle, since the restriction map on that plane is invertible. Thus their off-\(H\) synthesis is bounded uniformly under any deletions of indices.

## 1. One harmonic block

Fix a triangle target \((j,k)\). Write \(t,s\) for the corresponding square coordinates on \(H\) with the hinge at \(s=0\) (by permuting or reflecting the original square coordinates as needed), and choose the orientation of \(t\) to agree with the diagonal coordinate on the hinge. Extend \(u,v\) to ambient affine forms with \(u|_H=v|_H=t\). The two affine prescriptions agree on the intersection line, which is exactly the compatibility required for extension. Let \(b\) be the affine form vanishing on the triangle plane and restricting to \(s\) on \(H\); scale the plane equation to achieve this.

Fix \(q=1/2\) and a positive integer \(N\) to be chosen. For \(1\le n\le N\) use the ordinary phase \(ju+kv+(K+n)b\); for \(-N\le n\le-1\) use \(ku+jv+(K+n)b\). Use one extra phase \(ju+kv+(K+q)b\). On \(H\) reserve the \(2N\) slots \(e((j+k)t+(K+n)s)\) for \(1\le|n|\le N\). These are genuine Fourier slots up to unit constants if the square was reflected. The ordinary columns have identity readings there, and the extra column has readings \(R_n=J(q-n)\) with \(J(a)=\int_0^1e(at)\,dt\). All columns on the triangle have exact planar frequency \((j,k)\) or \((k,j)\), respectively.

For target datum \(a\) and reserved data \(w_n\) use
\[
  G=1-\sum_{n=1}^N R_n,\quad
  z_*=a/G,\quad z_n=w_n-R_nz_* .
\]
This square change supplies the reserved readings exactly. Indeed \(R_n\) is the same nonzero constant times \((q-n)^{-1}\), so \(|G|\asymp\log N\), \(\sum |R_n|^2=O(1)\), and \(\sum_{1\le|n|\le N}R_n=O(1)\) by pairing the signs. The change and its inverse are uniformly bounded for fixed \(N\). At \(w=0\), its raw norm is \(O(|a|/\log N)\), and its triangle output is \(a(e(ju+kv)-e(ku+jv))\) plus an error of norm \(O(|a|/\log N)\) times a unit exponential. Over all targets the latter error has synthesis bound \(O(1/\log N)\), because the swapped integer planar frequencies are distinct and Bessel on the triangle by restriction from its square. The \(w\) output on the triangle is bounded in terms of \(N\) in the same way, summing the data separately on each side.

## 2. Infinite assembly

Enumerate the triangle slots and choose the positive integer centres \(K\) successively so that each set of reserved Fourier slots is fresh. On each nontarget plane, the restriction of the linear part of \(b\) is nonzero. Within the block the projected frequencies consist of two progressions plus one point, with spacing bounded below independently of \(N\), hence with bounded multiplicity in unit balls. Between blocks require distance at least one from the finitely many previous nontarget columns on common nontarget planes. This is possible by increasing \(K\). The separated-frequency Bessel estimate on bounded patches (smooth majorant and Schur test) bounds all raw nontarget synthesis independently of \(N\).

In addition require the raw interactions between different blocks' reserved slots to have Hilbert–Schmidt norm at most any prescribed \(\tau>0\). At step \(l\) bound the sum of squares of newly introduced matrix entries in the two directions by \(\tau^2 2^{-l}\). New raw columns tested against the finitely many old slots tend to zero by Riemann–Lebesgue on \(H\); old raw columns tested at the escaping new Fourier indices also tend to zero. Consequently these finite requirements are compatible with all spacing and noncollision requirements.

Fill all unreserved \(H\) slots with their direct ambient exponentials. With the data ordered as reserved, direct, and triangle target, the synthesis in reference coordinates after the square changes is
\[
 \begin{pmatrix}
 I+R_1&0&R_2\\
 D&I&E\\
 B&C&I+F
 \end{pmatrix}.
\]
The two \(R\)'s have norms bounded by \(\tau\) times a constant depending on fixed \(N\). The blocks \(D,B\) are bounded in terms of \(N\); \(C\) is bounded independently of \(N\); \(E,F=O(1/\log N)\). These statements follow from the finite block estimates, the Bessel bounds, and the exact filling of the direct reference columns on \(H\). As in the [tetrahedral theorem](../../results/analysis-probability-and-optimization/s1085-polyhedral-boundary-riesz/PROOF.md), choose \(N\) first so the lower-right two-by-two block is invertible by elimination (\(\|F\|+\|C\|\|E\|<1\)), and then \(\tau\) sufficiently small for invertibility of the full operator. Undoing the block changes and reference coordinate map proves the theorem, and the lower bound also rules out duplicate ambient frequencies.

Known Fourier frames for arbitrary polyhedral boundaries are due to [Iosevich–Lai–Liu–Wyman](https://arxiv.org/abs/1905.07032); they are not asserted to be bases. This hinged family is a distinct special case, not a basis theorem for all polyhedral boundaries.
