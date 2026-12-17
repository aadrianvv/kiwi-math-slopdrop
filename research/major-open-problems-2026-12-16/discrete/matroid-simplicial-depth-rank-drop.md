# Matroid simplicial depth when positive ranks drop on lower-dimensional sign cells

Research candidate annex, 17 December 2026. Independent proof audit passed; final priority checking remains separate. It weakens the centering hypothesis of the companion, not its equality classification.

Keep the rank-\((d+1)\) matroid \(M\), vector assignment, general position at the origin on independent sets of at most \(d\) elements, avoiding complex \(\Delta\), and depth \(D\) from the companion `matroid-centered-simplicial-depth.md`. Assume that the nonzero normals span \(\mathbb R^d\), so their spherical arrangement is a regular cellulation. Instead of requiring every strict positive set to span, assume for each spherical sign cell \(\sigma\) of codimension \(c_\sigma=d-1-\dim\sigma\) that
\[
  \operatorname{rk}_M(P_\sigma)+c_\sigma\ge d+1.          \tag{3}
\]
Then \(\widetilde H_i(\Delta)\cong\widetilde H_i(S^{d-1})\) for \(0\le i\le d-1\), and
\[
 D=1+|\mu(M^*)|-\widetilde\beta_d(\Delta)\le1+|\mu(M^*)|.
\]
For \(P_\sigma\) of full rank, the local witness \(D\le1+|\mu(M^*)|-|\mu((M|P_\sigma)^*)|\) still holds. In contrast with the fully centered case, no converse coloop criterion is asserted at rank-deficient directions.

A sufficient hypothesis for (3) is the conjunction of **weak cocircuit centering** \(0\in\operatorname{conv}\{v_e:e\in C\}\) for every cocircuit \(C\), and **relative linear general position**, meaning that the vectors from each independent set of at most \(d\) elements are linearly independent. In this version the normals spanning hypothesis and the usual general position at \(0\) are automatic.

## Proof

Use the same incidence poset \(\mathcal Q\) and projections as in the companion. The projection to the opposite face poset of \(\Delta\) is still a homotopy equivalence. For the other projection \(\mathcal Q\to\mathcal P\), attach the sphere face-poset vertices to the mapping cylinder in descending face order as in the companion. When attaching \(\sigma\), its lower link is homotopy equivalent to \(\mathrm{Ind}(M|P_\sigma)\); its strict upper link is \(|\mathcal P_{>\sigma}|\cong S^{c_\sigma-1}\), using the empty-complex convention for \(c_\sigma=0\). To see the upper link statement directly, choose a point in the relative interior of \(\sigma\). The hyperplanes vanishing there induce an essential arrangement in the normal \(c_\sigma\)-space, and the nonempty relative spherical cells of this transverse arrangement encode exactly the proper cofaces of \(\sigma\); their barycentric subdivision is the normal sphere. Hyperplanes not vanishing have constant sign in the chosen small neighborhood, so no additional restriction is needed.

The total link is the join of these links. The matroid complex of rank \(r_\sigma\) has reduced homology only possibly in degree \(r_\sigma-1\). Joining with the upper sphere shifts that degree by \(c_\sigma\). By (3) the link therefore has no reduced homology through degree \(d-1\), so the cone attachment has none relative through degree \(d\). As the final mapping cylinder is homotopy equivalent to the sphere, the claimed lower homology follows. The Euler argument and the full-rank top-cycle injection are unchanged from the companion.

Under the stated weak centering, the nonnegative set \(P_\sigma\cup Z_\sigma\), where \(Z_\sigma=\{e:u\cdot v_e=0\}\) in the interior of \(\sigma\), meets each cocircuit and hence spans. Extend an independent basis inside \(P_\sigma\) to a basis of \(M\) by adding \(s=d+1-r_\sigma\) elements of \(Z_\sigma\). Choose any \(d\) elements of an \(M\)-basis; their vectors are independent by hypothesis, giving full ambient normal span. In particular \(s=d+1\) is impossible: any \(d\) added zero vectors would be independent and lie in \(u^\perp\). Hence \(s\le d\), and the \(s\) added zeros are linearly independent. The cell \(\sigma\) is contained in the intersection of their orthogonal hyperplanes, so \(c_\sigma\ge s\). This proves (3).

## Relation to the strong case and to known bounds

This result applies to genuinely rank-deficient directions. For example, take a rank-\((d+1)\) partition matroid with every color supported on an antipodal line through one vertex direction of a centered geometric \(d\)-simplex. Each color is only weakly centered in the ambient space, yet any \(d\) distinct color directions are independent, so (3) holds and the classical sharp example is included. This is a known colorful result ([Adiprasito et al., Theorem 1.2 and Example 1.3](https://arxiv.org/abs/1607.00347)), not an accomplishment claimed here. The full matroid extension and sign-cell rank test are the scope that goes beyond the partition theorem. In the strong-centered companion's sharpness wording, if one insists on full-dimensional cocircuit interiors for a partition, each color must have at least \(d+1\) points; in that permissible size range one can perturb each antipodal cluster so that its convex hull contains \(0\) in its interior while preserving all (relative-general-position) colorful hitting decisions.

[Loho–Sanyal, Question 4 and Proposition 4.5](https://doi.org/10.1007/s00454-022-00446-0) leave the corresponding avoiding-complex Betti number in their bound. This annex does not address all matroid configurations and does not determine the sharp bound on every prescribed matroid.

## A boundary on further weakening

The same numerical bound need not hold assuming only that the convex hull of every union of two distinct cocircuits contains \(0\) (the collection-of-two condition is used in related matroid Carathéodory existence results). For a rank-\((d+1)\) partition matroid, let \(v_0,\ldots,v_d\) be the directions of the vertices of a simplex containing \(0\) strictly inside. In color 0 put \(n_0\) distinct positive multiples of \(v_0\). In color \(i>0\) put \(n_i-1\) distinct positive multiples of \(v_i\) and one negative multiple. Every pair of colors includes a color whose hull contains \(0\), and relative linear general position is automatic from the simplex directions. The positive barycentric dependence on the \(v_i\) is unique up to scaling, so a colorful choice hits precisely when all multiples have the same sign. Only all-positive is possible. Its depth
\[
 n_0\prod_{i>0}(n_i-1)
\]
exceeds \(1+(n_0-1)\prod_{i>0}(n_i-1)\) whenever the latter product is greater than one. The example fails (3) on the open chambers missing color 0, not just at a wall. It rules out transferring the upper bound wholesale to this weaker existence hypothesis, not a separately corrected bound.
