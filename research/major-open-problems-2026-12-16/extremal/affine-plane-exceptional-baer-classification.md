# Classification at the first possible local exception count

This is a sharpness companion to the local-only repair lemma in [the inversive exceptional-points proof](inversive-plane-exceptional-points.md), not a counterexample to its global cubic criterion.

Let \(s\ge2,\ q=s^2\), and let \(V\) consist of \(q^2-s\) good points and \(s\) exceptional points \(B\). Let \(\mathcal L\) be a family of distinct \(q\)-subsets such that every pair meeting the good set is on exactly one line. There is no initial condition on pairs within \(B\). Then either \((V,\mathcal L)\) is an affine plane, or it is obtained by **Baer collapse**: take a projective plane of order \(q\) containing a Baer subplane of order \(s\), remove the subplane points, and adjoin the same fresh set \(B\) to each external trace of an extended Baer line. All other lines are retained only on the remaining good points.

**Priority.** The residue identified below is the classical Baer semiplane. [Jungnickel, *Divisible semiplanes, arcs, and relative difference sets* (1987), §1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/8F575E463DD742360F7AA02F8CD3FE0A/S0008414X00005034a.pdf/divisible-semiplanes-arcs-and-relative-difference-sets.pdf) credits Dembowski for the reconstruction of its projective plane and the group-size threshold for projective origin. We give an elementary reconstruction for completeness. The additional point here is that *every* non-affine boundary case of the exceptional-pair repair lemma is forced to have exactly this residue; the classical reconstruction itself is not new.

## Saturation of the exact-degree argument

For \(u\in B\) let \(r_u\) be its line degree. As in the repair lemma,
\[
 r_u\ge q+1,\qquad
 r_u(q-s)\le q^2-s.
\]
At \(s^2=q\), the second inequality is \(r_u\le q+s+1\). The sum of the excesses over \(q+1\) is a nonnegative multiple of \(q\), and it is at most \(s^2=q\). If it is zero, all degrees are \(q+1\), and the degree-based repair lemma gives the affine plane (since \(s<q\)). Otherwise equality holds everywhere and each bad point has degree \(q+s+1\). The good traces of the lines through a fixed bad point partition the good points, because every pair involving that point and a good point is covered once. Since \((q+s+1)(q-s)=q^2-s\), all these traces have the minimum size \(q-s\). Thus every line that meets \(B\) contains all of \(B\).

Put \(t=q-s,\ u=q+s+1,\ v=tu=q^2-s\). The good traces of the lines containing \(B\) now partition the good points into \(u\) groups of size \(t\). Within a group a pair already occurs on its \(B\)-containing line, and across groups each pair occurs on a unique all-good line. Every good point belongs to exactly \(q\) all-good lines, since it is on one \(B\)-containing line and its full degree is \(q+1\). Thus there are \(v\) all-good lines, each meets any group at most once, and the good residue is a square group-divisible design.

## Reconstruction from the residue

Let \(M\) be the \(v\) by \(v\) good-point/good-line incidence matrix, with row and column sums \(q\), let \(J\) be the all-ones matrix, and let \(D\) be the point-group matrix (block diagonal with \(u\) all-ones blocks of size \(t\)). Then
\[
 MM^\top=q I+J-D.
\]
On the span of the all-ones vector this has eigenvalue \(q^2\). On its orthogonal complement the eigenvalues are \(q\) and \(q-t=s\), according as the vector has sum zero in each point group or is constant on groups. In particular \(M\) is invertible. Define
\[
 D'=q I+J-M^\top M .
\]
It is a symmetric \(0\)-\(1\) matrix with diagonal one, since distinct good lines meet in at most one point. Because \(M^\top M\) has the same eigenvalues as \(MM^\top\) and the all-ones vector is again an eigenvector of eigenvalue \(q^2\), the eigenvalues of \(D'\) are \(0,t\), and its row sums are \(t\). Thus \((D')^2=tD'\); rows joined by a \(1\) are identical, since their dot product equals both squared norms. The good lines therefore partition into \(u\) classes of \(t\) disjoint lines.

Multiplying the formula for \(MM^\top\) by \(M\) shows \(DM=MD'\). At an entry \(x,L\) this says that \(L\) meets the point group of \(x\) if and only if a line of the class of \(L\) covers \(x\). Consequently each class covers exactly \(q\) whole point groups, with every member line meeting each covered group once, and omits the other \(s+1\) point groups. Each group is covered by \(q\) classes, since each of its points has degree \(q\) and each class covers at most once. Two groups are jointly covered by exactly \(t\) classes: the \(t^2\) pairs between them are covered once, and every jointly covering class supplies \(t\) pairs. Inclusion-exclusion shows that two groups are jointly omitted by exactly \(u-2q+t=1\) class. It follows also that two classes jointly omit exactly one group: their omission sets can intersect at most once by the preceding group-pair count, and the \(u\) groups supply \(u\binom{s+1}{2}=\binom u2\) omitted class pairs.

Adjoin a new point for each good-line class, and extend each good line by the new point of its class. Extend each good-point group by the \(s+1\) new points whose classes omit that group. The resulting lines all have length \(q+1\). Two good points are joined by an extended group exactly when in the same group, and otherwise by a unique extended old line. A good point and a new point are joined by an extended old line if the corresponding class covers that point, and otherwise by its extended group. Two new points are joined by the unique extended group jointly omitted by their classes. This gives a projective plane of order \(q\) (the parameters and exact point-pair coverage force line-pair coverage). The new points and their restrictions from extended groups constitute a projective subplane of order \(s\), and all other lines meet it in one point. Undoing this reconstruction and appending the same fresh \(B\) to the external group lines recovers the original exceptional pair-covering family. \(\square\)
