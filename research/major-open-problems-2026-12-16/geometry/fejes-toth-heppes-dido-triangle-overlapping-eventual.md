# Exact Dido floor for all sufficiently large triangular arrangements, including overlaps

**Theorem.** There exists an absolute \(n_0\) such that for every \(n\ge n_0\) and every triangle \(K\), the greatest total area enclosed by \(n\) translates of \(K\), with arbitrary overlaps allowed, is
\[
 |K|\big(\lfloor n(n-3)/6\rfloor+1\big).
\tag{1}
\]
Here “enclosed” is the union of all bounded complementary components. The lower bound is precisely Fejes Tóth–Heppes's construction, [1966, pp.416–417](https://real-j.mtak.hu/5451/1/StudScientMath_01.pdf#page=424). Their finite conjecture varies \(K\) over *all* convex bodies. The present statement does not settle that problem, or address \(n<n_0\) for triangular arrangements. It is a same-package strengthening of [the exact packing result](fejes-toth-heppes-dido-triangle-packings.md), which covers disjoint-interior translates for every \(n\).

## 1. An almost-optimal arrangement has one cyclic frontier and only consecutive overlaps

Suppose for contradiction that along unbounded \(n\) triangular arrangements exceed the normalized floor. For fixed \(n\), as in the [linear-term proof](fejes-toth-heppes-dido-linear-term.md), perturb the triangle translates generically and enlarge them by common homothety enough to contain the original closed union. Take the perturbation and enlargement so small that the part \(E_n\) of the original chambers outside the enlarged closed union still strictly exceeds the floor when divided by the enlarged body area: any original strict gap allows this by the eventual-retention argument for each point and continuity of area of the body. Use the restricted gauge-cell graph in the enlarged open union. By affine invariance use the same centroid-zero standard triangle \(K\) as body after this change, with \(D=K-K\), and work in area units \(|K|\). Its adjacent hexagonal vertex pairs have determinant \(2|K|\).

The linear proof applies verbatim to these near-optimal proxy data. In particular it has a dominant exterior block cycle with \(b=n-O(1)\) sites, other blocks account for at most \(O(1)\) area, and from its sector subtraction and contact average it gives
\[
 |E_n|/|K|\ \le\operatorname{SA}(P_n)/|K|-n/2+o(n),
\]
where \(P_n\) is the dominant signed center polygon. Since \(|E_n|/|K|>\lfloor n(n-3)/6\rfloor+1\), this forces \(\operatorname{SA}(P_n)/|K|\ge n^2/6-o(n)\). The signed center area upper bound is \(\ell^2/6\), where \(\ell=\sum_i\|t_{i+1}-t_i\|_D\le b\le n\). Thus \(b=n\) eventually by integrality and \(\delta=n-\ell=o(1)\).

There are also eventually no meeting pairs of nonconsecutive translates. If such a pair exists along a subsequence, its smaller cyclic index gap \(k\ge2\) is \(o(n)\), since the normalized center loops converge along a further subsequence to a simple Wulff traversal, and the two sites are within bounded distance. Use the chord of norm at most one between the sites to cut the oriented center loop into two closed walks of norm length at most \(k+1\) and \(n-k+1\). Their signed areas sum exactly to the old one, so the signed-area inequality bounds the latter in normalized units by
\[
 \big[(k+1)^2+(n-k+1)^2\big]/6\le n^2/6-cn
\]
for large \(n\), a contradiction (the difference of the numerator from \(n^2\) is \(-2n(k-1)+2k^2+2\) and \(2\le k=o(n)\)). This rules out even mere nonconsecutive contacts, and avoids any long-range overlap estimate in the exact upper calculation.

## 2. An exact finite-dimensional upper objective with overlap allowance

Write \(d_i=t_{i+1}-t_i\), \(\ell_i=\|d_i\|_D\), \(\delta_i=1-\ell_i\). In the cyclic order of the six vertices \(v_j\) of \(D\), each edge has
\[
 d_i=x_i v_{j_i}+y_i v_{j_i+1},\qquad x_i,y_i\ge0,\quad x_i+y_i=\ell_i,\quad z_i=1-x_i-y_i.
\]
The side \(j_i\) can be chosen arbitrarily if \(d_i\) is on a vertex ray. For the true arrangements \(\max_i\delta_i=o(1)\), so the \(d_i\) are nonzero for large \(n\). Let \(s_1,s_2,s_3\) be the opposite-pair sums of the six total vertex coefficients. Closure makes the high-minus-low difference in each opposite pair equal to a common \(k\), with “high” the three alternating directions of cost \(2/3\) in the packing theorem.

The overlap of two translates at displacement \(d\in D\) has area exactly \(|K|(1-\|d\|_D)^2\). In triangle barycentric coordinates a contact pair \(a,b\in K\), \(a-b=d\), consists of two nonnegative triples \(\alpha,\beta\) of sum one with prescribed coordinate differences \(D_j=\alpha_j-\beta_j\); here \(\sum_jD_j=0\) and \(\ell=\sum_j(D_j)_+=\|d\|_D\). Write \(\alpha_j=(D_j)_++r_j,\ \beta_j=(-D_j)_++r_j\) with \(r_j\ge0\) and \(\sum_j r_j=1-\ell\). This exhibits the overlap as a translate of the triangle scaled by \(1-\ell\). It also proves that each contact pair differs from the unique pair for \(d/\ell\) by \(O(1-\ell)\) in the fixed normalized triangle, by comparing to the triples \((D_j)_+/\ell,(-D_j)_+/\ell\).

In the packing proof the loss attached to a consecutive pair \(a,b\) is \(S(a,b)+\frac12\det(a,b)\), and it arises by the exact turning identity at the geometric cycle plus shoelace. That identity is not affected by overlap. The pair loss is Lipschitz in a fixed neighborhood of the boundary-contact pairs: both rays stay away from zero and separated from coincidence, uniformly by compactness and the opposite supporting faces, and the sector integral has bounded angular derivative there. Its normalized value here is therefore
\[
 x_i c(v_{j_i})+y_i c(v_{j_i+1})+O(\delta_i)
\]
by the affine cost interpolation on a side of \(D\) proved in the packing theorem. In taking actual occupied cell sectors, the only error is at most twice the sum of adjacent pair-overlap areas, because there are no other meeting pairs by §1. The error is \(O(\sum_i\delta_i^2)\) in normalized units. Thus splitting every \(d_i\) into two directed pieces and convexifying as in the packing proof yields
\[
 |E_n|/|K|\le V :=
 f(\ell)-\frac14\sum_{r=1}^3(s_r-\ell/3)^2
         -\frac12k(k+1)-\sum_i x_i y_i+C(n-\ell),\qquad
 f(u)=u^2/6-u/2+1 .
\tag{2}
\]
Here \(C\) is fixed absolute; splitting improves the signed center area by \(x_i y_i\) in normalized units. Formula (2) uses the same hexagon shoelace area with real total mass \(\ell\) and the contact-weighted cost \(\ell/2+k/2\). The \(+1\) in \(f\) is precisely the sector sum correction for one positively oriented simple exterior cycle. This argument bounds all the retained chambers by the filled region of that cycle minus the union.

## 3. Closure-preserving transfers force all lengths to one in the upper optimization

Fix the side assignments \(j_i\) of the true model. Regard (2) as a real polynomial objective on the compact polytope of variables
\[
 x_i,y_i,z_i\ge0,\quad x_i+y_i+z_i=1,\quad
 \sum_i(x_i v_{j_i}+y_i v_{j_i+1})=0.
\tag{3}
\]
Only the true arrangements have to be geometrically feasible; (3) relaxes the optimization. The objective \(V\) is well-defined on the entire polytope, including zero lengths.

At a hypothetical maximum of \(V\) strictly exceeding \(\lfloor f(n)\rfloor\), we have \(\delta=n-\ell=O(1/n)\) and
\[
 \max_r|s_r-\ell/3|+|k|=O(1).
\tag{4}
\]
Indeed \(-k(k+1)/2\le1/8\), \(\sum_i x_i y_i\ge0\), and \(f(n)-f(\ell)=\delta((n+\ell)/6-1/2)\). These give the slack bound from \(V\ge f(n)-1\), then complete the square in \(k\) in (2) to bound the other deviations.

The polytope (3) is integral in its group probability coordinates. At a vertex, the sum of dimensions of the minimal local simplex faces containing its groups is at most two, since otherwise the two global displacement equations permit a nonzero two-sided perturbation within those faces. Choose a local reference option in each support. The columns of the displacement constraint for the at most two remaining local coordinates are differences between distinct options among \(0,v_j,v_{j+1}\); they belong to the six unit hexagonal lattice directions. At a vertex these columns have full rank. A single column is primitive (it has a coordinate \(\pm1\) in standard triangle lattice coordinates), and any independent pair has determinant \(\pm1\). The right side is integral since the reference options are lattice vectors. Thus the free local coordinates, and all probabilities, are integral. It follows that the least possible \(\delta=\sum_i z_i\) on (3) is an integer. For large \(n\), (4) gives \(\delta<1\), so a feasible configuration with \(\delta=0\) exists.

If the maximizing point has positive \(\delta\), take the direction to some feasible \(\delta=0\) point. Within each group, express this direction as nonnegative transfers from the options whose probabilities decrease to those whose probabilities increase. Each transfer column is a unit hexagonal vector as above; together they give a weighted positive zero combination by the global closure. Decompose this combination into balanced circuits of two or three transfers: repeatedly take an available opposite pair when present; otherwise at most three distinct nonparallel directions remain, and any positive zero combination must use one of the two alternating triples (\(120^\circ\) in regular-hexagon coordinates). In either case the circuit coefficients are all one, so subtract the smallest available transfer weight in that pair or triple and continue. This is a finite decomposition into sign-compatible circuits, each respecting the group sums and global closure. The direction reduces \(\delta\), so at least one circuit reduces it at an integer rate of at least one per unit parameter. That circuit can be followed for a sufficiently small positive parameter: each donor probability is positive originally, as was true for its assigned sign-compatible transfer.

Along this circuit the \(f(\ell)\) derivative is at least \(\ell/3-1/2\), tending to infinity with \(n\). Every other contribution in (2) has uniformly bounded derivative, by (4), \(0\le x_i,y_i,z_i\le1\), and the presence of at most three unit transfers. Thus \(V\) strictly increases for large \(n\), contradicting maximality at a point with \(\delta>0\). At \(\delta=0\) the objective (2) is exactly the packing theorem's directed side objective, which is at most \(\lfloor f(n)\rfloor\) by its circuit rounding argument. Hence (3) cannot have any maximum above the floor for all large \(n\). This contradicts the retained strict gaps and proves (1).

The proof is asymptotic only in forcing the exact finite answer for the triangle shape beyond a universal threshold. The compactness step does not give an effective value of \(n_0\), and no conclusion is drawn for general varying convex shapes.
