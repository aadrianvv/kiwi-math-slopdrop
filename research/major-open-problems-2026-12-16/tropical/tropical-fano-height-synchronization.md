# Paving split lifts and a mixed-characteristic synchronization obstruction

We prove an arbitrary-rank stress-free lift for weighted paving splits, an exact mixed-characteristic Fano height condition, and rank-three and adjacent-rank flag counterexamples to lifting locally realizable subdivisions over any valued field. The latter obstructions concern a system of heights, not the combinatorial subdivision in isolation.

Conventions: valuations take real values, with v(0)=∞, and all Plücker heights use the minimum convention. A realization of projective heights can be normalized by a common additive shift (row determinant). Ground sets are finite. A flag has actual nested row spaces over one valued field.

## 1. Subdivision and all initial matroids

Let M be a rank-r paving matroid on E, r≥2, represented over an infinite field k, and let H run through its hyperplanes of size at least r. Choose λ_H>0. Give each r-set B weight λ_H if B⊆H, and 0 otherwise. No B can be in two such H, since distinct hyperplanes meet in at most r−2 elements. The lower convex lift on Δ(r,E) is the function
\[
  F(x)=\sum_H\lambda_H \max(0,x(H)-(r-1)).
\]
Indeed at most one summand is positive: x(H)+x(H')≤r+|H∩H'|≤2r−2. The central region is P(M), by the base rank inequalities: sets of rank≤r−2 in a paving matroid have size equal to rank, and the remaining nontrivial proper rank inequalities are exactly those hyperplanes. The cap for H is the polytope x(H)≥r−1 in the hypersimplex; it is integral, e.g. by the one partition capacity x(E−H)≤1. Its bases are all r-subsets of H and all sets of r−1 points of H and one outside. Represent the cap over k by generic rank-r vectors on H and a single generic vector repeated at all outside elements. On each central or cap cell F is affine and agrees at the vertices with the prescribed weights. Convexity, and the convex combinations of vertices on each cell, imply that F is exactly the lower envelope. Thus the heights define a valuated matroid and the subdivision is independent of the positive λ_H. All initial matroids are representable over k, including lower-dimensional cells: a face of an ordinary representable matroid base polytope is a direct sum of minors (minimizing-weight bases use the successive flats or subsets of the weight filtration).

Paving split membership is established machinery, e.g. Joswig–Schröter, [*Matroids from hypersimplex splits*](https://doi.org/10.1016/j.jcta.2017.05.001). This part is supplied for self-containment; it does not assert anything about realizability of the height function itself.

## 2. Positive lifting by the incidence stress

Fix a representation of M as columns A_e∈k^r and for each H choose a nonzero normal linear form n_H with kernel spanned by H. In the space of both columns and normals consider the incidence map with one coordinate n_H(A_e) per incidence e∈H. Its differential at the given representation is surjective iff the following system has only the zero stress:
\[
    \sum_{H\ni e}\omega_{H,e}n_H=0\quad(e\in E),\qquad
    \sum_{e\in H}\omega_{H,e}A_e=0\quad(H).
\]
These are exactly the equations for a linear combination of rows of the differential to vanish. An easy sufficient condition is an empty (3,r)-core of the incidence bipartite graph: every nonempty edge subgraph has either a point of positive degree at most two or a hyperplane of positive degree at most r−1. For a hypothetical stress use its nonzero edge support. At the point in the first case, any two distinct incident normals are nonproportional; at the hyperplane in the second case, any ≤r−1 of the columns are linearly independent by paving. Both contradict a nonzero stress. The same lift below works whenever one chosen representation is stress-free, whether or not its incidence graph satisfies peeling.

Assume surjectivity. Choose an invertible Jacobian minor and freeze the other variables; the formal inverse function theorem applies over k (recursion on total degree needs only the invertible linear part). Prescribe the incidence values n_H(t)(A_e(t))=t^{λ_H}d_{H,e} over Hahn k((t^R)), with residue constants d_{H,e} to be chosen. The formal substitution is well-defined: the finite list of input exponents has a positive minimum, so at each bounded exponent only finitely many monomials can contribute. Reduced columns and normals remain the original ones. For each H change row basis with last row n_H(t) and determinant a unit, completing with fixed rows from the residue basis. For every r-subset B⊆H, expanding in the last row gives t^{λ_H} times a linear form in (d_{H,e})_(e∈B) modulo higher order. This residue linear form is nonzero because any r−1 points of H are independent. Avoid finitely many such zero hyperplanes over infinite k. The r-subsets that are bases of M remain unit determinants. Hence the chosen heights lift, through the originally specified residual representation, for every positive assignment λ.

Priority boundary: incidence/Jacobian smoothness itself is standard; the conclusion concerns all split heights, not just irreducibility of the ordinary realization space. Related work on ordinary realization spaces includes [*Paving matroids: defining equations and associated varieties*](https://arxiv.org/abs/2403.13718) and [*Solvable and nilpotent matroids*](https://arxiv.org/abs/2408.12784). Empty (3,r)-core is sufficient, not alleged necessary.

## 3. Exact Fano height condition

Label the rank-three Fano configuration by columns 1=e1, 2=e2, 3=e3, 4=(1,1,0), 5=(1,0,1), 6=(0,1,1), 7=(1,1,1). Its lines are 124, 135, 236, 167, 257, 347, 456. Give every other basis height 0, with these seven heights λ_i>0 (∞ allowed). Over a valued field with infinite residue and containing the finite heights in its value group, the heights lift iff
\[
 \min\bigl\{v(2),\lambda_1,\dots,\lambda_7\bigr\}
 \quad\text{is attained at least twice}.
\tag{1}
\]
The all-∞ minimum is allowed (then the field must have characteristic 2). Necessity holds without the residue-size or value-group assumption.

Proof. Given a lift, normalize the first three columns by the inverse of their basis matrix, a unit determinant. Plücker coordinates against two basis columns show that each displayed 1 entry of columns 4–7 is a unit, while the three displayed zeros have positive valuation. Use diagonal row and unit column scalings to gauge the first two coordinates of column 4 and first and third of column 5 to 1 (the two row-ratio choices are independent), and scale columns 6 and 7 to have respectively second and first coordinate 1. Restore the first three columns individually to the identity. The columns now take the form
\[
 C_4=(1,1,a),\quad C_5=(1,b,1),\quad C_6=(c,1,d),\quad
 C_7=(1,1+v,1+u),\qquad d=(1+u-w)/(1+v).
\]
Here v in the matrix is a variable, distinct from the notation for the valuation. The first six line minors in the given order are a, −b, c, w, −u, v. Write s for the last, det(456)=bd−1−d+a+c−abc. The relation is
\[
 0=(b-1)(1+u-w)+(1+v)(-1+a+c-abc)-(1+v)s .
\tag{2}
\]
It is affine-linear in each one of the seven variables and its constant and linear terms are −2+a+b+c−u−v+w−s. Every nonlinear monomial has at least two distinct positive-height factors. If the total minimum is finite, a unique minimum in (2) is impossible. If all seven heights are infinite the equation is −2=0.

For sufficiency in the finite minimum case, choose any variable whose required height attains the minimum (there must be one). Assign the others elements of their prescribed heights or zero for ∞. By generic residues the numerator of the equation after deleting the chosen variable has exactly the minimum valuation, since at least one other term (possibly −2) attains it and their residue equation is a nonzero affine linear function of the independent minimum-height residues. The coefficient of the selected variable is a unit: its constant part is ±1, and all other terms have positive valuation. Solve the affine equation exactly. The condition forces residue characteristic 2. Column reduction is the Fano configuration itself, so all 28 other minors have valuation zero. For minimum ∞ use the displayed Fano matrix in characteristic 2.

Explicit rational 2-adic check: set a=b=c=u=v=w=4, giving d=1/5 and s=−282/5. Six Fano-line minors have valuation 2 and the last valuation 1; all others are units. Thus the mixed-characteristic remark after Speyer, [Berkeley dissertation (2005), Proposition 4.5.9](https://websites.umich.edu/~speyer/thesis.pdf#page=97), as printed, misses the case of a unique circuit minimum equal to v(2) (and the tied-minimum boundary). The equal-characteristic statement there is prior and agrees with (1). Its Example 4.5.6 also already gives a different global nonlift with every cell individually realizable, over a specified residue characteristic not 2 or 3. The next obstruction is independent of the choice of base field and varies within one combinatorial subdivision.

## 4. Several Fano restrictions force the same arithmetic height

Work over an infinite k of characteristic 2. In homogeneous coordinates use the affine origin O=(0,0,1), the three directions D1=(1,0,0), D2=(0,1,0), D3=(1,1,0), and, for each j=1,…,k0 with k0≥2, the three affine columns
\[
 P_{1,j}=(s_j,0,1),\quad P_{2,j}=(0,s_j,1),\quad
 P_{3,j}=(s_j,s_j,1).
\]
Choose nonzero scalars s_j generically. The 4+3k0 points are simple. For exact incidence, the nonbasis triples lie on the infinity line; one of three rays with O, D_i and all P_(i,j); or one of the three per-j lines through two different P_(i,j) and the missing direction. Here is why the genericity condition is available. If two finite points use the same direction, their line through O contains no finite point of another direction. If three directions differ and the scales are not all the same, their determinant, up to sign, has the three pairwise products of their scales in characteristic 2. These give distinct monomials for three different scales, and for two equal scales the common square is the unique surviving monomial. If all three scales coincide the determinant is s_j²≠0. With one direction at infinity and two finite points the determinant is a linear form in the scales. Distinct scales can vanish identically only when both points lie on the corresponding ray. At matching scales the two directions of the finite points sum to the missing direction. A triple with O and two finite points is dependent exactly on a ray. Two distinct infinity directions and one affine point automatically give an independent triple. Thus the unspecified incidences are excluded by finitely many nonzero polynomial conditions. One may take s1=1 by global affine rescaling. Infinite k (e.g. the algebraic closure of F2) suffices.

Give all dependent hyperplanes height L>0 except for H_j={D3,P_(1,j),P_(2,j)}, where choose 0<λ_j<L. Extend to all triples as in §1. Each 7-point restriction O, D1,D2,D3,P_(1,j),P_(2,j),P_(3,j) is a Fano configuration. Its sole minimum positive line height is λ_j, so (1) forces v(2)=λ_j in any lift. Thus if λ_j are not all equal the heights have no realization over *any* valued field. Nevertheless every initial matroid is realizable over the same residue field k, by §1.

Conversely, if all λ_j coincide with v(2)<L, the mixed-characteristic valued field has infinite residue and L is in its value group, use the displayed matrix with unit representatives s_j of generic residues. The exceptional line minors are ±2s_j, whereas every other nonbasis triple is exactly zero in this matrix (directions, rays, and the two other affine lines per j). Perturb every entry by an element of valuation at least L with independently generic leading residue at height L. Every old zero triple has rank two over the residue field, so its first derivative at this matrix is nonzero in the residue perturbation entries. Make its leading perturbation nonzero by avoiding finitely many hyperplanes. Higher perturbation terms do not interfere. Unit basis determinants and exceptional line minors keep their original valuations. The initial weights thus lift exactly. In particular this is a genuine arithmetic obstruction for positive lengths in one fixed subdivision, not an obstruction to the combinatorial subdivision being liftable with some lengths.

## 5. Individually and locally realizable adjacent flags with no joint field

Use k0=2, L=4, λ_1=2, λ_2=1. Let ν on the ten points be the height vector from §4 and mark e=P_(1,2). On the other nine let q(B)=ν(B) on triples and p(A)=ν(A∪{e}) on pairs. Both supports are uniform, and (p,q) is in FlDr(2,3;9) by Brandt–Eur–Zhang [*Tropical flag varieties*, arXiv:2005.13727](https://arxiv.org/abs/2005.13727) Theorem 5.1.2 (deletion/contraction). These two marginals lift individually over the *same* algebraically closed 2-adic field scaled so that v(2)=2. For q remove e from the displayed standard lift in §4; no residue triple from H_2 survives, so all target height-4 determinants vanish before perturbation and only H_1 has the smaller height. The same first-variation construction gives q. For p use the usual equality of rank-two Dressian and tropical Grassmannian, e.g. the statement cited in BEZ’s proof of Theorem 5.2.1. The rational height values lie in the scaled value group.

If there were jointly realizing row spaces U₂⊂U₃ over any valued field, take a basis of U₂, extend it by a third row to a basis of U₃, and append marker column (0,0,c). The old minors are the minors of U₃ and the minors through e are c times U₂ minors up to sign. Normalize the rank-three common shift and choose v(c) to fix the other shift (the shifts belong to the value group since there are given height-zero bases in both slices). This would realize ν, impossible by §4.

Every common initial flag nevertheless has a realization over the same k of characteristic 2. Given an old-element weight vector ω, let q_min and p_min be the minimum old-weight-adjusted heights separately. Put weight q_min−p_min on e. Then both types of minima tie on the augmented ground set, hence both branches appear in the initial matroid of ν. By §1 this initial matroid is represented over k. Its e-deletion and e-contraction are exactly the desired pair of initial matroids (tie is needed to see both). At a representing matrix, projecting the rank-three space and projecting its e-coordinate-zero subspace produces the rank-three and rank-two nested spaces. Thus neither the individual tropical Grassmannian tests nor all common initial flag realizability can detect the arithmetic incompatibility.

Scope compared with BEZ Example 5.2.4: their smaller (rank 2,3; n=6) counterexample is discussed over a residue-characteristic constraint, and its augmented seven-point valuation is one Fano restriction (the lines 124, 135, 236, 456 become infinite and 257, 167, 347 get positive heights). Formula (1) allows this single restriction to lift when the valued field is allowed to vary. Here two forced values for the same integer forbid *every* field, though even both marginals lift over one fixed field. This is also distinct from Eur [arXiv:2611.23785](https://arxiv.org/abs/2611.23785), a noncompletion between gap-two nested tropical spaces. No minimality on the nine old points claimed here.
