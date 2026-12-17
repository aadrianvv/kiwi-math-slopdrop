# Affine-diameter means: the weak-position question is false, and a sharp definable dichotomy

Research draft, 17 December 2026. Independent review pending.

An affine diameter of a full-dimensional compact convex body K in R^d is an unordered closed segment [a,y] whose endpoints lie in opposite parallel supporting hyperplanes of K. Write N(K,x) for the number of distinct such segments through x (infinite allowed), and N_a(K)=V(K)^{-1}∫_K N(K,x) dx. Use F(K,u) for the exposed face of K in unit normal direction u, L(F)=span(F−F), and D=K−K. Call a normal direction u **strong** if L(F(K,u))∩L(F(K,−u))={0}; this is equivalently the dimension-additivity of the two opposite faces. All statements below are for d≥2 unless explicitly narrower.

**A.** Under the weak general-relative-position hypothesis stated by Bárány, Hug and Schneider (BHS), the mean N_a(K) can be infinite in every d≥3, even for a C∞ boundary, no facets, and only point or segment exposed faces.

**B.** For any convex body K definable in an o-minimal expansion of the real field, exactly one of these holds: an open nonempty subset of int K consists of points through each of which there are continuum many affine diameters; or

    N_a(K) ≤ ((d+1)/V(K)) ∫₀¹ V((1−t)K−tK) dt − 1 ≤ 2^d−1.          (1)

In the finite alternative, equality at 2^d−1 holds if and only if K is a simplex. In particular every definable K for which all normals are strong is in the finite alternative. More generally, without assuming the finite alternative, the mean of the count of diameters admitted by at least one strong normal satisfies the first bound in (1).

**C.** For any definable K, almost every x for which N(K,x) is finite has odd N(K,x). Thus the parity question of Soltan (2005, Problem 6.5) and simplex characterization in Problem 7.2 hold for all definable bodies, not just those in either general-position class. In the latter problem, the condition is N(K,x)=2^d−1 at every interior x, not merely existence of one such x.

## 1. Weak-position counterexample

BHS, *Affine diameters of convex bodies*, arXiv:1403.7158v2, p. 2, explicitly impose the following and ask if it implies a finite mean: **whenever** dim(F(K,u)+F(K,−u))=d−1, then dim F(K,u)+dim F(K,−u)=d−1. Their Section 6 instead defines *strongly* general relative position by additivity at every u. These are distinct. They prove the question's affirmative answer for polytopes and in the plane (Theorems 1.1 and 1.2), and announce it for bodies with C² support function.

Let e be the last coordinate vector and K=B^d+[-e,e]. For u·e≠0, F(K,u) is a point. For u·e=0, it is the unit-ball support point u plus [-e,e]. Opposite exposed-face sums therefore have dimension 0 or 1, never d−1 for d≥3. This is the exact weak condition, despite a one-dimensional common direction at every horizontal u.

Write p=(x,z) with 0<||x||<1 and |z|<1, and choose the horizontal unit vector u=x/||x||. Set t=(1−||x||)/2∈(0,1). The segment joining (u,z+ts) to (−u,z−(1−t)s) passes through p at weights (1−t,t). For all sufficiently small real s both last coordinates are in (−1,1), so both endpoints are on opposite parallel supporting planes. Distinct s give distinct segments (the orientation is fixed by u). This entire positive-volume barrel region has continuum many diameters.

For a smooth-boundary version choose the even convex C∞ function ψ with ψ(0)=ψ'(0)=0 and ψ''(z)=η(z−1)+η(−z−1), where η(s)=0 for s≤0 and η(s)=exp(−1/s²) for s>0. Then ψ=0 on [−1,1], ψ is strictly convex outside, and grows unbounded. Use K={ (x,z) : ||x||²+ψ(z)≤1 }. Its level-set gradient is nonzero: if x=0 on the level, then ψ(z)=1 and ψ'(z)≠0. If a nontrivial segment belongs to the boundary, strict convexity of ||x||² forces equal horizontal coordinates, and the only nontrivial affine interval of ψ is inside the plateau; hence ||x||=1 on that segment. At these points the smooth normal is horizontal. All exposed faces are therefore points or the same kind of vertical segments, and the barrel calculation is unchanged. Smoothness here is of the boundary, not of the support function. The capsule is already semialgebraic.

## 2. Degenerate directions: a null exception or continuum

Put A=K and B=−K. Every oriented diameter is given by (a,b,u) with a∈F(A,u), b∈F(B,u), endpoints a and −b. For t∈(0,1) write

    Q^−(u,t) = (1−t)F(A,u) − tF(B,u),
    Q^+(u,t) = (1−t)F(A,u) + tF(B,u).

Let m=d−1 and let r(u)=dim(F(A,u)+F(B,u)). Both Q sets have dimension r(u), since the linear space of their affine hulls is L(F(A,u))+L(F(B,u)). The strong normals are exactly those for which these two spaces have trivial intersection.

The Euclidean normal bundle Nor(D)={(z,u):z∈F(D,u), ||u||=1} has dimension m. Indeed (z,u)↦z+u bijects it bi-Lipschitzly with ∂(D+B^d): the inverse is given by Euclidean nearest-point projection z and its unit residual. Standard definable fiber dimension therefore gives

    dim{ u : u is not strong and r(u)=r } + r ≤ m.                   (2)

All of the sets in question are definable: for example, exposed faces, fiber dimensions and relative interiors are given by quantifiers over the given definable sets. Consider the set E of x for which x lies in the relative boundary of Q^−(u,t) for some nonstrong normal u and some t∈(0,1). At fixed r the incidence (u,t,x) has dimension at most dim{u}+1+(r−1)≤m by (2), so E is d-dimensional Lebesgue null.

For x∈relint Q^−(u,t), the relative-interior rule for linear images of convex sets supplies a representation x=(1−t)a−tb with a,b in the relative interiors of their faces. If the normal is not strong, choose 0≠v∈L(F(A,u))∩L(F(B,u)); the pairs (a+tsv,b+(1−t)sv) for small s are still in the faces and give the same x. This yields continuum many distinct diameters. In particular, outside E, any point with a finite count cannot have even one diameter certified by a nonstrong normal. Denote the union of these relative-interior slices over all nonstrong normals and t by O. It is definable, and if it has positive d-measure then it contains an open subset; remove ∂K to get the first alternative of B.

## 3. Averaged bound for the strong-normal count

Restrict the oriented triple set G={(a,b,u): a∈F(A,u), b∈F(B,u), u strong}. The map (a,b,u)↦(a+b,u) is injective by L(F(A,u))∩L(F(B,u))={0}, and its image lies in Nor(D). Thus dim G≤m. Take a finite C² definable manifold stratification on which the normal projection has constant rank (refine by ranks). Work on an m-dimensional stratum S; smaller strata times t have no d-dimensional image. On S let A_*,B_*,U be derivatives of the a,b,u projections from its tangent space at a point into u^⊥. For the first two images, tangency follows because fixed u supports the body at the basepoint and the point moves along the body in both signs of a small parameter.

The bilinear forms A_*^T U and B_*^T U are symmetric positive semidefinite. For example, the support inequalities on a local chart give

    a(s)·(u(s')−u(s)) ≤ h_A(u(s'))−h_A(u(s))
       ≤ a(s')·(u(s')−u(s)).

By continuity this proves d(h_A∘u)=a·du; differentiating this C¹ form shows symmetry of A_*^T U because the second-derivative terms of u are themselves symmetric. Subtracting the two support inequalities yields monotonicity (a(s')−a(s))·(u(s')−u(s))≥0; divide by the square of the parameter increment to obtain positivity. The same proof works for b.

Write T=im U and E₀=ker U. Symmetry implies A_*E₀,B_*E₀⊂T^⊥∩u^⊥. By constant rank, every tangent vector of E₀ is tangent to a curve with u fixed in the stratum. Consequently A_*E₀ and B_*E₀ lie in the two actual fixed face direction spaces, so their intersection is zero. A_*+B_* is injective on E₀: a sum zero would force both images zero and U already vanishes, so the tangent vector would be zero in the embedded triple stratum. Since dim E₀=dim(T^⊥∩u^⊥), the two images span that target complement as an internal direct sum.

For each 0<t<1 compare the m-dimensional determinants of W_−=(1−t)A_*−tB_* and W_+=(1−t)A_*+tB_*. In the block E₀→T^⊥∩u^⊥ the two determinants agree in absolute value: multiply the B_*E₀ output summand by −1. The remaining blocks mapping the tangent quotient to T, after identifying the quotient via U, are (1−t)P±tQ for symmetric positive semidefinite P,Q. For PSD C,D, |det(C−D)|≤det(C+D), either by conjugating by (C+D)^{−1/2}, or when the sum is singular by the common kernel. The block triangular form now gives

    |det W_−| ≤ |det W_+|.                                            (3)

Use the area formula for Φ(a,b,u,t)=(1−t)a−tb on S×(0,1). Its derivative in t is −(a+b), of absolute normal component h_D(u), so the d-Jacobian is h_D(u)|det W_−|. Every diameter certified by a strong normal contributes at least two preimages, by the two orientations (a,b,u,t) and (−b,−a,−u,1−t); any surplus normals only improve the desired upper bound. For fixed t, use the area's (d−1)-dimensional version for Ψ_t(a,b,u)=(1−t)a+tb. This lands in the boundary of M_t=(1−t)A+tB and has Jacobian |det W_+|. At surface-almost every z in that boundary there is a unique outward normal u; if that normal is strong, the decomposition Ψ_t(a,b,u)=z is unique by directness of the two face direction spaces. Thus the area-formula multiplicity is at most one for surface-almost every z, even when summing all strata. These statements can be computed on countably many relatively compact manifold charts, where the maps are Lipschitz. Combining (3) with these two area formulas gives

    2∫_K N_strong(K,x) dx ≤ ∫₀¹ ∫_{∂M_t} h_D(u(z)) dH^m(z) dt.      (4)

For f(t)=V(M_t), the inner integral equals d/ds|_{s=0+} V(M_t+sD) by first variation of volume. This is the derivative of (1+2s)^d f((t+s)/(1+2s)), namely 2d f(t)+(1−2t)f'(t). Its integral is 2(d+1)∫₀¹ f(t)dt−2V(K), which is precisely the first bound in (1) after normalization. The Rogers–Shephard theorem gives (d+1)∫₀¹ f(t)dt≤2^d V(K), with equality only for a simplex (the exact form and equality are also BHS §3, (3.6)). A simplex is known directly to have 2^d−1 diameters through every interior point, from its complementary nonempty face pairs.

If O has measure zero, then outside a null set all diameters are strongly certified, so (4) proves the second alternative of B. If O has positive measure, the first alternative holds and forces an infinite average. This proves the dichotomy. If all normals are strong, O is empty. Soltan Problem 7.2 for definable K follows already from (1), independently of parity.

## 4. Parity through every generic finite-count point

Translate so 0∈int K. For z∈∂D let C(z) be the compact convex set of decompositions z=a+b, a∈A,b∈B. It is nonempty; every support normal at z certifies each such pair. Swapping orientations gives C(−z)={ (−b,−a):(a,b)∈C(z) }. Let W={z:C(z) is not a singleton}, a definable subset of ∂D. A point x∈int K with finite count outside E from §2 cannot be attained by a pair at a z∈W: any supporting normal of z would be nonstrong, a contradiction to §2. On the relative boundary of W where C(z) is a singleton the decomposition graph has dimension at most m−1, by definable dimension and uniqueness. Its interpolated image including t then has measure zero. Discard this further null set.

On the open definable U=∂D\cl(W), the unique pair (a(z),b(z)) is continuous by compactness, and definable. Use the radial homeomorphism of ∂D with the unit sphere (also definable). There Φ(z,t)=(1−t)a(z)−t b(z) on U×(0,1) is C¹ on its top-dimensional strata, with possible failure only on a definable set of dimension <d and thus null image. The critical points of these C¹ restrictions also have null image by the locally Lipschitz area formula, since full dimensions are equal. Discard these exceptional images. Every preimage of a remaining finite-count p is now a regular local homeomorphism, with z∈U. Oriented pairs through p correspond exactly to these preimages, since z is the difference of the two oriented endpoints and t is the unique interior chord parameter.

For the degree, form the compact d-manifold with boundary

    M = (∂D×[0,1]) / ((z,t)∼(−z,1−t)).

This is the interval bundle over RP^{d−1}; its boundary is naturally ∂D via t=0. The unique pairs on U define a single-valued map there, but a continuous approximate map on all M is needed. For ε>0 use a partition of unity subordinate to an ε-cover of ∂D. Choose one valid pair at each cover center; take the partition-weighted averages a_ε,b_ε. Then a_ε∈A, b_ε∈B, and ||a_ε+b_ε−z||≤ε. Symmetrize by averaging this pair at z with the swapped-negated pair at −z; the same error and membership persist. Near the finitely many z-coordinates of actual preimages of p, use an even continuous cutoff supported in U and equal to one in neighborhoods of those coordinates, and interpolate the approximate pair with the exact unique pair. Thus the approximate pair is exact in those neighborhoods and remains continuous, symmetric and ε-accurate everywhere.

The map Φ_ε(z,t)=(1−t)a_ε(z)−t b_ε(z) descends to M. For small ε all preimages of p lie in the neighborhoods where the approximate pair is exact. Otherwise a converging sequence with ε↓0 has a limiting legitimate pair (A,B are compact and the decomposition-sum error vanishes), through p at a z outside those neighborhoods. This contradicts their construction. The finite fibers now agree exactly with the true unoriented diameter set, and each local degree is 1 mod 2.

For each z∈∂D and any supporting normal u of D there, a_ε(z)·u≥h_D(u)−ε−h_B(u)=h_A(u)−ε. Hence (a_ε(z)−p)·u≥dist(p,∂K)−ε>0, while z·u=h_D(u)>0. The normalized boundary map (Φ_ε−p)/||Φ_ε−p|| is therefore homotopic by straight interpolation (and normalization) to the radial homeomorphism z↦z/||z||. Its degree mod 2 is one. By the boundary formula for the fundamental class of the compact d-manifold M, this is the mod-2 degree of Φ_ε at p, and equals the number of its preimages mod 2. Therefore N(K,p) is odd. This proves C. No claim about the parity of arbitrary nondefinable bodies.

## Primary scope and priority

- I. Bárány, D. Hug, R. Schneider, *Affine diameters of convex bodies*, Proc. Amer. Math. Soc. 144 (2016), 797–812, https://doi.org/10.1090/proc12746, author version https://arxiv.org/pdf/1403.7158v2: p. 2 exact weak-position Question, Theorems 1.1 and 1.2, p. 3 C² support announcement, §6 explicit distinct strong hypothesis plus counterexample to Lipschitzness of the decomposition projection. The positive-measure caveat preceding their question covers a single opposite face sum of dimension d−1 with nonadditivity, not the lower-dimensional swept family in §1 above. Their Theorem 1.1 is the exact average identity for weak-position polytopes; here (1) is a bound for a wider definable class, and continuum alternatives are permitted. Section 6's example is a different obstruction, not a refutation of the weak-position finiteness question.
- V. Soltan, *Affine diameters of convex bodies—a survey*, Expo. Math. 23 (2005), 47–63, https://doi.org/10.1016/j.exmath.2005.01.019, Problems 6.5 (even finite count set null) and 7.2 (simplex characterization), and its §7 exact polytope results. Martini–Soltan, *A theorem on affine diameters of convex polytopes*, Acta Sci. Math. (Szeged) 69 (2003), 431–440, https://www.acta.hu/download.phtml?id=2728, proves parity for polytopes on the stated everywhere-finite hypothesis and recalls planar density in general. The planar case without opposed parallel boundary segments already follows from Hammer–Sobczyk's outwardly simple line family parity theorem (Ceder, Can. J. Math. 16 (1964), 1–11, Theorem 4, https://doi.org/10.4153/CJM-1964-001-3). We claim no novelty in that classical planar scope.
- The ordinary Euclidean normal bundle and its projection from the Euclidean parallel body are classical. The strong-normal tangent block argument above handles definable relative-normal strata without requiring the endpoint splitting to be Lipschitz on ∂D. Targeted source searches located BHS, the planar Makeev kinematic formula, and Baire-category results of Bárány–Zamfirescu and Bárány–Laczkovich; no matching weak capsule, wide definable bound/dichotomy, or definable parity theorem in those primaries. Baire-typical infinitely many diameters are category rather than positive-volume statements and do not settle these scopes. Priority remains provisional.