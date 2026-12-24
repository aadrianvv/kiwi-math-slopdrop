# Alternative circuit for Fröberg (5 variables, 7 equal-degree forms): a finite-interpolation criterion

This criterion is used by the companion proof of the eventual five-variable, seven-generator case. The deformation is adapted from [Vojdanovski, Fröberg’s conjecture in four variables](https://hexagonmath.org/pdf/2612.00504v3), §4. No prior four-variable conclusion is assumed.

Let S=k[x_1,…,x_5] in characteristic zero, d≥e≥1, t≥4e−4 with d≤t. Take four general degree-e forms G cutting a reduced complete intersection Z⊂P⁴, I=(G_1,…,G_4), and take seven degree-d forms F_i=Σ_a B_ai G_a with B a general 4×7 matrix of forms of degree d−e. Set τ=4e−5, Q=S/I. Consider:

A. Σ F_i S_{t−d}=I_t.
B. Any relation Σ b_i F_i=0 with all b_i∈I_{t−d} is a Koszul boundary.
C. The map B:Q_{τ−d}^7→Q_{τ−e}^4 is injective.

If these three conditions hold, then for seven freely generic degree-d forms in five variables, in degree t either their quotient vanishes or every relation is a Koszul boundary. All three tests are Zariski-open rank conditions (for B, rank of restricted multiplication plus rank of the Koszul boundary equals dimension of its domain). They can therefore be checked at different specializations, including nonreduced CI choices in finite computations.

## Proof of criterion

Over the field of independent coefficients of G and B the coordinate algebra D of the finite scheme Z is a field of degree N=e⁴. Indeed the incidence of four forms and one common point is a vector bundle over P⁴, irreducible, and the generic fibre of its projection to form-space has degree e⁴ and is separable. Adjoining further independent parameters preserves the field property. Fix a linear form nonzero on Z to dehomogenize; let C_j⊂D be the image of S_j, with C_j=0 for j<0. Saturation gives C_j≅Q_j. The first differences of dim C_j have generating polynomial (1+…+z^{e−1})⁴ by regularity. Hence C_t=D, C_τ is a hyperplane, and dim C_j+dim C_{τ−j}=N. For nonzero η vanishing on C_τ, the pairing η(xy) on the field D is perfect. Multiplication and dimensions give C_j^⊥=C_{τ−j}.

By A and B the degree-t cokernel of F is D, and its relation space modulo Koszul boundaries identifies by evaluation with a subspace U⊂D⁷. Also U⊂ker(B:D⁷→D⁴) by reducing any relation modulo I² and using the free conormal basis of the complete intersection. Deform F_i independently by λ times a generic form of degree d. The first variation on U is

    Ψ:U→D,       y↦Σ u_i y_i,

with u_i independently generic in C_d. Suppose it has a nonzero kernel vector y and nontrivial cokernel. Take a nonzero β in the pairing annihilator of its image, over the rational function field of the deformations. Differentiate Ψ y=0 in the independent coefficient directions of u_i; the term Ψ y′ is killed by η(β·). Thus η(β y_i C_d)=0 for each i. Consequently β y∈(C_{τ−d})⁷∩ker B=0 by C. But β is a nonzero field element, contradiction. Thus Ψ has maximal rank. Surjectivity supplies the full target rank in the deformation. In the injective case the residual kernel dimension is at most the dimension of the old boundary space, while the boundary rank can only rise under generic deformation; hence every generic relation in degree t is Koszul.

## Downward persistence and the auxiliary Koszul test

First, C-type injection persists downward by multiplying a kernel element by powers of a nonzerodivisor on Q. For B, persistence downward from t=69 at d=26,e=13 follows because for generic conditioned F the Koszul boundary ∧² S⁷→S⁷ with entries F is injective through total degree 70. To check this last open property alone, set G_a=x_a^{13}, and use the seven F obtained by raising the variables in the list

    x₁², x₂², x₃², x₄², x₁x₅, x₂x₅, x₃x₄

to the thirteenth power. In a monomial multidegree the boundary map is the oriented incidence matrix with edges (i,j) for which F_i F_j divides the multidegree. No cycle is possible below degree 78. A finite audit of this bound is: for every ordered tuple of distinct indices of length r=3,…,7 in the unscaled list, take the coordinatewise maximum of the r exponent sums of pairs of consecutive tuple members (including last-first), and sum its five entries. The minimum is 6. Equivalently:

    V=[(2,0,0,0,0),(0,2,0,0,0),(0,0,2,0,0),(0,0,0,2,0),
       (1,0,0,0,1),(0,1,0,0,1),(0,0,1,1,0)]
    from itertools import permutations
    assert min(sum(max(P[j][k]+P[j-1][k] for j in range(r)) for k in range(5))
               for r in range(3,8) for P in permutations(V,r)) == 6

Now if b is a relation vanishing on Z one degree below the known range, write x_i b=∂w_i by B. Then x_j w_i=x_i w_j by injectivity of ∂ one further degree up, so all w_i=x_i w for a common polynomial w and b=∂w. Iterate.

## Power substitutions and bounded rounding

The three fixtures can be checked independently and their open rank conditions then intersected in characteristic zero. In each substitution (x_i\mapsto x_i^q), every exponent residue class modulo (q) is a direct summand, with old degree obtained by subtracting the residue sum and dividing by (q). This applies on the polynomial ring, CI ideal, quotient and Koszul complex. The residue sum is at most (5(q-1)) in five variables and (4(q-1)) in four. Ideal surjectivity persists upward, while the two injectivity assertions persist downward as above. The exact starting thresholds are given in [the main proof](froberg-ci-eventual.md).

Write `r=d−D`. For C, raise each F_i by multiplying its column of B by a general form of degree d−D, regular on Z. A kernel vector at the desired source degree 4e−5−d then multiplies componentwise into an old kernel vector of degree 4e−5−D≤D−1, and must vanish.

For A and B we use the following auxiliary fact in four variables. Take four generic degree-e forms G and six independently generic conditioned forms F_j in their ideal with degrees D_j between D and D+r. Then for D sufficiently large, their multiplication spans the whole polynomial ring in degrees ≥(21/8)D−3+6·r, and is injective on the direct sum of coefficients in total degrees ≤(14/8)D−1.

To see this for all degrees D_j=D, use a four-variable fixture with e₀=4,D₀=8, G_a=x_a⁴, F₁,…,F₄=x_a⁸, and F₅,F₆ degree 8 generated in order, keeping monomials of maximum exponent ≥5, advancing `s=(1664525*s+1013904223) mod 2^32` and using `s mod 1009`, starting once at seed 63841 for the two polynomials, only on kept monomials. In the quotient by x_a⁸, multiplication by F₅,F₆ over F₁₀₀₉ has rank 246 in the 246×492 matrix at total degree 18 and rank 112 in the 336×112 matrix at degree 13. Monomials use ascending lexicographic exponent tuples. Thus ordinary multiplication is onto at 18, injective at 13 (the four pure powers have no syzygies below 16). Substitution with scale D/8 gives the claimed baseline bounds. Multiplying one F_j by a linear form preserves injectivity at fixed total degree. To raise its degree while preserving surjectivity at a cost of at most one total degree, the remaining five forms must span upon restriction to that linear form's hyperplane. This holds generically in the required range: in three variables specialize G to x₁ᵉ,x₂ᵉ,x₃ᵉ,(x₁+x₂+x₃)ᵉ and four of the retained forms to powers of the same four linear forms of the appropriate degrees ≤d. Their ideal contains all four d-th powers. Strong Lefschetz for the monomial complete intersection of the first three powers gives vanishing of the quotient by all four in degrees ≥2d−1 (multiplication by (x₁+x₂+x₃)^d is onto by symmetry and unimodality). This range contains the required degrees for large D. Lifting the restriction and dividing the remainder by the linear form completes the step. Iterating and intersecting the requisite nonempty open conditions proves the auxiliary fact.

Finally raise the seven five-variable forms individually from D to d. For A multiply one F_i by a general linear form ℓ. First match the target on ℓ=0 by the other six forms using the four-variable auxiliary fact. The remaining element of I is divisible by ℓ and its quotient is still in I by regularity on S/I. Apply old A one degree lower and multiply back. Thus A at the final degrees is available for

    t≥113D/42−4+7·r

once D is large enough. For B at each degree raise, any new relation b vanishing on Z is an old such relation after multiplying its ith coefficient by ℓ. By old B write that relation as an old Koszul boundary with skew coefficients w_{ij}. The ith component says ℓb_i=Σ_{j≠i} w_{ij}F_j. Reduction modulo ℓ and auxiliary injectivity in total degree t−deg F_i (using the old F_i) give ℓ|w_{ij} for every j≠i. Dividing the incident skew coefficients by ℓ gives the new Koszul representation. This applies throughout t≤70D/26−1 since t−deg F_i≤1.7D−1. All the specialized choices above prove open conditions for independent generic data.
