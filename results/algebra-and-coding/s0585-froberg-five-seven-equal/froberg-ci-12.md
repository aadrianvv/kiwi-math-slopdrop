> Supporting manuscript: only the explicitly identified sections are used and checked for the equal-degree theorem; any separate broader assertions in this file are not admitted as independently reviewed results.

# Fröberg in five variables for seven nearly equal generic forms: a finite Schur-amplification proof

**Claim.** Let S=k[x₁,…,x₅] over a characteristic-zero field. For seven generic forms of positive degrees d₁,…,d₇, write m=min d_i, M=max d_i. If either

* m≥14,000 and M≤1.00001m, or
* m≥75,000 and M≤1.001m,

then the quotient Hilbert series is the truncation of ∏(1−z^{d_i})/(1−z)⁵ just before its first nonpositive coefficient. In particular this gives all equal degrees d≥14,000. These bounds are sufficient, not claimed sharp. No unrestricted all-degree theorem is inferred.

This is a single self-contained route modulo standard complete-intersection facts, monomial strong Lefschetz and the explicit finite elimination checks in froberg-ci-12-replay.md. It does not use the larger earlier fixtures. The field-valued deformation below is adapted from the proof of Proposition 4.1 in Vojdanovski, *Fröberg’s conjecture in four variables*, https://hexagonmath.org/pdf/2612.00504v3, §4; its four-variable conclusion is not used.

## 1. Complete-intersection criterion

Fix e≤m, t≥4e−4 and τ=4e−5. Take general degree-e forms G₁,…,G₄ in S, I=(G₁,…,G₄), Q=S/I, and a general 4×7 matrix B with column i of degree d_i−e. Set F_i=Σ_a G_a B_ai. Consider three tests:

1. A: multiplication by F maps ⊕S_{t−d_i} onto I_t.
2. B: all relations on F with coefficients in ⊕I_{t−d_i} are Koszul boundaries.
3. C: B maps ⊕Q_{τ−d_i} injectively into Q_{τ−e}⁴.

Each is open on the parameter space with G a complete intersection, since the relevant pieces have constant dimension and for test B the two consecutive ranks must sum to the middle dimension. Thus separate specializations suffice, including nonreduced complete intersections. We claim that these tests imply that *freely generic*, unconditioned forms of degrees d_i in degree t have either zero quotient or only Koszul relations.

Indeed over the field of independent coefficients of G,B the affine coordinate algebra D of their dehomogenized common G-zero scheme is a field of dimension e⁴. The incidence of four forms and one common projective point is a vector bundle over projective space and irreducible; the generic fibre over forms is finite of degree e⁴ and reduced, hence integral with this field as coordinate algebra. A fixed generic linear form gives a chart containing all the points. Further purely transcendental extensions preserve the field property. Let C_j⊂D be the dehomogenized image of S_j, zero for j<0. Saturation gives C_j≅Q_j. The successive dimension differences have generating polynomial (1+⋯+z^{e−1})⁴. In particular C_t=D, C_τ has codimension one, and dim C_j+dim C_{τ−j}=e⁴. Choose a nonzero linear functional η vanishing on C_τ. Since D is a field the pairing η(xy) is perfect; multiplication and these dimension identities give C_j^⊥=C_{τ−j}.

By A the degree-t cokernel is D, and by B the relation space modulo Koszul boundaries injects by evaluation into D⁷ with image U. Reducing a relation modulo I² and using the complete-intersection conormal basis gives U⊂ker(B:D⁷→D⁴). Vary F_i by λ times independently generic degree-d_i forms, with evaluations u_i∈C_{d_i}. The induced first variation is

    Ψ: U→D,      y↦Σ_i u_i y_i.

If it has both a nonzero kernel vector y and nontrivial cokernel, take a nonzero β in the η-pairing annihilator of the image, all over the rational function field of perturbation coefficients. Differentiate Ψy=0 in each coefficient direction: the term Ψy′ is killed by η(β·), as U is defined over the unperturbed field. Thus β y_i∈C_{τ−d_i} for every i. Test C now gives βy=0 since βy∈ker B, impossible in a field. Hence Ψ has maximal rank.

We repeatedly use the elementary first-variation lemma: for a linear pencil P+λR its rank over the rational function field is at least rank P plus the rank of ker P→coker P induced by R. Choose old pivot columns and on a basis of a suitable subspace of ker P divide the new outputs by λ, obtaining independent constant terms. Thus if Ψ is onto the deformed map is onto. If Ψ is injective the kernel dimension of the deformation is at most the old Koszul image dimension, while the rank of the boundary map cannot decrease generically. Hence all new relations are Koszul, proving the claim.

## 2. Finite checks

All multiplications below use ordinary graded pieces; an index u on the A or B multiplication denotes *total target degree*, and on the C matrix multiplication denotes *source degree*. All ranks in this section are exact, with explicit generator recipes and a standalone pure-Python verification in froberg-ci-12-replay.md. Binary rank lower bounds transfer to characteristic zero by integral minors; the quotient bases in C are free integral monomial bases. The seed rules are only a compact deterministic description of forms.

### A and B

In five variables set I₀=(x₁¹²,…,x₄¹²), and let F,V be the binary tuples of degrees 24,22 in I₀ in the replay. Put P_u:S_{u−24}⁷→(I₀)_u for multiplication by F. The checks are:

* P₆₁ is onto, rank 656304.
* The map from S₃₈⁷⊕S₃₆⁷ to (I₀)₆₂⊕(I₀)₆₀ with blocks [P₆₂,0; V,P₆₀] is onto, rank 1314624.
* On (I₀)₄₀⁷ the map P₆₄ has rank 703605 of 805350 columns. The difference is 101745=21·binom(20,4).

For the last equality to imply test B generically, the second Koszul boundary must be generically injective at total degree 64. In fact it is so through 65: substitute the twelfth powers of the variables in the seven monomials

    x₁², x₂², x₃², x₄², x₁x₅, x₂x₅, x₃x₄.

In each monomial multidegree the pair boundary is an oriented incidence matrix on seven vertices, with an edge ij exactly when F_iF_j divides that multidegree. Every simple cycle requires degree at least 6·12=72, by direct enumeration of the minimum total degree of the lcm of its edge products in the seven unscaled monomials (minimum 6; replay included). Thus each graph through degree 65 is a forest. This open property and the restricted-rank lower bound hold simultaneously for generic F in I₀; hence the restricted kernel equals the Koszul image.

This property descends from 64 to lower degrees: for an I₀-valued relation b one degree lower, write x_j b=∂₂w_j for every j. Then ∂₂(x_iw_j−x_jw_i)=0, so injectivity one degree higher implies x_iw_j=x_jw_i. Unique factorization gives w_j=x_jw for a common w, and b=∂₂w. Iterate.

### C

Now take Q₀=S/(x_i¹²−x₅¹²:1≤i≤4). Let B₀,U,W be the 4×7 binary matrices of degrees 12,10,9 in the replay, and write M_j:(Q₀)_j⁷→(Q₀)_{j+12}⁴ for multiplication by B₀.

* M₂₂ is injective, rank 76622. This persists downward because x₅ is regular on Q₀.
* For each i=1,…,5 the following block matrix is injective, of full column rank 237790:

        [ M₂₃     0      0  ]
        [   0   M₂₃      0  ]
        [   U   x_iW    M₂₁ ].

Here the three source groups have dimensions 84630,84630,68530. No surjectivity of M₂₃ is assumed (its actual binary kernel has dimension 3667).

### Auxiliary restriction

In four variables, with G_a=x_a⁴, the replay supplies six conditioned degree-8 forms, the first four x_a⁸. Multiplication by the other two modulo the first four has rank 246 of 246 rows in total degree 18 and 112 of 112 columns in degree 13 over the field of 1009 elements. This gives ordinary surjectivity at 18 and ordinary injectivity at 13, since the four powers have no relations below 16.

## 3. Residue amplification with Schur corrections

Put q=⌊m/24⌋, D=24q, e=12q. The substitution x_i↦x_i^q decomposes the ring freely over the substituted ring with residue basis x^a, a∈{0,…,q−1}⁵. This decomposition also applies to the corresponding substituted ideals, quotients and Koszul maps, by flat base change. A total degree t at residue a is an old degree (t−|a|)/q when this is integral; negative pieces vanish. We first obtain the tests at equal degree D.

**A.** Choose balanced nonnegative integers ρ_i with Σρ_i=2q and ρ_i≤⌈2q/5⌉. Use the substituted ideal generated by the q-th substitutions of I₀ and perturb the substituted F by λx^ρ V(x^q). The new tuple still belongs to that ideal and has degree D. In total degree

    t≥64q+⌈2q/5⌉−4

every target residue a has old degree j≥60 since |a|≤5q−5. All j≥61 are covered without perturbation by upward persistence of P₆₁ (the ideal is generated in degree 12). If j=60, then |a|≥4q+⌈2q/5⌉−4, so each a_i≥⌈2q/5⌉≥ρ_i. Thus s=a−ρ is a valid source residue with old total degree 62. On ker P₆₂ in that residue the induced map to coker P₆₀ is multiplication by V, onto by the paired test. Distinct a give distinct s and there is only this one shift, so all missing targets are filled simultaneously. The first-variation lemma proves A.

**B.** At any t≤65q−1 the old degrees are ≤64, so the scaled, downward-persistent B test holds for generic conditioned forms.

**C.** Use the substituted grid and, with the same balanced ρ and balanced σ of sum 3q, perturb B₀(x^q) by

    λ[x^ρ U(x^q)+x^σ W(x^q)].

This is a matrix of degree e. At source degree s≤24q−5, only old source degrees ≤23 occur. All ≤22 have zero kernel. An old kernel element is therefore supported on residues a with j=23 and |a|=s−23q≤q−5.

Project the first variation to target residues b with old target degree 33 (corresponding to M₂₁). For the U term this requires no carry in a+ρ; for the W term it requires exactly one carry in a+σ, giving old multiplier x_iW when that carry is at i. Each fixed target b has at most one possible bad source through each of the two shifts since addition modulo q is a permutation. Its outputs modulo im M₂₁ are therefore U y+x_iW z, where y,z∈ker M₂₃; missing preimages contribute zero. The triple test for i forces both y and z to vanish if this output is zero modulo im M₂₁.

Every bad a appears in at least one such target. If there is no carry in a+ρ this is immediate. Otherwise some a_i≥q−ρ_i. Since σ_i≥ρ_i there is a carry at i in a+σ; for j≠i one has a_j≤ρ_i−5, hence a_j+σ_j≤⌈2q/5⌉+⌈3q/5⌉−5<q. There is just one carry. This proves injectivity on the entire old kernel after passage to the cokernel, without an assumption of disjoint target sets for the two shifts. Thus C holds at source τ−D=D−5 by the first-variation lemma.

### Initial auxiliary ranges

For the four-variable restriction use the uncorrected substitution of scale D/8=3q in the auxiliary check. Its upward and downward persistence give ordinary surjectivity in total degrees ≥21D/8−3 and injectivity in total degrees ≤14D/8−1. Here the bound on the sum of four residue exponents is 4(D/8−1). The powers of the G_a are of the required degree e.

## 4. Degree rounding

Set r_i=d_i−D and r=m−D∈[0,23]. For C, multiply column i by a regular form of degree r_i on Q. A kernel vector at the new source degrees τ−d_i would multiply into an old kernel vector at degree τ−D, so the test persists.

For the four-variable auxiliary multiplication of six conditioned forms, changing their degrees from D to any values between D and M preserves injectivity through 14D/8−1 and gives surjectivity from 21D/8−3+6(M−D). To see this, raise one column at a time by multiplying it by a general linear form ℓ. A relation at fixed total degree becomes an old relation by multiplying its affected coefficient by ℓ. For surjectivity, match the target first modulo ℓ using the other five forms; then divide the remainder by ℓ and apply surjectivity at total degree one less. The matching step is valid generically from degree 2M−1: on the three-variable hyperplane, specialize G_a to the e-th powers of x₁,x₂,x₃,x₁+x₂+x₃, and four retained forms to the corresponding powers of their required degrees ≤M. Their ideal contains all four M-th powers. The monomial complete intersection of the first three M-th powers has strong Lefschetz element x₁+x₂+x₃ in characteristic zero, with socle degree 3M−3. By symmetry and unimodality, multiplication by its M-th power is onto in degrees ≥2M−1. Thus matching holds. In the ranges here,

    2M−1≤21D/8−3,
    21D/8−3+6(M−D)≤64q+⌈2q/5⌉−4.

Indeed D≥m−23, M≤1.001m and m≥14,000 suffice. These inequalities follow by inserting these bounds (e.g. the difference (161/60−21/8)D=(7/120)D dominates 1+6(M−D)). Every special choice above certifies a nonempty open condition, so restriction and the old multiplication properties can be imposed simultaneously on general data.

Likewise raise the seven degrees one at a time in five variables. For A, after replacing F_i by ℓF_i, match an element of I_t on ℓ=0 by the six other forms via the auxiliary surjectivity. The remaining element is divisible by ℓ, and its quotient is still in I by regularity on S/I. Old A in degree t−1 finishes the lift. Hence A holds in degrees

    t≥64q+⌈2q/5⌉−4+Σ_i r_i.

For B, suppose b is an I-valued relation after one raise. Multiplying b_i by ℓ produces an old I-valued relation. By the old test write it as a Koszul boundary with skew coefficients w_{ij}. Its ith component reads ℓb_i=Σ_{j≠i}w_{ij}F_j. Reduction modulo ℓ gives a relation on the remaining six forms of total degree t−deg F_i (old degree). Through t≤65q−1 this is ≤41q−1≤14D/8−1. Auxiliary injectivity forces ℓ to divide every incident w_{ij}; dividing those skew coefficients gives the new Koszul representation. Therefore B remains valid through 65q−1.

## 5. Critical range and conclusion

Put α=2.690675, β=2.6907. Let T be the first nonpositive signed coefficient of ∏(1−z^{d_i})/(1−z)⁵. Then

    αm−2.5<T≤βM−1.5.

Here is an elementary check. Write f(t)=binom(t+4,4) for t≥0 and 0 otherwise. For equal degrees h≥1000, coefficients below 2h are positive (for h≤t<2h the ratio f(t)/f(t−h)≥((2h+3)/(h+3))⁴>7). For 2h≤t<3h the signed coefficient times 24 equals

    h⁴P(x)−(5/2)h²Q(x)+135/16,   x=(t+2.5)/h,

where P(x)=x⁴−7(x−1)⁴+21(x−2)⁴ and Q uses squares instead. On [2,α], Q<0 by convexity and P>0: P′(2+y)/4=15y³−15y²−9y+1 decreases on [0,0.70], and both endpoint P values are positive, in particular P(α)=18524178043923/512000000000000000. At t=⌈βh−2.5⌉ one has β≤x≤2.70, P(x)≤P(β)<−0.0007, |Q(x)|<100, forcing a negative coefficient. This proves the equal-degree window.

For t≤2.70m the signed coefficient is f(t)−Σ_i f(t−d_i)+Σ_{i<j} f(t−d_i−d_j), increasing weakly under a unit increase of any d_i≥m. By Pascal the change is b(u)−Σ_{j≠i}b(u−d_j) with u=t−d_i, b(u)=binom(u+3,3) for u≥0 and 0 otherwise. If u≥m then u≤1.70m, and each factor (u+k)/(u−m+k), k=1,2,3, exceeds 2. Hence b(u)>8b(u−m), which suffices. If u<m the assertion is immediate. Since βM<2.70m, comparison with the two equal-degree windows gives the stated mixed window.

Let ε=0.00001 or 0.001 according to the claimed range. We have Σ_i r_i≤7r+6εm, since at least one d_i equals m. The following two inequalities hold throughout each range by substituting its smallest m and r=23:

    (α−161/60−6ε)m + 0.5 ≥ (7−161/60)r + 0.8,
    (65/24−β(1+ε))m + 0.5 ≥ (65/24)r.

Using ⌈2q/5⌉−2q/5≤0.8, these imply that T−1 and T both satisfy the A and B thresholds, as well as the criterion's t≥4e−4. Therefore the two critical alternatives from §1 apply.

For freely generic forms the pair Koszul boundary is injective through T: substitute powers ⌊m/2⌋ in the cycle witness of §2 and pad each monomial individually to degree d_i by a power of x₅. Padding cannot decrease a cycle lcm, and 6⌊m/2⌋>T. The signed coefficients through T thus equal quotient dimension minus the dimension of relations modulo the Koszul image, since there are no triple terms. At T−1 a positive signed coefficient excludes zero quotient, so all relations are Koszul. At T a nonpositive signed coefficient and either alternative force zero quotient, including equality. Koszul-only descends successively as in §2 using injectivity one degree higher, and vanishing of the quotient ascends by multiplication by the variables. This proves the claimed Hilbert series.
