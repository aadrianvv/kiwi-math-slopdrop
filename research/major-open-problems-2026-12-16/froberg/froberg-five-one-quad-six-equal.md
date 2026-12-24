# Five-variable Fröberg for one quadric and six forms of one common degree

Research manuscript. The uniform proof and the small-degree ranks have been independently checked; literature priority remains provisional. No claim for general five variables, seven equal degrees other than the coincident case d=2, a fixed higher-degree first form, or arbitrary neighboring degree lists.

**Theorem.** Let k be a characteristic-zero field, and let q, f₁,…,f₆ be general forms in k[x₀,x₁,x₂,x₃,y] of degrees 2,d,…,d, where d≥1. The Hilbert series of their quotient is the positive truncation of (1−z²)(1−zᵈ)⁶/(1−z)⁵. Here positive truncation stops permanently at the first nonpositive coefficient.

**Exact dependence on prior results.** For d≥5, the only imported Fröberg rank theorem is the six equal-degree specialization of [Vojdanovski, *Fröberg’s conjecture in four variables*, Hexagon:2612.00504v3, Theorem 1.1](https://hexagonmath.org/pdf/2612.00504v3), which states the positive-truncation formula for every finite list of positive degrees in four variables over characteristic zero. This settles all degrees of this theorem except one via q=y². The critical degree does NOT follow from that specialization: the decisive new step is the field double cover q=y²−ξL², retaining both opposite complementary lifts and controlling the extra odd-degree auxiliary contractions. The rank-three kernel construction and conormal variation are adapted from Vojdanovski §4, particularly Lemmas 4.3–4.4 and (4.4), arising from Migliore–Peterson [*A construction of codimension three arithmetically Gorenstein subschemes of projective space*, Theorem 3.1](https://doi.org/10.1090/S0002-9947-97-01978-8). We prove the two required twists and the evaluation duality directly below, rather than importing a four-variable conormal rank proposition with different degree hypotheses. The other prior Hilbert-function input is Fröberg’s [1985 lexicographic lower bound](https://doi.org/10.7146/math.scand.a-12092). The status of the application of Vojdanovski relies on that precise primary preprint as stated, not on a formalization of its six-form case.

## 1. Graded reduction and integers

Put S=k[x₀,…,x₃], P(v)=[zᵛ] (1−zᵈ)⁶/(1−z)⁴ and P(v)=0 for v<0. Let t be the first v≥0 with P(v)≤0. The target signed coefficient is P(v)+P(v−1). In the specialization q=y² and the six forms all lie in S, the quotient is a free two-component module over the four-variable quotient, shifted by 0,1. By Vojdanovski this yields coefficient P(v)+P(v−1) for v<t and zero at t+1. Thus it remains to exhibit an upper bound max(0,P(t)+P(t−1)) for the generic Hilbert function in degree t. Open rank bounds from different specializations hold simultaneously on the irreducible coefficient space. Since the coefficient at t+1 is nonpositive (just below), these are all the coefficientwise upper bounds for the truncated target; Fröberg’s lexicographic lower bound then forces equality. Indeed a strict inequality at the first differing coefficient would contradict it. Vanishing in one degree forces all later degrees zero.

For d≥5 define
p=⌊t/2⌋, n=p+1, c=6d−5n, b=c+3, θ=2n, τ=θ−4=2p−2.
We use
d≤p, 0≤c≤p−1, n<2d, t<3d, t−d−n<c.                 (1)
The case c=0 here is d=5. For the arithmetic, let B(v)=binom(v+3,3) at v≥0 and 0 otherwise. For d≤v≤2d−1, B(v−d)/B(v) is increasing, and P(2d−1)=d(d+1)(d−4)/3>0. Therefore t≥2d. At v=⌊9d/4⌋=(9d−a)/4 with a∈{0,1,2,3}, expansion gives
384P(v)=−6d³−54(24−3a)d²−6(176−48a+3a²)d+10(12−a)(8−a)(4−a)<0.
The inequality follows already at d=2 by bounding the negative coefficient factors below at a=3 and the last term above at a=0. Thus t≤⌊9d/4⌋. This implies c≥3d/8−5, c≤p−5, n<2d, and t<3d. Also t−d−n≤d/8−1/2<3d/8−5 for d≥19. For 5≤d≤18 the t values in increasing d order are
10,12,14,16,19,21,23,25,28,30,32,34,37,39;
they follow directly by the B formula and give (1). For 2d≤v=2d+j≤⌊9d/4⌋+1, the difference 2(P(v)−P(v−1)) is
−2d²−8dj+10j²−12d+30j+20.
For 0≤j≤d/4+1 and d≥5 this is negative: j(10j−8d)≤0 and −2d²−12d+30j+20≤−2d²−(9/2)d+50<0. In particular P(t+1)≤0. This completes the sign assertion.

## 2. One simultaneous explicit specialization for the matrix

Consider
A: G=O(d)⁶ ⊕ O(p)ᶜ → H=O(n)ᵇ on P³.
Write A_g for the last c columns and A_f for the first six. For c>0 use the following one specialization, not a stack of unchecked independent hypotheses. Choose b distinct scalars a_i∈k. Let
L_i=x₀+a_i x₁+a_i² x₂+a_i³ x₃,  v_i=(1,a_i,…,a_i^(c−1))ᵀ.
Row i of A_g is L_i v_iᵀ. Any four L_i are independent and any c of the v_i are independent. Consequently A_g has fibre rank c everywhere: at most three L_i vanish simultaneously. Over the field of the independent transcendental coefficients of A_f, A is surjective everywhere. In fact its six retained columns evaluate surjectively onto six copies of the rank-three quotient of H by A_g at each point (n−d≥1). In the parameter incidence over P³ the bad rank locus in each 3×6 fibre has codimension 4, so its image has smaller dimension than the parameter space. Equivalently the generic retained columns have no bad point even after algebraic closure. If c=0 the identical codimension count applies to A itself.

Three further facts of this SAME A_g are needed:
1. The relation A_gᵀu=0 has no nonzero tuple u of homogeneous polynomials of a common degree <c.
2. The map S_{q−1}ᵇ→S_qᶜ given by A_gᵀ is onto for every q≥c.
3. For a constant c×b matrix U, if U A_g has skew-symmetric coefficients, then U=0.

For 1, fix i and take a triple point of the hyperplanes whose indices do not include i. Exactly the c rows supported outside that triple survive, with independent v_i, so u_i vanishes. The set of these triple points is interpolating at degree c−1: its cardinality is binom(c+2,3)=dim S_{c−1}, and for each triple the product of the other c−1 hyperplanes among the c+2 indices excluding i separates its point from all the others. Thus u_i=0 in degree c−1, and lower degrees reduce to that degree by multiplying by a nonzero form. At q=c the source and target dimensions are equal, so 1 gives 2 there; multiplication by forms gives every higher degree.

For 3, write u_i now for the constant columns of U. For any c-subset J of the row indices, evaluate at the triple point on the other three hyperplanes. At that point UA_g=Σ_{j∈J}L_j u_j v_jᵀ is skew-symmetric, with each L_j≠0. Fix i∈J and choose a nonzero w annihilating v_jᵀ for j∈J\{i}; then v_iᵀw≠0. The equality wᵀUA_g w=0 gives wᵀu_i=0. Thus u_i lies in the span of the (c−1)-set v_j, j∈J\{i}. Fix c independent v_j other than v_i and omit each one in turn to choose J\{i}; these spans intersect trivially. This proves 3, including c=1. There are no such claims needed when c=0.

## 3. The generic zero scheme, saturation, syzygies and evaluation duality

Write E=ker A, so E has rank three and det E=O(θ), since 6d+cp−bn=2n. The quotient G*→E* shows E*(p) is globally generated, hence E(−2)=∧²(E*(p)) is globally generated, as is E. Take a generic section s of E over the function field of its parameter space; its coordinates in G are
(f₁,…,f₆,g₁,…,g_c).
Use K for the resulting ground coefficient field and continue denoting K[x₀,…,x₃] by S. Let Z be the section’s zero scheme, J=(f_i,g_a), I=(f_i), and Q the saturated ideal of Z. The section–zero incidence is the total space of the kernel of the evaluation of H⁰(E) over P³, integral of the same dimension as the section parameter space. Thus its generic fibre, if nonempty, is the spectrum of a finite field extension D/K. Equivalently the generic section is regular at its zeros; separability in characteristic zero also gives reducedness after geometric base change. Nonemptiness follows from the saturation computation next, which is valid even for a nowhere-zero section.

The dual kernel sequence and exterior sequence are
0→H*→G*→E*→0,
0→Sym²H*→H*⊗G*→∧²G*→∧²E*→0.
Line bundles on P³ have no intermediate cohomology. In every twist the two right quotient maps are surjective on H⁰. Also
H¹(E(v−θ))=H¹((∧²E*)(v))=0 for v≥θ−3,
since H³(Sym²H*(v))=0 there (all its shifts are v−2n). The defining sequence shows the same vanishing for v<n since H⁰(H(v−θ))=0. In particular H⁰(A(−e)) is onto for each e=0,1, using v=θ−e. This verifies the two conormal maps for the single simultaneous specialization in §2.

Let R=ker(E*→I_Z), and use the exact Koszul sequences
0→O(−θ)→∧²E*→R→0,         0→R→E*→I_Z→0.
The image of H⁰(E*(v)) in Q_v is J_v by surjectivity from G*. Also H¹(E*(v))=0. Thus
(Q/J)_v ≅ H¹(R(v)) ≅ H¹(E(v−θ)).
In particular Q_v=J_v for v<n or v≥θ−3, and Q₀=J₀=0 proves Z nonempty. For syzygies on all section coordinates, a degree-v relation maps to H⁰(R(v)); it lifts first to ∧²E* and then to ∧²G*, on H⁰. Subtracting its Koszul boundary leaves a row combination Aᵀu, with u∈S_{v−n}ᵇ. This argument works in every degree.

Choose L∈S₁ nonvanishing on Z and write C_v⊆D for evaluation divided by Lᵛ; let C_v=0 when v<0. The C_v are nested, contain 1 for v≥0, and C₁ generates the algebra D because Z is a closed finite scheme in the affine chart L≠0. We give the filtered duality directly, with τ=θ−4:
dim D−dim C_v = dim C_{τ−v}.                   (2)
Indeed H²(∧²E*(v))=H²(E(v−θ))=0 from the defining sequence. The first Koszul sequence identifies H²(R(v)) with the kernel H³(O(v−θ))→H³(E(v−θ)), whose dimension by Serre duality is dim(S/J)_{τ−v}: the dual map is precisely s on H⁰(E*(τ−v)). The second Koszul sequence, H¹(E*(v))=0 and H²(I_Z(v))=0, give
0→H¹(I_Z(v))→H²(R(v))→H²(E*(v))→0.
The last term is dual to H¹(E(−v−4)), of dimension dim(Q/J)_{τ−v}. Subtraction gives dim(S/Q)_{τ−v} for the first term; the evaluation sequence for I_Z gives it dimension dim D−dim C_v. This proves (2), including negative degrees. In particular C_τ is a hyperplane and C_{τ+1}=D. Let η:D→K be a nonzero functional vanishing on C_τ. The pairing η(uv) is perfect because D is a field. Products and (2) give C_v^⊥=C_{τ−v}.

## 4. Two adjoining degrees of the retained Koszul complex

In both degrees v=t−1,t, we prove
I_v=Q_v;   H_j(f;S)_v=0 for j≥2;   H₁(f;S)_v→D⁶ by coefficient evaluation is injective.       (3)
For the first, v≥θ−3, so J_v=Q_v. Modulo I, the auxiliary generators g_a satisfy A_g g=0. As v−p≥p−1≥c, §2(2) makes all degree-(v−p) multiples of g vanish modulo I. If c=0 then just I=J.

For injectivity take a retained relation whose coefficients vanish on Z. Extend it by auxiliary zeros. On all section coordinates it is Aᵀu modulo boundaries. Boundaries vanish on Z and Aᵀ is fibrewise injective, so u vanishes on Z. As v−n≤p<n, saturation gives u∈J componentwise. The ideal generated by the sequence annihilates its Koszul homology (wedge with an elementary vector supplies the null homotopy for each generator). Thus the extended relation is the boundary ∂W of a full two-chain. If c>0, contract W by any auxiliary covector e_a*. Its contraction is a full 1-cycle, since contraction anticommutes with ∂ and the target relation has auxiliary component zero. Its degree is v−p≤n; there are no Koszul boundaries here since all generator degrees ≥d and n<2d. If v−p<n, the row description forces the contraction zero. The essential odd-critical-degree case v−p=n gives the contraction as Aᵀu_a with constant u_a. The matrix of their auxiliary coefficients is skew-symmetric by the antisymmetry of W and equals U A_g with rows of U the u_aᵀ. §2(3) gives U=0. Thus all auxiliary contractions vanish in every case, and W uses only retained positions. This proves injectivity.

For higher homology only a 2-cycle W can occur since v<3d. Contract by each retained covector, obtaining a relation on the retained list, extended by auxiliary zeros to the full list. Its degree v−d is <2d, so there are no Koszul boundaries, and it equals Aᵀu with u in degree v−d−n. The auxiliary coefficients vanish; §2(1) and (1) force u=0. When c=0, the degree v−d−n is negative by (1), giving the same conclusion. Thus all contractions vanish and W=0.

## 5. Conormal lifts in both complementary twists

Let H_Z⊆D⁶ be the kernel of the map to the conormal space of Z taking basis vectors to the classes of f_i, after trivializing each twist by L. The following stronger-than-single-twist statement holds for e=0,1:
H_Z ∩ (C_{τ+e−d})⁶ lifts to actual retained relations of degree τ+e.                (4)
Indeed extend a conormal relation x by auxiliary zeros. Regularity of the section identifies E*|_Z with the conormal space and gives x=Aᵀu over D. Pair it against arbitrary evaluated sections of G(−e). Each product x_i v_i is in C_τ, because their two filtered degrees add to τ. Thus η(u·Av)=0. By H⁰(A(−e)) surjectivity, testing each target coordinate independently gives u_j∈(C_{n−e})^⊥=C_{τ+e−n}. Lift each u_j to a form in that degree. The resulting Aᵀu is an actual relation on the full section coordinates. Its auxiliary coefficients vanish on Z and have degree τ+e−p≤p−1<n. Hence by saturation they belong to J, in fact to I since the auxiliary generators all have degree p. Subtract Koszul boundaries on one auxiliary and one retained position to erase these auxiliary coefficients, without changing any evaluation. The remaining retained relation is the promised lift.

## 6. Quadratic double cover, rank variation, and conclusion

Adjoin a new transcendental ξ and specialize the quadric to q=y²−ξL². Use B=S[y]/(q)=S⊕yS(−1) as a graded S-module over K(ξ). Let
D'=D(ξ)[b₀]/(b₀²−ξ),    b₀=y/L on the affine section,
and let C'_v=C_v(ξ)⊕b₀ C_{v−1}(ξ). This is a field, since the ξ-adic valuation in D(ξ) is odd on ξ. This generic-field assertion is made before passing to an algebraic closure. By (3) and C_{t−1}=C_t=D, the degree-t quotient B/(f) identifies with D' by evaluation. The S-module splitting gives H_j(f;B)_t=0 for j≥2 and injectivity of first-homology evaluation. Let U⊆(D')⁶ be its image. Then U⊆H'_Z=D'⊗_D H_Z, because reductions of each of the two components are conormal relations. Extend η to D(ξ) and set η'(u+b₀v)=η(v). This induces a perfect field pairing, and considering each of its two components gives
(C'_j)^⊥=C'_{τ+1−j}.
If w∈H'_Z∩((C'_d)^⊥)⁶, the even part lies in H_Z⊗D(ξ) with coefficient degrees ≤τ+1−d and the odd part in it with degrees ≤τ−d. By (4) they lift respectively to degree-τ+1 and degree-τ relations over S; multiply the second by y and add. Multiplying the resulting B-relation by any linear form and by L^(t−τ−2) gives
C'_1 · ( H'_Z ∩ ((C'_d)^⊥)⁶ ) ⊆ U ⊆ H'_Z.                   (5)
The exponent is 0 or 1 and the shift by one in the perfect pairing is essential. All evaluations of B_d form exactly C'_d.

Keeping q fixed, perturb each f_i independently by εh_i, with h_i a general B_d-form, using rationally independent coefficient variables. A first-order variation of the multiplication map in degree t goes from its original kernel (relations) to its original cokernel D'. It kills boundaries and is the map
Ψ: U→D',     z↦Σ_i h_i|_Z z_i.
Here evaluations include the normalization by powers of L. Adjoin the perturbation coefficients to all fields; D' remains a field. We show maximal rank by the standard differential argument, given explicitly. If W=ker Ψ≠0 and the image were proper, choose nonzero β∈D' annihilating the image under η'(β·). For each coefficient variable and every rational function vector w∈W, differentiate the equation Ψw=0. Applying η'(β·) kills the term Ψ(∂w), leaving zero on the directional matrix applied to w. Varying the coefficients of each h_i independently proves βW_i⊆(C'_d)^⊥ for each coordinate projection W_i. Since H'_Z is D'-linear, (5) shows C'_1 βW⊆U. Field multiplication commutes with the defining equation of W, so in fact C'_1 βW⊆W. Because 1∈C'_1 and β is a unit, dimension gives βW=W; hence W is stable under C'_1, which generates D'. Some W_i consequently equals D', contradicting βW_i⊆(C'_d)^⊥, since 1∈C'_d. This proves maximal rank.

For a rank-r matrix deformed by ε, a rank-s variation on kernel→cokernel proves rank at least r+s over the perturbation field: choose bases putting the original nonzero block as I_r and use an s×s nonzero minor in the complementary first-order block, whose order-s leading term survives. Therefore the degree-t quotient after perturbation has dimension at most max(0,dim D'−dim U). By (3) and the Koszul Euler characteristic on B, dim D'−dim U=P(t)+P(t−1). This is the needed upper bound. Perturbations in B_d can be lifted to forms in the five-variable polynomial ring; extending the base field in an exhibited specialization still proves nonvanishing of an original coefficient-space minor. This completes d≥5.

## 7. Small degrees and exact rank replay

For d=1 the generic six linear forms span all linear forms, giving quotient k, as predicted. The cases d=2,3,4 have finite deterministic witnesses over F₁₀₁, hence over characteristic zero by the same integer coefficients and nonzero minors modulo 101. The ranks below are of the degree-v map from ⊕_i S'_{v−d_i} to S'_v, with S' in five variables, for increasing v starting at 0. They give the advertised truncations using the lexicographic lower bound; check only through the first zero.
- d=2: ranks 0,0,7,35; Hilbert function 1,5,8,0.
- d=3: ranks 0,0,1,11,45,119,210; Hilbert function 1,5,14,24,25,7,0.
- d=4: ranks 0,0,1,5,21,65,154,306,495; Hilbert function 1,5,14,30,49,61,56,24,0.

Reproducible witness specification and elimination: reset a 32-bit unsigned state to 314159265 for each d. List the seven forms with degrees 2,d,…,d in order. Within each form enumerate degree vectors with the first exponent increasing from zero, then the next increasing, and so on; last exponent is the remaining degree. For each coefficient update state s successively by s xor (s<<13), s xor (s>>17) using logical right shift, and s xor (s<<5), reducing modulo 2³² after each operation, and use s mod 101. In each degree, for each form in order, multiply this coefficient vector by each monomial of the needed degree in the same monomial order; skip negative needed degrees. In the common monomial order reduce each column modulo 101 by earlier stored normalized pivot columns from its lowest nonzero row upward, normalizing and saving at the first unoccupied pivot. The count of stored columns gives the ranks above. This is only a minor certificate for the three exceptional degrees; the uniform argument is independent of the computations.

## Scope and review targets

The equal six large forms supply exactly six retained coordinate columns, and the specific inequalities in §1 supply both conormal twists and the auxiliary syzygy bounds. This proves neither a neighboring arbitrary mixed list nor the full five-variable conjecture. The scope is distinct from the separate equal-degree theorem for seven generic generators and from results on powers or large degree gaps. Targeted searches did not locate the full quadratic family in the existing literature; the four-variable series and deformation method used here are explicitly credited above. The proofs of the skew test in §2, (2), (4) in both twists, and (5) are the main cold-audit points.