# A uniform short initial window for generic forms of arbitrary degrees

Separate structural extension of froberg-uniform-r.md. No rank computations or fat-point interpolation enter this proof. Characteristic zero suffices. Write n=m+1≥3, f(v)=binom(v+m,m), S=k[x₁,…,x_{m+1}], and

    C_m=(3m+1)binom(2m−1,m),       L_m=(m+1)^m(C_m+4).

**Theorem.** Fix any total degree t≥1 and any list of positive degrees d_i. Ignore d_i>t. For general F_i∈S_{d_i}, multiplication

    P: ⊕_i S_{t−d_i} → S_t,     (b_i) ↦ Σ F_i b_i

has maximal rank provided U=max_i(t−d_i)≤t/L_m. The threshold is independent of the number of forms and of the particular degree distribution.

The empty active list and U=0 cases are immediate, with the zero map from zero input or the span of general degree-t forms, respectively. For a separate full-series consequence see froberg-uniform-band.md.

## 1. The field step with a small remaining defect

We may assume U≥1. Set E=⌊(t−U)/m⌋ and N=E^m. Then

    E≥t/(m+1)>U,        d_i≥mE.

Indeed (m+1)(U+m)≤t by the hypothesis and U≥1. First specialize to the monomial ideal I=(x₁^E,…,x_m^E). Given forms in I of the required degrees, let W=im P⊂I_t, a=codim_{I_t} W, and h=f(t)−Σ_i f(t−d_i). In the range considered, dim I_j=f(j)−N for j=t,d_i. It suffices to achieve

    a=0 if h≤0,               a≤h if h>0.                              (1)

Here is the proof. Pass to the ideal of m freely general degree-E generators G_j and rows F_i=Σ_j G_j B_{ji} with independent coefficients B_{ji} of the prescribed degrees d_i−E. The old a cannot increase, by openness of rank and constant complete-intersection dimensions. As in §2 of froberg-uniform-r.md (adapted from Vojdanovski, [Fröberg’s conjecture in four variables](https://hexagonmath.org/pdf/2612.00504v3), §4), over the independent coefficient field the dehomogenized algebra of the G-zero scheme is a field D of degree N. This follows from irreducibility of the incidence of m forms and one common point, generically finite of degree N, and remains true after adjoining independent transcendental coefficients. The complete intersection is saturated and its graded dimensions stabilize from m(E−1) on. Thus the old cokernel of dimension N+a projects onto D; S_{d_i} evaluates onto D and S_{t−d_i} evaluates injectively since t−d_i<E.

The old kernel evaluates isomorphically to a subspace V⊂D^r of dimension N+a−h. The first variation for independent free degree-d_i perturbations, composed with projection onto D, is a general row V→D with independent coefficients in D. It has maximal rank by the field differentiation argument: a nonzero kernel vector over the rational perturbation field can be differentiated in every coefficient direction, forcing the image to contain all D-multiples of each of its coordinates, hence all of D. For h>0, (1) makes the projected variation injective, so the actual variation is injective. For h≤0, (1) makes the projected variation onto and the old cokernel exactly D. The elementary first-variation rank bound now proves maximal rank for the freely generic map. This use of a partially filled target is important when the number of active forms is small.

## 2. Derivative inside the monomial ideal

Work again in I=(x₁^E,…,x_m^E). For any sublist of the forms, take independent generic F_i in I_{d_i}, over their coefficient field. If the corresponding map has a nonzero relation (b_i), choose j with b_j≠0. Vary only the coefficients of F_j in I_{d_j}; differentiating Σ F_i b_i=0 over that field yields

    b_j I_{d_j} ⊂ W.                                                     (2)

Here W denotes the image for the chosen sublist. This uses an actual rational relation, available by linear algebra over the generic coefficient field. As multiplication by b_j is injective in the polynomial ring, (2) implies

    codim_{I_t} W ≤ B:=f(t)−f(t−U).

For the full list if h≥B we are done: either the conditioned map is already injective, implying generic injectivity, or (2) gives (1). It remains to treat h<B.

We record simple bounds. First B≤U binom(t+m−1,m−1)≤2U t^{m−1}; for the latter inequality the factors (1+i/t)/i are ≤1 for i≥2 and ≤2 for i=1. Also f(U)≤B, since the successive differences of f increase and f(2U)≥2f(U) for m≥2,U≥1. Finally N≥t^m/(m+1)^m≥(C_m+4)U t^{m−1}.

Order the columns arbitrarily and take the shortest prefix whose total input dimension exceeds dim I_t=f(t)−N. This exists since h<B<N. Its input dimension is at most f(t)−N+f(U). Its generic image W admits a relation and (2) applies. The remaining columns have total input dimension strictly greater than

    N−B−f(U) ≥ C_m U t^{m−1}.                                            (3)

We show that these remaining forms may be individually specialized to monomials in I to fill the whole of I_t.

## 3. A packing lemma for varying side lengths

Let a finite collection of axis-parallel rectangular boxes in ℤ^m have positive integer side lengths A_{i1},…,A_{im}. Think of the boxes as separate pieces. Let available cubes have integer side lengths s_j bounded by M, listed in nonincreasing order. A side of length s covers s successive integers. Cubes may extend beyond a box. If

    Σ_j s_j^m ≥ Σ_i ∏_{l=1}^m (A_{il}+M),                               (4)

the boxes can be covered, each cube assigned to at most one box.

Indeed use the cubes in order. The recursive procedure for one box uses total m-volume at most ∏(A_l+M), strictly less if it runs out before finishing. For dimension one this follows by placing consecutive intervals. In dimension m, repeatedly cover the first m−1 coordinates by the recursive procedure using the next available cubes, and use this group as a shelf in the last coordinate with thickness equal to the **last** (smallest) side in the group. Each covered base point is then covered throughout the shelf. A final unfinished shelf, if present, counts toward consumption but not toward thickness. Each group uses m-volume at most its first side times ∏_{l<m}(A_l+M), by induction; the sum of first sides is at most M plus the sum of the preceding completed shelf thicknesses, since sides are nonincreasing. That preceding sum is less than A_m before the last group. This proves the bound and, by exhausting the boxes in order, proves (4).

## 4. Covering the boundary of (2)

Let x^γ be the leading monomial of the b_j from (2), with Σγ_l=v≤U. If v=0 then W=I_t. Otherwise, for every i≤m the leading monomials of W include

    x_i^E x^γ x^β,           |β|=t−E−v,

by (2). The remaining target monomials are among the x_i^E x^α with |α|=t−E and α_l<γ_l for some l. It is harmless to cover duplicates. For each i≤m and each l with γ_l>0 form one box in exponent coordinates: omit any coordinate other than l, give coordinate l length γ_l, and give the other m−1 coordinates length t−E+1, all starting at zero. The omitted coordinate is determined by the total. We need cover only lattice points where this coordinate is nonnegative.

For a remaining column of multiplier degree u_j=t−d_j take cube side s_j=⌊u_j/m⌋+1. Reorder the unused columns by decreasing side. Put M=⌊U/m⌋+1. Then

    f(u_j)≤binom(2m−1,m) s_j^m,

since u_j≤m s_j−1 and (u_j+i)/s_j≤m+i−1 for 1≤i≤m. Also E≥U+1 and M≤U, so t−E+1+M≤t. If h₀ is the number of nonzero γ_l, then h₀≤min(m+1,U) and

    Σ_boxes ∏(A_l+M)
    ≤ m(v+h₀ M) t^{m−1}
    ≤ (3m+1)U t^{m−1}.

Indeed h₀ M≤(m+1)U/m+U. Thus (3) supplies all cubes required in (4).

A cube assigned to a box of type i can be covered by the products of a single monomial of degree d_j in I with S_{u_j}. To see this, take any nonempty set of valid α in its intersection with the box. The sum of their coordinatewise minima **including the omitted coordinate** is at least t−E−m(s_j−1): the omitted minimum equals t−E minus the maximum attained sum of the retained coordinates. This lower bound is at least t−E−u_j=d_j−E. Choose nonnegative exponents β beneath all the minima of total d_j−E and take the column x_i^E x^β. Empty intersections require no column.

Consequently the leading monomials of the old prefix together with the actual monomials supplied by the remaining columns cover the monomial basis of I_t. The resulting image equals I_t by leading-term independence. Choosing these additional columns over the coefficient field of the prefix is a legitimate specialization proving a nonzero open rank condition. This gives a=0, proving (1) also for h<B and finishing the theorem.

