# Equal-degree Fröberg with a uniform generator threshold

**Theorem.** Fix n=m+1≥3 variables over a field of characteristic zero. There is a number R_m independent of d such that for every r≥R_m and every d≥1, the ideal of r generic degree-d forms has quotient Hilbert series

    [(1−z^d)^r/(1−z)^{m+1}]_+.

For n=5 one may take R₄=128⁴=268435456. The constants here are deliberately coarse. A formula for all m appears in §4. No numerical matrix rank certificates are needed.

The quantifier is uniform in d and covers **every** sufficiently large r. Nenashev, [A note on Fröberg’s conjecture for forms of equal degrees](https://arxiv.org/pdf/1512.04324#page=2), Propositions 2–3, gives a density-one (in r as d grows for fixed n) sufficient condition with excluded bands around the rank transitions. In particular if r=f(d+u)/f(u) is integral at an exact transition, where f(j)=binom(j+m,m), that sufficient condition cannot hold: the ratios decrease with u and both endpoints require a nonzero margin. For example u=1 and d a multiple of (m+1)! give infinitely many such integral r. [Nicklasson, Corollary 1](https://arxiv.org/pdf/1502.06762#page=4), treats a high-count range adjoining the size of the full degree-d piece, with a threshold that depends on d. Neither of those statements gives a d-independent threshold. This is also a different direction from increasing the number of variables for fixed degree. Priority for the uniform statement remains provisional.

Write S=k[x₁,…,x_{m+1}]. We use two complementary sufficient criteria for maximal rank of the map

    P: S_u^r → S_t,     (b_i) ↦ Σ F_i b_i,    t=d+u

for independent generic forms F_i∈S_d. The first criterion uses an incidence dimension estimate; the second uses a finite complete intersection followed by a weighted degeneration of interpolation nodes. Both may be checked after scalar extension.

## 1. Small multiplier degree: the incidence criterion

Suppose 1≤u≤d. Write s=f(u) and

    M=[f(t)−f(t−u)]/[f(u)−1] ≤ m ((t+m−1)/(u+2))^{m−1}.              (1)

Then P has maximal rank whenever r≥s+M.

First, if U⊂S_u has dimension v≥1, then

    codim_{S_t}(S_d U) ≤ M (s−v).                                      (2)

After a coordinate change the leading monomials of U in lexicographic order include x₁^u: take the first coordinate point where some nonzero member does not vanish. A standard monomial in degree t for S_d U has all its degree-u divisors standard for U, because leading monomials multiply by monomials. In particular its x₁-exponent is <u.

For 0≤j<u let A_j and B_j be the proportions of standard monomials with x₁-exponent j among all monomials in those blocks of degrees u and t respectively. The block sizes are

    L_j=binom(u−j+m−1,m−1),   H_j=binom(t−j+m−1,m−1).

For each i≤j, a uniform monomial of degree t−j in the other m variables can be reduced to a uniform divisor of degree u−i, since t−j≥u−i. At each step delete variable x_l with probability its exponent divided by the current total degree. Uniformity is preserved since the sum of the predecessor weights for any monomial of degree a−1 is (a−1+m)/a. Decreasing the first exponent from j to i as well proves B_j≤A_i. Thus B_j≤C_j:=min_{i≤j}A_i. The sequence C_j is nonincreasing and H_j/L_j is nondecreasing. By the oppositely ordered weighted means inequality,

    Σ H_j B_j / Σ H_j ≤ Σ L_j C_j / Σ L_j ≤ Σ L_j A_j / Σ L_j.

Here ΣH_j=f(t)−f(t−u) and ΣL_j=f(u)−1, proving (2). For the bound in (1) use ΣH_j≤u·binom(t+m−1,m−1) and f(u)−1≥u f(u)/(u+1).

If the generic kernel of P is nonzero, its vectors of maximum coefficient-span dimension v constitute a dense open of the kernel. Count incidences of F with a relation b of this rank. The tuple b spans a v-plane U in S_u and varies in dimension rv+v(s−v). For fixed b, the condition Σ b_i F_i=0 has codimension dim(S_d U) on the F-tuples. By the fibre dimension theorem the generic kernel has dimension at most

    rv+v(s−v)−f(t)+M(s−v)
    = rs−f(t)−(s−v)(r−v−M) ≤ rs−f(t).

This proves maximal rank. The case u=0 is ordinary linear independence or spanning by generic vectors.

## 2. A finite complete-intersection criterion with no low-degree relations

The following is the easy high-column variant of the generic-field deformation (adapted from Vojdanovski, [Fröberg’s conjecture in four variables](https://hexagonmath.org/pdf/2612.00504v3), §4). Suppose

    u<E,      mE≤d,      I=(x₁^E,…,x_m^E).

If there exist r forms F_i∈I_d for which P has image I_t, then the freely generic P has maximal rank.

Indeed take general degree-E generators G₁,…,G_m and independent general multiples F_i=Σ G_a B_ai. Here and below I denotes their ideal when the generators vary. The required surjectivity to I_t is a nonempty open: the regular-sequence locus has fixed Hilbert function, the multiplication rank can only rise generically, and the power-ideal test is one instance. Over the field of independent coefficients of G and B, the affine coordinate algebra D of the dehomogenized G-zero scheme is a field of degree E^m. The incidence of one projective point and m forms through it is a vector bundle over projective space, irreducible and generically finite of degree E^m over the forms. The generic fibre is therefore integral; a general dehomogenizing coordinate avoids its points. Adjoining the independent B coefficients preserves the field property. Complete intersections are saturated here, and the coordinate-ring Hilbert function stabilizes at E^m from degree m(E−1) by the complete-intersection series.

Consequently evaluation maps the old cokernel isomorphically to D, maps S_d onto D, and is injective on S_u because u<E. Let U⊂D^r be the evaluation of the whole old kernel; it has exactly that kernel’s dimension. Add λ times an arbitrary independent row of degree d to F. On the old kernel the derivative projected to the old cokernel is

    Ψ: U→D,     y↦Σ v_i y_i,

where each v_i is independently generic in D. This map has maximal rank: otherwise a nonzero y in its kernel can be taken over the rational function field of the perturbations. Differentiate Ψy=0 in each coefficient direction of v_i, writing y in a fixed old basis. This shows that the image contains D·y_i for each i. The scalar extension of D is still a field under this purely transcendental extension, so a nonzero coordinate forces surjectivity, a contradiction. Finally a pencil has rank at least its constant rank plus the induced kernel-to-cokernel rank (divide suitable output columns on kernel vectors by λ). This proves the criterion.

## 3. Large multiplier degree: chamber interpolation

For u≥1 set

    a=⌊d/(mu)⌋,     k=⌈t/u⌉.

If a≥2, then

    r≥ k^m−m! a^m                                                    (3)

suffices for maximal rank of P. Take E=au so §2 applies. It remains to generate I_t using at most the indicated number of forms in I_d.

Filter I by the powers x_i^E in order. At step i the additional target modulo the previous ideal is isomorphic, by multiplication by x_i^E, to

    [S/(x₁^E,…,x_{i−1}^E)]_{t−E}.

Use a group of forms x_i^E L^{d−E} with various linear forms L. It suffices that their products with S_u span this additional target after removing x_i^E. Dualize by the monomial pairing ⟨x^α,y^β⟩=δ_{αβ} α!. Write N=t−E and use the last coordinate as 1. A dual polynomial is then supported on exponents

    b∈ℤ_{≥0}^m,     Σ b_j≤N,       b_j<E (j<i).

If it annihilates L^{N−u} S_u, all its jets through order u vanish at the point of L. In homogeneous coordinates this follows because pairing with L^{N−u}x^γ is (N−u)! times the γ-derivative evaluated there for |γ|=u, and lower derivatives follow by Euler’s identity. In particular in affine coordinates the Euler operators ∏(y_j∂_{y_j})^{β_j} for |β|≤u yield the vanishing sums Σ_b c_b b^β y^b.

**The chambers.** Enlarge the exponent domain to the closed polytope

    P_i={b_j≥0, Σ b_j≤(k−a)u, b_j≤au for j<i}.

It contains the indicated support. Change coordinates by z_j=Σ_{l≤j}b_l, z₀=0. Subdivide by all hyperplanes z_j−z_l=hu (j>l, h an integer). Only finitely many are relevant, say |h|≤k. The facets of P_i are among these hyperplanes. Full-dimensional chambers are exactly obtained by specifying the integer parts of z_j/u and an ordering of their fractional parts. Each closed chamber is an integral translate and unimodular image of the simplex of side u with vertices 0,u e₁,…,u e_m: from ordered remainders pass to their consecutive differences, including the first remainder. Its volume is u^m/m!, also in the original b coordinates.

**Assign shared boundaries without collisions.** A convex piecewise-affine function having exactly these cells is

    Φ(z)=Σ_{j>l, |h|≤k} |z_j−z_l−hu|.

Each chamber gives a supporting affine function by choosing signs. In its interior this affine function strictly beats every other chamber’s, since every sign difference costs a strictly positive term. To obtain unique assignments even for support exponents on shared walls, choose a rational interior point z* of P_i off the walls and replace z by (1−ε)z+ε z* for sufficiently small positive rational ε. For the finite support, this moves each point into the interior of a unique chamber of P_i whose closure contains the original point. Compose the affine functions with this perturbation and the b-to-z map and clear denominators uniformly. We have integral affine functions A_c(b)=w_c·b+v_c indexed by chambers with a unique maximizer at each support exponent, belonging to its assigned closed chamber.

**Rank of the jets.** For each chamber c choose the point (λ^{w_{c,1}},…,λ^{w_{c,m}},1) over k(λ) (here λ is an indeterminate). Multiply all its Euler-jet rows by λ^{v_c}, and column b by λ^{−max_c A_c(b)}. The entries are polynomials in λ^{−1}. Setting λ^{−1}=0 decomposes the matrix into blocks with entries b^β on the assigned support, |β|≤u. Every such block has independent columns. Indeed, after the affine unimodular change of exponent coordinates these columns are indexed by a subset of the integer points α≥0, Σα_i≤u. Evaluation on the full simplex of the basis ∏_i binom(X_i,γ_i), |γ|≤u, is triangular with diagonal one when ordered by total degree. Affine substitution preserves polynomials of degree at most u. Thus a maximal minor survives in the limit, proving full column rank before the specialization as well. This reasoning only needs one point per chamber; the symbolic choice proves existence over any infinite characteristic-zero base field.

**Count.** Since k≥ma, inclusion–exclusion gives the number of chambers in P_i as

    m! vol(P_i)/u^m = Σ_{l=0}^{i−1} (−1)^l binom(i−1,l) (k−(l+1)a)^m.

Summing for i=1,…,m gives Σ_{j=1}^m(−1)^{j−1}binom(m,j)(k−ja)^m=k^m−m!a^m, by the m-th finite difference of a monic polynomial. The successively chosen groups span I_t by the filtration. Any excess columns can be set to zero in the specialization. This proves (3).

## 4. Uniform thresholds

Let ρ=r^{1/m}, δ=m!/m^m. A sufficient explicit bound is

    U=⌈4m(m+3)/δ⌉,
    ρ≥max{2(U+m), 2m((m+2)/3)^{m−1}, 16m(m+1), 16m/δ}.             (4)

If r≥f(d), degree d is already filled. Otherwise write T=d+u₀ for the first t with r f(t−d)≥f(t). We have 1≤u₀<d: at t=2d−1 the ratio f(2d−1)/f(d−1) is at most 2^m. Hence before and at T the signed coefficient of the asserted series is simply f(t)−r f(t−d). It suffices to prove maximal rank at t=T−1,T since injectivity descends by multiplication and surjectivity ascends. Set u=t−d at either test.

For 1≤u<U, we have ρ≥(T+m)/(u₀+m) by the defining product ratio at T. Thus

    (t+m−1)/(u+2) ≤ ρ (u+m+1)/(u+2) ≤ ρ (m+2)/3.

By (4), f(u)≤(U+m)^m≤ρ^m/2^m and the bound on M in (1) is at most ρ^m/2. Apply §1.

For u≥U we have k≥ρ/2: at t=T−1, f(t)/f(u)>r gives t/u>ρ, and at T use (T−1)/(u−1)>ρ and u≥2. Also a≥(k−m−1)/m since t/u>k−1. In particular a≥2. On the one hand

    (k^m−m!a^m)/k^m ≤ 1−δ(1−(m+1)/k)^m ≤ 1−7δ/8.

On the other, the numerator factors in f(T) are at least t, and the geometric mean of the m factors in f(u₀) after removing the factorial is at most u+(m+3)/2. Thus

    r/k^m ≥ [(1−1/k)u/(u+(m+3)/2)]^m
           ≥ 1−m/k−m(m+3)/(2u) ≥ 1−δ/4.

This proves (3), completing the uniform argument.

### Smaller numerical threshold for n=5

Take m=4 and ρ≥128. For 1≤u≤31, f(u)+M≤binom(35,4)+32ρ³<ρ⁴. For 32≤u≤269 use (u+5)/(u+2)≤37/34, hence f(u)+M≤binom(273,4)+6ρ³<ρ⁴. For u≥270 we have k≥128, using at t=T the stronger T/u>(1−1/u)ρ+1/u>127. The two estimates for (3) follow from the exact rational comparison

    [(127/128)·(540/547)]⁴ > 1−(3/32)(123/128)⁴.

Thus every r≥128⁴ works, with no upper or lower restriction on d beyond positivity.

## Reviewed companion from the December campaign

# K1216: PASS; existing-entry support only  Source: pinned campaign 3354ebe, froberg/froberg-point-incidence.md. Target: K1217.  ## Scope Full Fröberg series in characteristic zero for fixed n−1 CI plus arbitrarily many appended generators if squared largest deficit ≤ CI length; improved mixed criterion.  ## Proof audit Uniform position via Kadets generic sectional symmetric group. Double incidence stratifies nonzero g_j zero coordinates: loss in multiplication rank bounded by number zero, cancelling stratum codimension. Other summands each obey one independent condition in own parameter block. Kernel dimension calculation handles right and left. Below terminal degree use deficit-square criterion; above full evaluation coordinate dimension, support construction gives maximal rank. At first zero independent pair Koszul relations, no triple. Mixed refinement support private points.  ## Literature audit Kadets 1809.07293 Prop1.1 prior; exact no-bound-on-number extension of K1217, not separate result. aiXiv Fröberg list and recent 2605.03872 unrelated scoped cases.  Targeted current solved-conjectures, AI catalogue, primary source searches did not locate an exact equivalent; independent audit not external refereeing. See [froberg-point-incidence](supporting/froberg-point-incidence.md).
