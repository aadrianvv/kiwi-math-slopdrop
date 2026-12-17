# Unordered-point deformation and a coarse staircase

Independent threshold improvement, using the incidence estimate and the chamber mechanism in froberg-uniform-r.md §§1,3. The finite-scheme differentiation is adapted from [Vojdanovski §4](https://hexagonmath.org/pdf/2612.00504v3). No numerical rank checks.

**Theorem.** In five variables over characteristic zero the Fröberg series holds for every r≥16⁴=65,536 general forms of any one positive degree d. In fact, in any number n=m+1≥3 of variables, for fixed t=d+u with integer d≥1,u≥1, put

    p=u+1,       k=⌊t/p⌋+1,       a=k−m−1,
    C(m,k)=Σ_{i=1}^m binom(a+i−2,i−1) Σ_{j=0}^{i−1} (−1)^j binom(i−1,j)(m+1−j)^m.

Write f(v)=binom(v+m,m). If k≥m+2 then the multiplication S_u^r→S_t by r general degree-d forms has maximal rank whenever

    r≥C(m,k)   OR   f(t)≥C(m,k) f(u).                                  (1)

We first give a general criterion using monomial staircases, rather than requiring a complete intersection.

## 1. Finite lower sets, specialization and the unordered field

Let Λ⊂ℕ^m be a finite nonempty lower set, N=|Λ|. Its monomial ideal I⊂S=K[x₁,…,x_{m+1}] consists of the monomials whose first m exponents do not lie in Λ. Suppose

    {α: |α|≤u} ⊂ Λ ⊂ {α: |α|≤d}.

Thus S_u has dimension ≤N and I_d,I_t have codimensions N. If there are r forms in I_d with multiplication image W⊂I_t such that

    b=codim_{I_t} W ≤ max(0,h),     h=f(t)−r f(u),                       (2)

then the freely generic multiplication has maximal rank.

**From a monomial ideal to distinct points.** For each α put
       
    B_α=∏_{i=1}^m ∏_{0≤j<α_i}(x_i−ε j x_{m+1}).

At the N points (εβ₁,…,εβ_m,1) for β∈Λ, the B_α with α∉Λ vanish: α is not dominated by β. For α∈Λ their evaluation matrix, ordered by total degree, is triangular with diagonal ε^{|α|}∏α_i!. Homogenize any lower degree to the requested degree by multiplying by powers of x_{m+1}. For ε≠0 this proves evaluation onto at d,t and injection at u. This is also a flat specialization: in every degree j the B_α x_{m+1}^{j−|α|} for |α|≤j form a unitriangular basis over K[ε] by expansion in the first m variables. Those for α∉Λ span the degree-j piece of the ideal they generate, by x_i B_α=B_{α+e_i}+ε α_i x_{m+1}B_α (i≤m) and the lower-set property. Thus the quotient is free in every degree, with precisely the remaining basis, and at ε=0 gives I. Replace every monomial in the chosen r forms by its B_α lift: old nonzero minors survive for generic ε. On the open space of ordered distinct points with these evaluation ranks, degree-d forms through them comprise a vector bundle, so the bound passes to the generic points and independent generic forms through them.

**Descent.** Take mN independent affine coordinates z_{il} of N labeled points over K. Write L=K(z_{il}), K₀=L^{S_N} and D=L^{S_{N−1}} for the stabilizer of point one. By finite-group Galois theory D/K₀ is a field extension of degree N. Evaluation at the first point maps (S_j)_{K₀} to D; after extending scalars to L its N components are exactly evaluation at the N ordered points, by the N embeddings of D into L. Therefore it is injective at u and onto at d,t. Its degree-d kernel has a K₀-basis becoming a basis of the forms through the ordered points over L. Take independent transcendental coefficients in this basis for our r rows. The rank bound (2) holds after that extension because it holds for generic ordered points and generic rows, and so it holds before extending by L. The purely transcendental coefficient extension keeps D a field after scalar extension.

**Freeing the forms.** The old cokernel has dimension N+b and projects onto D. The old kernel evaluates injectively to a subspace V⊂D^r of dimension N+b−h. Perturb by arbitrary independent degree-d forms. Projected to D, the first variation on V is an independent general row of D-coefficients since evaluation at d is onto. It has maximal rank: for a nonzero kernel vector over the rational perturbation field, differentiation in every coefficient direction forces all D-multiples of each coordinate into the image, hence surjectivity. If h>0 then b≤h makes the projected variation injective, so the full variation is injective. If h≤0 then b=0 makes the old cokernel exactly D and gives surjectivity of the variation. In both cases the elementary first variation rank lemma proves maximal rank of the free generic map.

**Fractional column selection.** If M columns through I span I_t then r≥M suffices. For r<M there are r of the columns whose multiplied spaces have joint dimension at least (r/M)dim I_t: at each step add the column with largest gain, which is at least the remaining dimension divided by the number of remaining columns. Hence b≤(1−r/M)(f(t)−N)≤h whenever M f(u)≤f(t). It suffices to produce one spanning family of size ≤C(m,k).

## 2. The staircase and the jet count

Take I=(x₁^p,…,x_m^p)^a with a=k−m−1≥1. Its lower set is Σ_i⌊α_i/p⌋≤a−1. This contains every exponent of degree ≤u=p−1. Its largest total degree is

    (a−1)p+m(p−1)=(k−2)p−m ≤ d,

since t≥(k−1)p and u=p−1. So §1 applies.

Filter I by its generators x^{pβ} with |β|=a in decreasing lexicographic order. For such β write i=max{j:β_j>0}. The colon of the earlier ideal by this generator is (x₁^p,…,x_{i−1}^p): replacing one unit of β_i by any earlier unit gives those factors, and conversely the first coordinate where an earlier exponent vector is larger must be <i. There are binom(a+i−2,i−1) generators with that i.

For each such generator it therefore suffices to span in degree t−ap the quotient by that colon ideal, using L^{d−ap} S_u for a family of linear forms L and multiplying the resulting forms by x^{pβ}. Here d−ap≥0. Under apolarity the dual support is

    b∈ℤ_{≥0}^m,  Σ b_j≤t−ap,  b_j<p (j<i),

with last coordinate implicit. Its ambient closed region has Σ b_j≤(k−a)p and b_j≤p for j<i, and all the indicated upper inequalities are **strict** on the support since t<kp. Use the chamber partition of froberg-uniform-r.md §3 in cumulative sum coordinates z_j=b₁+⋯+b_j, with z₀=0, walls z_j−z_l=hp, side p. All facets of the region lie on these walls.

Here a refinement permits p=u+1 rather than u. Choose a small rational translation z↦z+εw with 0<w₁<⋯<w_m. Every support exponent moves into the open region and off the walls, while remaining in a chamber whose closure contains the original exponent. Indeed nonnegative coordinate differences become positive, upper bounds have strict slack, and all integral wall distances that are nonzero keep their sign for sufficiently small ε. For each closed chamber, write its m+1 barycentric coordinates scaled to sum p: the ordered remainders after subtracting integer multiples of p, their consecutive differences, and the final complement in p. These are integer-valued on integral points. The derivatives of these coordinates in the direction w sum to zero and are not all zero; at least one is negative. Consequently for each chamber at least one **fixed** barycentric coordinate is ≥1 on every original exponent assigned to it, since that coordinate decreases under the translation and must remain positive. Subtracting this unit identifies that set with a subset of an integral affine unimodular simplex of side p−1=u.

For clarity, this cell allocation gives actual spanning, not a volume heuristic. The piecewise-linear convex function Σ|z_j−z_l−hp|, summed over j>l and |h|≤k, has a distinct affine maximizer for each open chamber. Compose the chamber functions with the translation and the cumulative coordinate map and clear denominators, obtaining affine weights A_c(b)=w_c·b+v_c uniquely maximized at c for its assigned exponents. For each chamber take a point (λ^{w_{c,1}},…,λ^{w_{c,m}},1). Apolar duality identifies orthogonality to L^{d−ap}S_u with vanishing through order u at that point. The affine Euler-jet rows with |γ|≤u have entries b^γ λ^{w_c·b}. Scale the rows for c by λ^{v_c} and columns by λ^{−max_c A_c(b)}, then set λ^{-1}=0. The remaining blocks have entries b^γ on assigned exponents, with full column rank by polynomial interpolation on the unit-lattice simplex of side u: the binomial polynomials ∏ binom(X_j,γ_j) give a triangular matrix with diagonal one, and affine substitution preserves degree ≤u. Thus full column rank holds generically.

Each chamber has volume p^m/m!. By inclusion–exclusion, for a generator with maximal support index i the number required is

    Σ_{j=0}^{i−1}(−1)^j binom(i−1,j) (k−a−j)^m.

Multiplying by the number of generators of each type gives exactly C(m,k). This proves (1).

## 3. Numerical bound for five variables

Set m=4 and ρ=r^{1/4}≥16. If r≥f(d), spanning holds from d on. Otherwise let T=d+u₀ be the first degree with r f(u₀)≥f(T). As before 1≤u₀<d, by the ratio in degree 2d−1. It suffices to prove maximal rank at t=T−1,T, writing u=t−d.

If 1≤u≤29 use the incidence criterion of froberg-uniform-r.md §1, whose proof gives maximal rank when r≥f(u)+M and

    M≤4(t+3)^3/[(u+2)(u+3)(u+4)].

Since (T+1)^4≤24f(T)≤24r f(u₀)≤r(u₀+5/2)^4, we have t+3≤ρ(u+29/8) using ρ≥16. For 1≤u≤7 the last estimate gives M≤8ρ³ and f(u)≤330. For 8≤u≤29 it gives M≤5ρ³ (use the first two ratios at u=8 and the third ≤1), and f(u)≤40920<11ρ³. Hence r≥f(u)+M. The case u=0 is ordinary linear algebra.

If u≥30 then k≥16. Indeed t/u>ρ at T−1 by the dimension ratio, and at T we have t>(u−1)ρ+1. Both give t/(u+1)>15. Now

    C(4,k)=14k³−71k²+154k−120 ≤ [62(k−1)/65]^4 ≤ f(t)/f(u).

For the first inequality substitute k=x+16, multiply the difference by 65⁴ and observe all coefficients are positive. For the second use t≥(k−1)(u+1) and (u+1)/(u+5/2)≥62/65. Thus (1) applies. Maximal rank in these two adjacent degrees, below the first Koszul degree 2d, proves the claimed Hilbert series.

## 4. A general bound with singly exponential growth in m log m

For every m≥2, every common degree d, and r≥[8m(m+1)]^m the same full Hilbert-series result holds in n=m+1 variables. This general estimate is independent of the smaller numerical cutoff of §3.

First,

    C(m,k)≤(k+m+1)^m−k^m.

Indeed the order-(i−1) backward difference of x^m at x=m+1 is at most its derivative of order i−1 there, by the iterated integral formula over the unit cube. Also binom(a+i−2,i−1)≤k^{i−1}/(i−1)!. The binomial theorem gives the bound.

Put ρ=r^{1/m}≥8m(m+1). As in §3 assume r<f(d) and test t=T−1,T, u=t−d≥1. We have t/u≥ρ/2: for T−1 this follows from f(t)/f(u)>r, and for T with u≥2 use t>(u−1)ρ+1. In case T has u=1, r<f(t−1)≤t^m. In both degrees f(t)≤r f(u+1).

If u<m(m+1), then f(u)≤(u+1)^m≤r/8^m. For the incidence threshold in froberg-uniform-r.md §1,

    M/r = [f(t)−f(t−u)]/[r(f(u)−1)]
        ≤ [mu/(t+m)] f(u+1)/(f(u)−1)
        ≤ (m+1)(m+2)/ρ ≤ 1/4.

Here the numerator difference is at most u binom(t+m−1,m−1), and the ratio f(u+1)/(f(u)−1) is decreasing for u≥1, so its value at 1 suffices. Thus the incidence criterion applies.

If u≥m(m+1), then k≥ρ/2 since at T one has t/(u+1)>ρ(u−1)/(u+1)≥ρ/2, and T−1 is easier. In particular k≥m+2 and

    C(m,k)/k^m≤exp(m(m+1)/k)−1≤exp(1/4)−1<1/3.
    f(t)/(k^m f(u)) ≥ [(1−1/k)(u+1)/(u+(m+1)/2)]^m
                    ≥ 1−m/k−m(m−1)/(2u)>1/3.

Now (1) applies, completing both degree tests.
