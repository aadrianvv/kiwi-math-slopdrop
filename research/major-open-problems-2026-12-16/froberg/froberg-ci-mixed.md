# Five variables, seven forms: a near-diagonal open cone of mixed degrees

This is an extension of the eventual equal-degree theorem of froberg-ci-eventual.md, using the same three rank fixtures. Let d₁,…,d₇ be positive integers and
     
    m=min_i d_i ≥ 2·10⁹,       M=max_i d_i ≤ (1+10⁻⁵)m.
    
Then the Hilbert series for seven generic forms of these degrees over a characteristic-zero field in five variables is the truncation before the first nonpositive coefficient of ∏(1−z^{d_i})/(1−z)⁵. In particular the region is not limited to equal degrees. The cutoff and ratio are sufficient only.

## The critical interval

Let f(j)=binom(j+4,4) for j≥0 and 0 otherwise. For integral t≤2.70m the signed coefficient is

    H_t=f(t)−Σ_i f(t−d_i)+Σ_{i<j}f(t−d_i−d_j).

This increases weakly under each unit increase of any d_i≥m. Indeed the change is

    b(u)−Σ_{j≠i} b(u−d_j),   b(u)=binom(u+3,3) for u≥0, 0 otherwise;   u=t−d_i.

For u<m this is immediate. If u≥m then u≤1.70m, and each factor (u+k)/(u−m+k) for k=1,2,3 exceeds 2 since u+3<2m. Thus b(u)>8b(u−m)≥Σ_{j≠i}b(u−d_j).

Write T_h for the first nonpositive coefficient in the equal degree h problem, and T for the mixed problem. The proof in froberg-ci-eventual.md gives

    2.690675h−2.5 < T_h ≤ 2.6907h−1.5        (h≥2·10⁹),

using the slightly sharper lower endpoint: P(2.690675)=18524178043923/512000000000000000>0, Q(2.690675)<0, with the same derivative/convexity argument. Since T_M<2.70m, the monotonicity above gives T_m≤T≤T_M. It follows that

    2.690675m−2.5 < T ≤ 2.6907 M−1.5.

## The CI criterion for mixed degrees

Set D=50232⌊m/50232⌋, e=D/2, r=m−D, r_i=d_i−D, τ=4e−5. In the notation of froberg-ci.md use B with column i of degree d_i−e and F_i=Σ_a B_ai G_a. Test A is surjectivity of ⊕S_{t−d_i}→I_t. Test B requires the kernel on ⊕I_{t−d_i} to equal the Koszul image of ⊕_{i<j}S_{t−d_i−d_j}. Test C is injectivity of

    B: ⊕_i Q_{τ−d_i} → Q_{τ−e}⁴.

The field criterion is unchanged: on the field of the generic complete intersection, evaluate relations modulo the Koszul image to get U⊂ker B, and take the tangent y↦Σ_i u_i y_i with u_i independently generic in C_{d_i}. Differentiation against a nonzero annihilator β of the image gives β y_i∈C_{τ−d_i} separately, whence C forces βy=0 exactly as in the equal-degree proof.

The verified fixtures give the original A, B and C thresholds at the common starting degree D. Raising the columns one at a time gives, as before,

    A: t≥113D/42−4+Σ_i r_i,           B: t≤70D/26−1.

Indeed the auxiliary four-variable six-form multiplication remains onto from 21D/8−3+6(M−D)≤113D/42−4 and injective through 14D/8−1. This uses only 2M−1≤21D/8−3 for the three-variable restriction in the surjectivity lifting, and t−deg F_i≤70D/26−1−D for the skew-coefficient divisibility in B. All inequalities follow by M≤1.00001m, D≥m−50231 and m≥2·10⁹. For C, multiply column i by a regular form of degree r_i: a kernel vector would multiply into an old kernel vector in common degree τ−D=D−5≤D−1. Thus C holds at the indicated mixed sources.

Now Σ_i r_i≤7r+6·10⁻⁵m, as one d_i equals m. Both critical degrees T−1,T belong to the required intervals, since

    (2.690675−113/42−6·10⁻⁵)m + 0.5 ≥ (7−113/42)r,
    (70/26−2.6907·1.00001)m + 0.5 ≥ (70/26)r.

The left minus right margins exceed 61000 and 3000000 respectively at the worst allowed m,r. For the pair-boundary injection, take the seven cycle-test monomials scaled by ⌊m/2⌋ and pad each independently by x₅^{d_i−2⌊m/2⌋}. The minimum degree of a cycle lcm remains at least 6⌊m/2⌋>T. Thus the same two critical alternatives and descent using boundary injectivity prove the asserted Hilbert series.
