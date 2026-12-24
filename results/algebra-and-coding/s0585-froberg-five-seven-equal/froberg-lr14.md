# Lefschetz-residue amplification at d₀=14, e₀=7

Research draft, 16 December 2026. The conditioned A,B,C tests and their implication are as in froberg-ci-12.md §1. This is an independent amplification improvement, **not** a proof of all degrees. The +3 and +2 whole-degree raises, and any cutoff using them, are not assumed or claimed in this note.

For every q≥1, with D=14q and e=7q, in characteristic zero:
* A holds at every total degree t≥37q−5/2;
* B holds at every total degree t≤(77q−5)/2;
* C holds at every source degree s≤14q−5 (in particular s=4e−5−D).

All degree thresholds are inequalities for integer degrees. The key is a perturbation using a high power of the sum of all variables instead of a single balanced monomial, together with two different shifts ordered by an auxiliary parameter.

## 1. Exact checks at the small scale

For A and B let I₀=(x₁⁷,…,x₄⁷) in five variables, F a row of seven degree-14 forms in I₀. Write P_j for multiplication at total degree j on ordinary polynomial inputs in A, on I₀-valued inputs in B. For j>k also take a row V of seven degree 14−(j−k) forms in I₀. In the paired tests use the matrix
    [ P_j    0  ]
    [ V     P_k ].
The output spaces are (I₀)_j and (I₀)_k. All ranks below are certified by the binary replay in froberg-lr14-replay.md. Different fixtures may use different generic specializations.

    Test       (j,k)     rank       columns
    A          35,34     151264     162932    full row rank
    A          36,33     152633     166635    full row rank
    B          37,35     155953     177898    difference 21945
    B          38,34     158907     184338    difference 25431
    B single   36         77483      87878    difference 10395

The A checks mean P_j is onto and V:ker P_j→coker P_k is onto. Thus P_j is onto at all j≥35 by upward persistence since I₀ is generated in degree 7.

For B the single difference is 21·binom(12,4); each paired difference is 21·(binom(j−24,4)+binom(k−24,4)). These are exactly the dimensions of the expected Koszul images. The pair boundary is generically injective through degree 38 (and indeed 41): take the seven quadratic monomials of froberg-ci-12.md §2 to the seventh powers; the cycle bound is 6·7=42. For any V, on old Koszul boundaries V∂₂^F w=−F∂₂^V w, and the latter coefficients belong to I₀. Thus the paired kernel always contains the old lower boundaries plus lifts of the old upper boundaries. The binary rank lower bounds imply equality in characteristic zero for general F,V in I₀. It follows that V induces an injection on ker P_j modulo old boundaries into coker P_k. The single check gives B at j=36 and downward persistence by the x_i b=∂₂ w_i argument of froberg-ci-12.md §2. These are open rank conditions, hence the different checks can be imposed simultaneously on a common general F and separately chosen perturbations.

For C use Q₀=S/(x_i⁷−x₅⁷:1≤i≤4), and a general 4×7 matrix B₀ of degree 7, with M_j the matrix multiplication at source degree j. The replay verifies M₁₂ injective (rank 9212), and
    [ M₁₃    0  ]
    [ U     M₁₁ ]
injective (rank 18375) for a 4×7 matrix U of degree 5. Hence U:ker M₁₃→coker M₁₁ is injective. Since x₅ is regular on Q₀, M_j is injective at every j≤12. The quotient monomial basis works integrally, so these checks also transfer to characteristic zero.

## 2. Residue maps

Substitute x_i↦x_i^q and put L=x₁+⋯+x₅. The polynomial ring is free over the substituted ring with basis x^a, 0≤a_i<q. This applies to the scaled ideals, quotients and Koszul maps by flatness. Write R=k[x₁,…,x₅]/(x_i^q:1≤i≤5), of socle degree 5q−5. At fixed physical total degree t in A or B the old degree-j copies have residue space R_{t−jq}; in C use source degree s instead of t. Only residue degrees between 0 and 5q−5 occur.

A perturbation by L^{h q}V(x^q), with V of degree lower by h at the old scale, maps old degree j to old degree k=j−h+c where c≥0 is the total carry upon reducing the residue exponents modulo q. For k=j−h there is no carry and the induced map on kernel and cokernel coordinates is the old V map tensored with
    ×L^{h q}: R_{t−jq} → R_{t−kq}.
This assertion follows directly by discarding monomials whose exponent sum in some coordinate is ≥q; precisely those terms create positive carry. In C reducing the old polynomial coefficients in Q₀ does not change their residue or old degree. By Stanley–Watanabe strong Lefschetz, this residue map is onto when 2t≥(j+k+5)q−5 and injective when 2t≤(j+k+5)q−5. These statements include zero source or target by extending R by zero.

The two possible gaps h₁<h₂ below are combined as a first-order perturbation
    λ( L^{h₁ q}V₁(x^q) + μ L^{h₂ q}V₂(x^q) )
over the field k(μ). On the selected two-by-two kernel/cokernel block the h₁ perturbation has only its first diagonal block, since all other selected pairs require a larger drop in old degree. The h₂ perturbation contributes the second diagonal block and may contribute to the other three. If both diagonal blocks are onto, or both injective, the combined matrix has that same property over k(μ): choose invertible square minors of each diagonal retaining all needed rows or all needed columns. The lowest μ power of the combined determinant is the size of the second minor, with coefficient the product of the two chosen determinants. Equivalently divide the second row block by μ before specializing μ=0. No assumption of disjoint carry patterns is needed.

## 3. Amplification

For A at t≥37q−5/2 the minimum old target degree is at least 33 because (t−5q+5)/q≥32+5/(2q). Thus the only possible cokernel degrees are 34 and 33. Use old pairs (35,34),(36,33), gaps 1 and 3. The old sums j+k are both 69. The Lefschetz inequality is exactly 2t≥74q−5, so both tensor blocks are onto. The first variation is therefore onto the whole old cokernel, proving generic A after perturbation.

For B at t≤(77q−5)/2 the maximal old degree is at most 38. The only possible nonboundary kernels are at 37 and 38. Use pairs (37,35),(38,34), gaps 2 and 4. Both sums j+k equal 72. Thus both tensor blocks are injective modulo old boundaries. The first variation kills the old boundaries by the Koszul identity with the scaled perturbation, and is injective on the quotient by them by the two-block argument. Hence the perturbed kernel dimension is at most the old boundary rank, while the generic boundary rank cannot decrease. This proves B.

For C at source s≤14q−5 the only old kernel degree is 13. Use L^{2q}U(x^q) as the perturbation. Its projection to the old cokernel at source label 11 is injective since 2s≤28q−10≤29q−5. This proves C. The C argument does not depend on simultaneous choices for A or B, since the rank tests are open on the relevant complete-intersection parameter space.
