# Fröberg CI amplification: successful A certificate (modulus 1201)

This replaces the insufficient modulus-1801 attempt in the preliminary grade-1801 attempt for the target A of froberg-ci.md. All ranks are over F₂. At (d,e,t)=(42,21,109), G_i=x_i^21 for i=1,…,4, put I=(G_1,…,G_4). We certify surjectivity of S_67⁷→I_109 by multiplication by a tuple F+λU over F₂(λ). The target has dimension binom(113,4)−21⁴=6244259, and the domain dimension is 7 binom(71,4)=6801445. This is enough over characteristic zero: all entries are integer polynomials and the target dimension stays the same for every complete intersection of four degree-21 forms, so a nonzero minor in this specialization proves the generic surjectivity. Equivalently compute the rank as a map into the fixed full S_109, whose image always lies in the indicated ideal.

## Exact inputs

Use the cyclic grading modulo m=1201 with variable weights w=(1,2,310,1144,0), and seven column grades

    c=(21,42,84,505,1010,4,8) ≡ 21·(1,2,4,310,620,1144,2288) (mod 1201).

Generate the base tuple F with shift h=0, and separately the perturbation tuple U with h=459. In **each** generation start with s=63841. Iterate i=1,…,7, then all eligible monomials of degree 42 in I with weight c_i+h, in ascending lexicographic order of (u₃,u₄,u₂). Explicitly:

    for u₃=0,…,42:
      for u₄=0,…,42−u₃:
        for u₂=0,…,42−u₃−u₄:
          u₁ = (c_i+h−310u₃−1144u₄−2u₂) mod 1201     (least nonnegative residue)
          u₅ = 42−u₁−u₂−u₃−u₄
          skip if u₅<0 or max(u₁,u₂,u₃,u₄)<21
          s = (1664525s+1013904223) mod 2³²

For F keep that monomial with coefficient 1 iff either s<3·2³⁰ or both u₅∈{0,21} and max(u₁,…,u₅)=42−u₅. For U keep it iff s≥2³¹, without any forced terms. Do not reset s at a column transition. The monomial counts per column are

    F: 43,41,33,31,32,38,35
    U: 21,17,23,23,21,18,21.

A supplementary check for F: packing x^u by u₁+128u₂+128²u₃+128³u₄, the sums of the packed exponents per column are respectively 1001864247, 802839170, 456625345, 656891028, 549638966, 859657600, 758473366.

## Base ranks and a single simultaneous off-grade lift

Let R_g index monomials in I_109 of weight g. Let C_s index pairs (i,M) with M a degree-67 monomial of weight s−c_i. Write M_s for the matrix of multiplication by F from C_s to R_s; its column (i,M) is the coefficient vector of M F_i. Write U_s for multiplication by U from C_s to R_{s+459}. All indices are modulo 1201. Ordinary binary elimination at each grade gives total base rank 6244249, with precisely the following deficient grades:

    g             375   683   684   685   991   992   993   994   995
    |R_g|−rank M_g   1     1     1     1     1     1     2     1     1

For each listed g put s=g−459. Form the two-block matrix

    N_g = [ M_s    0 ]
          [ U_s  M_g ].

The rank gains rank N_g−rank M_s−rank M_g in the same order are

                     1     1     1     1     1     1     2     1     1.

One needs only these nine off-grade blocks. The verification uses exact binary row reduction (see froberg-ci-a1201-replay.md), with no random rank compression.

Indeed the gain is exactly the rank of ker M_s→coker M_g induced by U_s, by eliminating the diagonal pivot blocks. For the single tuple U these induced maps are a direct sum over grades, since g↦g−459 is a permutation. In particular the total first variation rank is 10, the full deficiency. Choosing columns spanning the image of the base matrix and adding the λ-divided outputs of appropriate base kernel vectors gives a full-rank constant term. Thus F+λU fills I_109 over the rational function field, proving A generically. This does not require evaluation at λ=1 or any other element of F₂.
