# Paired additive widths: bounded interpolation with any number of overlaps

Research note, 16 December 2026, accompanying [the shared-axis example](riesz-shared-axis.md). This note concerns only the positive Riesz-basis construction; the geometry and possible tiling obstructions are separate. The triangular and small-frequency-perturbation ideas adapt the single-segment argument of Debernardi–Lev, https://arxiv.org/pdf/1907.04561 §§3–5. Fourier analysis uses exp(−2πi·), synthesis the positive sign. All functions below are zero extended outside their domains. A real-frequency set is a Riesz basis set exactly when its Fourier analysis is a bounded isomorphism to the square-summable sequences, by taking adjoints.

## 1. Paired data and frequencies

Write C=[−1/2,1/2)^p. Let bounded measurable X⊂R^p have exactly two representatives modulo Z^p a.e., say x_j(s)=s+h_j(s) for j=0,1, s∈C, with integer vectors h_j. Suppose for a fixed θ∈R^p
    exp(−2πi θ·(h₁(s)−h₀(s)))=−1             a.e.
Assume bounded measurable heights w(x)≥0 satisfy a=w(x₀), b=w(x₁), a+b=c>0 constant. Let Q⊂R^q×R_t have fibres [ℓ(y),r(y)] over a bounded set D⊂R^q, with measurable bounded endpoints, ℓ≤r. Assume exponential Riesz bases Γ_D for D and Σ_Q for Q. Put
    K={(x,y,t): x∈X, y∈D, ℓ(y)−w(x)≤t≤r(y)+w(x)}.
Measurable labels of row representatives suffice throughout, since X is bounded and there are only finitely many possible integer offsets.

Move each (η,λ)∈Σ_Q vertically by at most δ so the new last coordinate has distance at least δ from (1/(2c))Z, with 0<δ<1/(4c) sufficiently small. Denote the new basis by Σ'. Then the following disjoint union is a Riesz basis set for K:
    Λ₀={(m+ε_n θ,γ,n/(2c)):m∈Z^p, γ∈Γ_D, n∈Z, ε_n=n mod 2},
    Λ₁={(m+ε θ,η,λ):m∈Z^p, ε=0,1, (η,λ)∈Σ'}.
The two horizontal cosets in Λ₁ are disjoint since θ is nonintegral. The power of the vertical grid in Λ₀ and the pairing determinant below use the *same* c.

For the perturbation, if T is synthesis of Σ_Q and |t|≤R on Q, expand the extra phases for finitely supported coefficients. The k-th nonconstant term is (2πi t)^k/k! times T applied to the coefficients multiplied by the k-th powers of their frequency shifts. Thus
    ‖T'−T‖ ≤ ‖T‖(exp(2πRδ)−1).
Taking this below 1/‖T^{−1}‖ gives a bounded isomorphism and rules out collisions. A Riesz basis on a bounded domain is separated by applying the lower synthesis bound to coefficients 1,−1 and the Lipschitz phase estimate. Hence Λ₁ is separated and Bessel on K: majorize the indicator of K by a nonnegative smooth compactly supported function. Its Fourier transform decays faster than any polynomial; the sums of the absolute Gram entries per row are uniformly bounded by separation and packing, giving bounded synthesis and analysis.

## 2. Folding and the base grid

At fixed s,y write f_j(t)=f(x_j(s),y,t), I₀=[ℓ−a,r+a], I₁=[ℓ−b,r+b]. Define
    Pf(s,y,u)=Σ_{i∈Z} f_{i mod 2}(u−ic),       0≤u<2c.
For each s,y the intervals I_{i mod 2}+ic have nondecreasing left endpoints and nondecreasing right endpoints: increments alternate 2a and 2b. Consecutive intervals meet, with their intersections
    (even 2k, odd 2k+1): [ℓ,r]+a+2kc,
    (odd 2k−1, even 2k): [ℓ,r]−a+2kc.
Hence every u is covered, and the occupied indices form a nonempty contiguous run with uniformly bounded cardinality M, since the endpoints are bounded. No assumption of only double overlaps is used. Endpoints may be ignored by Fubini. Integrating the sum of squared slot values over s,y,u gives exactly ‖f‖², by translations of u for each fixed parity. In particular P is bounded by √M. It has a bounded right inverse R₀ obtained by assigning a value g(s,y,u) divided by the number of occupied slots to each of those slots. This is a genuine measurable function on K because for each physical row point (s,j,t) its index i of parity j with u=t+ic∈[0,2c) is unique.

Analysis at Λ₀ is exactly the following composition after P: take Fourier series on [0,2c), in mode n multiply by exp(−2πi ε_n θ·x₀(s)), then take Fourier series on C in m and analysis on D at γ. Indeed translation by ic produces (−1)^{in}, the same sign as the horizontal phase ratio of the two rows, and m·x_j=m·s modulo integers. Each operation is an isomorphism, with the Fourier normalization factor √(2c) common to all n. Call the resulting analysis on the folded space A₀. The first block on K is A₀P.

## 3. The kernel is two copies of Q

Take h₊,h₋ in L²(C×Q), and set
    f₀(t)= h₊(s,y,t−a)+h₋(s,y,t+a),
    f₁(t)=−h₊(s,y,t+b)−h₋(s,y,t−b).                         (1)
Both translated copies in row j lie in I_j by w(x_j)≥0. At an overlap of indices 2k,2k+1 write u=v+a+2kc, v∈[ℓ,r]. The physical row coordinates are v+a and v−b, hence the two appearances of h₊(s,y,v) cancel in P. For indices 2k−1,2k write u=v−a+2kc: the even and odd coordinates are v−a and v+b, and h₋ cancels. These are precisely the adjacent edges in the contiguous run, with signs oriented from even to odd. Each h₊ or h₋ coordinate occurs on exactly one such edge per period because the appropriate translate of v into [0,2c) is unique.

For a run of length N≤M, the signed incidence map from its N−1 edges to the N vertices is a bijection onto the zero-sum subspace. To recover any edge, sum the vertex entries to one side of the edge and correct the orientation. The direct norm is at most 2 and the inverse norm at most M by Cauchy–Schwarz, including the empty edge space for N=1. The integral of squared edge coordinates is precisely ‖h₊‖²+‖h₋‖² by the preceding changes of variable. Consequently (1) gives a bounded isomorphism J:L²(C×Q)²→ker P with bounded inverse. This also covers zero individual heights and arbitrarily many bounded overlaps.

## 4. Extra interpolation and triangular inversion

For each (η,λ)∈Σ' and fixed s, first analyze h₊,h₋ in y,t at (η,λ). Write their two coefficients as a column vector H. The row coefficients of f=Jh are then
    M(s,λ)H,    M = [ exp(−2πiλa)    exp( 2πiλa) ]
                     [−exp( 2πiλb)   −exp(−2πiλb) ].
This is (1) by ordinary translation of a zero-extended integral. The determinant is 2i sin(2πcλ), whose absolute value is at least 2 sin(2πcδ)>0. Matrix entries and inverses are therefore uniformly bounded. For ε=0,1 the two horizontal cosets take the sum and difference of the resulting rows, times exp(−2πi ε θ·x₀(s)), then perform Fourier series on C in m. These are all bounded isomorphisms on their respective L² and sequence spaces, by the Riesz property of Σ' on Q, the uniform multiplier estimates, the two-by-two Walsh matrix and Parseval. This proves that extra analysis A₁ at Λ₁ restricts via J to an isomorphism A₁J onto all extra sequences, not just injective sampling.

Every f has a unique bounded-coordinate decomposition f=R₀g+Jh. In these coordinates the complete analysis is
    (g,h) ↦ (A₀g, A₁R₀g + A₁Jh).
Both diagonal blocks are bounded isomorphisms; the off-diagonal is bounded by the Bessel estimate. This proves the claim. Equivalently this is interpolation and unique sampling, with bounded inverse, on the Fourier image of L²(K).

## 5. Checkerboard normalization

For X=P₃={x: |x_i|+|x_j|≤1, i≠j} one may take x₀=s, x₁=s−sgn(s_i)e_i where |s_i|=‖s‖∞ is the unique maximum, and θ=(1/2,1/2,1/2). Indeed any other lift would require moving one coordinate by one towards the opposite sign (two moves give two absolute coordinates >1/2), and the pair inequalities then say that the moved coordinate was largest. Ties and boundary exceptions have measure zero. For w(x)=1−‖x‖∞ one gets a=1−‖s‖∞, b=‖s‖∞ and c=1. Thus the shared-axis example fits (1) with the specified vertically scaled Q; the body D is its y-projection. No lattice-tiling or geometric novelty claim for that example is needed in this interpolation proof.
