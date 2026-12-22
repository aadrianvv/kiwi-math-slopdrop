# The l_1 sum of two Euclidean spaces contains a+b+1 equidistant points, for all a, b

AI-generated research draft. It has not been peer reviewed.

## 0. Question, verdict, scope

**Sources (quoted).**

- K. Swanepoel, *Combinatorial distance geometry in normed spaces*, [arXiv:1702.00066](https://arxiv.org/abs/1702.00066), section 3
  (Conjecture 3 there is Petty's conjecture e(X^d) ≥ d+1): "Roman Karasev (personal communication), in the hope of finding a
  counterexample to Conjecture 3, asked whether the above conjecture holds for E^a ⊕_1 E^b, the ℓ_1-sum of two Euclidean spaces. [...]
  Aaron Lin [118] showed that e(E^a ⊕_1 E^b) ⩾ a + b + 1 for all a ⩽ b such that a ⩽ 27 or b ≡ 0, 1, a (mod a + 1) among other cases,
  with the open cases of lowest dimension being E^28 ⊕_1 E^40 and E^29 ⊕_1 E^39."
- A. Lin, *Equilateral sets in the ℓ_1 sum of Euclidean spaces*, Beitr. Algebra Geom. 61 (2020) 151–155,
  [doi:10.1007/s13366-019-00455-w](https://doi.org/10.1007/s13366-019-00455-w): "It is not known whether an equilateral set in the ℓ_1 sum
  of E^a and E^b, denoted here as E^a ⊕_1 E^b, has maximum size at least dim(E^a ⊕_1 E^b) + 1 = a + b + 1 for all pairs of a and b."

The norm is ‖(x,y)‖ = |x| + |y| with Euclidean norms, x ∈ R^a, y ∈ R^b.

**Verdict: SOLVED (affirmatively), subject to refereeing.**

> **Theorem.** For all integers a, b ≥ 1 the space E^a ⊕_1 E^b contains a+b+1 points at pairwise distance 1.

The proof is by hand except for four existence certificates (n = 12, 15, 16, 24 points), done in rigorous ball arithmetic by
`verify_blocks.py`.

**Not claimed.** Nothing is said about the maximum size of equilateral sets, about more than two summands, about other norms, or about
Petty's conjecture for general normed spaces. The earlier repository note based on random Fourier partitions (all sufficiently large
a+b, no explicit cutoff) is not used, and its cutoff was not computed: the argument here is different and uniform.

**Idea.** Lin uses clusters: regular simplices in y, with one x-value per cluster. Clusters of two consecutive sizes c, c+1 are forced,
and they fit badly because their y-radii differ. We replace (almost) all clusters of size c+1 by other blocks that use the same
dimensions but have *exactly* the y-radius of the clusters of size c. Blocks with equal y-radius fit together perfectly in any number.

## 1. Notation and blocks

For c ≥ 1 put h_c = √(1 − 1/c). A regular simplex with c vertices and side 1 has circumradius h_c/√2.

A **block** of type (A,B) and y-radius s is a set of A+B points (x_i, y_i) ∈ R^{A−1} × R^B, at pairwise l_1-sum distance 1, such that
all x_i lie on one sphere (radius r ≥ 0) and all y_i lie on one sphere of radius s; we translate so that both centres are 0. Note
A + B = (A−1) + B + 1, so a block of type (a+1, b) is what the Theorem asks for. We call the block **c-good** if

  s = h_c/√2 and r ≤ (1 − h_c)/√2.

*Example.* A **c-cluster**: x_i = 0 (in R^0), y_i the vertices of a regular simplex with c vertices and side 1. It is a c-good block of
type (1, c−1).

**Lemma 1 (join).** If S_1,…,S_k are c-good blocks of types (A_i,B_i), there is a c-good block of type (ΣA_i, ΣB_i).

*Proof.* Let w = 1 − h_c and let r_i be the x-radius of S_i. Put the y-parts in mutually orthogonal spaces R^{B_i}. Put the x-parts in
⊕R^{A_i−1} ⊕ R^k, sending a point (x,y) of S_i to x + ζ_i e_i, where e_1,…,e_k is the standard basis of R^k and
ζ_i = √(w²/2 − r_i²). Distances inside a block do not change. For points of different blocks i ≠ j the x-distance is
√(r_i² + ζ_i² + r_j² + ζ_j²) = w and the y-distance is √(2s²) = h_c; the sum is 1. All x-parts have norm w/√2, all y-parts have norm s.
The x-parts lie in ⊕R^{A_i−1} plus the affine hull of the ζ_i e_i, an affine space of dimension at most Σ(A_i−1) + k−1 = ΣA_i − 1.
A sphere of radius w/√2 meets this affine space in a sphere centred in it of radius at most w/√2. The number of points is
Σ(A_i+B_i). ∎

**Lemma 2 (adding a few larger clusters).** Let c ≥ 2, let S be a c-good block of type (A,B), and let β ≥ 1 with β ≤ 5 if c ≥ 3, and
β ≤ 4 if c = 2. Then E^{A+β−1} ⊕_1 E^{B+βc} contains A+B+β(c+1) equidistant points.

*Proof.* Write h = h_c, h' = h_{c+1}, w = 1−h, w' = 1−h', G = √((h²+h'²)/2), g = 1−G > 0. By Lemma 1 (with c+1 in place of c), or directly,
β clusters of size c+1 form a set T: the x-parts are the vertices of a regular simplex of side w' in R^{β−1}, of radius r' with
r'² = w'²(β−1)/(2β), and the y-parts lie in R^{βc} on a sphere of radius h'/√2. Let r ≤ w/√2 be the x-radius of S. Put S and T in orthogonal
subspaces in both factors, and shift the x-part of T by ζ in one further orthogonal direction. The dimensions are (A−1)+(β−1)+1 and B+βc.
A point of S and a point of T have y-distance √(h²/2+h'²/2) = G and x-distance √(r²+r'²+ζ²); so we need ζ² = g² − r² − r'² ≥ 0.
Since r² ≤ w²/2, this follows from

  w'²/β ≥ w² + w'² − 2g².  (1)

Expanding, w²+w'²−2g² = 4G − 2(h+h') = (h'−h)²/(G + (h+h')/2) ≤ (h'−h)²/(h+h'), because G² − ((h+h')/2)² = (h'−h)²/4 and G ≥ (h+h')/2.
Also h'²−h² = 1/(c(c+1)), so h'−h = 1/(c(c+1)(h+h')), and w' = 1−h' = 1/((c+1)(1+h')). Hence (1) holds as soon as

  β ≤ c² (h+h')³/(1+h')².

For c = 2 the right side is 4·(0.70710…+0.81649…)³/(1.81649…)² = 4.28… ≥ 4. For c ≥ 3 we have h+h' ≥ 2√(2/3), so (h+h')³ > 4.35, and
(1+h')² < 4, so the right side exceeds 9·1.08 > 5. ∎

## 2. Reduction to one block for each c

**Proposition 3 (special blocks).** For every c ≥ 2 there are integers α_0 ≤ 0 < β_0, with β_0 ≤ 6 for c ≥ 3 and β_0 = 5 for c = 2, and a c-good
block of type C = α_0 (1, c−1) + β_0 (1, c).

*Proof of the Theorem from Proposition 3.* By symmetry let a ≤ b.

*Case b = a.* Take a clusters of size 2 joined by Lemma 1 (a 2-good block of type (a, a), x-radius r ≤ (1−1/√2)/√2 < 1/2, y-radius 1/2)
and the extra point with y = 0 and x at height √(1/4 − r²) over the centre in one new x-dimension. Its distance to all others is
1/2 + 1/2. This gives 2a+1 points in dimensions (a,a). (This is Lin's Proposition 3.)

*Case b ≥ a+1.* Let c = ⌊b/(a+1)⌋+1 ≥ 2 and β = b − (c−1)(a+1) ∈ [0,a], α = a+1−β ≥ 1. Then

  (a+1, b) = α(1, c−1) + β(1, c).

Write β = lβ_0 + β' with 0 ≤ β' < β_0. Since β_0(1,c) = C + |α_0|(1,c−1),

  (a+1, b) = (α + l|α_0|)(1, c−1) + l C + β'(1, c).

Join α + l|α_0| ≥ 1 clusters of size c and l special blocks by Lemma 1 to a c-good block S. If β' = 0 we are done. Otherwise
β' ≤ β_0 − 1, which is at most 5 for c ≥ 3 and at most 4 for c = 2, and Lemma 2 applies to S and β'. The dimensions are a and b and the number of points
is a+b+1. ∎

It remains to prove Proposition 3.

## 3. Special blocks for c = 5 and c ≥ 7

**Embedding criterion.** Let x_1,…,x_n be points, at mutual distances ≤ 1, and D the matrix with D_ii = 0, D_ij = (1−|x_i−x_j|)² for i ≠ j.
By Schoenberg's criterion there are y_i ∈ R^B with |y_i−y_j|² = D_ij if and only if D is negative semidefinite on 1^⊥ (as a quadratic form) with
rank of PDP at most B, where P is the projection onto 1^⊥. If all row sums of D are equal to nσ, then the y_i lie on a sphere about
their centroid with radius² σ/2 (average |y_i−y_j|² over j).

**Configuration.** Let q ≥ 3, n = 6q, 0 ≤ θ ≤ π/6 and R > 0. For λ ∈ Z_3 and a sign ε let the position (λ,ε) be the point of the circle of radius
R in R² at angle 2πλ/3 + εθ, and place q of the x_i at each of the 6 positions. (At θ = 0 positions coincide in pairs, which is harmless.)
The distances between positions divided by R are √3 between (λ,ε) and (μ,ε), λ≠μ, and between (λ,+) and (λ−k,−), for k = 0, 1, 2:

  d_0 = 2 sin θ, d_1 = 2 sin(π/3+θ), d_2 = 2 sin(π/3−θ)   (that is, 2|sin(θ+πk/3)|).

Put y_* = (1−√3R)², y_k = (1−R d_k)², ω = e^{2πi/3}, z = y_0 + ωy_1 + ω²y_2, ψ = π/3 − 2θ ∈ [0,π/3], σ = d_0+d_1+d_2.

Elementary identities: σ = 2 sinθ + 2√3 cosθ = 4cos(ψ/2); Σd_k² = Σ(2−2cos(2θ+2πk/3)) = 6; Σω^k d_k² = −3e^{−2iθ}; and
ζ := d_0+ωd_1+ω²d_2 = 2[ sinθ − (√3/2)cosθ + (i√3/2) sinθ ], so |ζ|² = 3+4sin²θ−4√3 sinθcosθ = 5 − 4cosψ = 1+8sin²(ψ/2) ≥ 1. Therefore

  z = −2Rζ − 3R²e^{−2iθ}, |z| = R|2ζ + 3Re^{−2iθ}|, 1−y_* = 2√3R − 3R².  (2)

**Spectrum of D.** R^n is the orthogonal sum of the following D-invariant spaces (complexified where convenient).

- Vectors with sum zero over each position: D acts as −1.
- For the characters λ ↦ ω^λ and its conjugate: vectors constant on positions, f(λ,ε) = ω^{±λ}v_ε. D acts by a Hermitian 2×2 matrix
  with both diagonal entries q−1−q y_* and off-diagonal entries of modulus q|z|. Eigenvalues q−1−qy_* ± q|z|.
- The vector ε: eigenvalue q−1+2qy_* − q(y_0+y_1+y_2) = −1 + qR(2σ−4√3).
- The constants: all row sums of D equal q−1+q(2y_*+y_0+y_1+y_2).

**Choice of R.** Let H(R,θ) = |z| + 1 − y_*. The larger eigenvalue in the second item vanishes if and only if

  H(R,θ) = 1/q.  (3)

By (2), H = R( 2√3 − 3R + |2ζ+3Re^{−2iθ}| ), H(0,θ)=0, and

  R(2√3 + 2|ζ| − 6R) ≤ H.  (4)

For 0 ≤ R ≤ 1/(3q) ≤ 1/9, ∂H/∂R ≥ 2√3 − 6R + (2|ζ|−3R) − 3R ≥ 2√3+2−12R > 0, and by (4)
H(1/(3q),θ) ≥ (1/(3q))(5.46−0.67) > 1/q. So (3) has exactly one solution R = R(θ) in (0,1/(3q)), and by uniqueness, monotonicity and
compactness R(θ) is continuous in θ ∈ [0,π/6].

With this R: |z| ≥ R(2−3R) > 0, so each of the two characters ω^{±λ} contributes the eigenvalues 0 and −2q|z| < 0. For the vector ε,
qR(2σ−4√3) ≤ (8−4√3)/3 < 0.36, so its eigenvalue is negative. Hence D is negative semidefinite on 1^⊥ and PDP has rank exactly
n−1−2 = n−3. Moreover all distances |x_i−x_j| ≤ 2R < 1. So we get y_i ∈ R^{n−3}, all on a sphere whose radius s satisfies

  2s² = 1 − 1/(6q) − (σ+2√3)R/3 + 2R².  (5)

(Indeed Σ(1−y_k) + 2(1−y_*) = 2Rσ − 6R² + 4√3R − 6R², divided by 6.) This is a block of type (3, 6q−3), with x-radius R and y-radius
s = s(θ), which is continuous in θ.

**End points.** For θ = 0 the configuration is three clusters of size 2q (ζ has modulus √3, (3) reads 2(1−y_*) = 1/q), and (5) gives 2s² = 1−1/(2q).
For θ = π/6: σ = 4, ζ = e^{2πi/3}, e^{−2iθ} = −ζ, so (3) reads

  (2+2√3)R − 6R² = 1/q,  (6)

and eliminating R² from (5) gives 1 − 2s² = 1/(2q) + 2R/3. By (6), R > 1/((2+2√3)q) > 0.183/q, so 1−2s² > 0.622/q.

**Choice of q.** For odd c ≥ 5 let q = (c+1)/2 ≥ 3; for even c ≥ 8 let q = (c+2)/2 ≥ 5. Then 2q > c, so at θ = 0 we have 2s² = 1−1/(2q) > 1−1/c.
At θ = π/6 we have 1−2s² ≥ 1/c:

- c = 2q−1: 0.622/q ≥ 1/(2q−1) means 0.244q ≥ 0.622, true for q ≥ 3.
- c = 2q−2: 0.622/q ≥ 1/(2q−2) means 0.244q ≥ 1.244, true for q ≥ 6. For q = 5, c = 8: the left side of (6) at R = 0.0375 is less than
  0.1965 < 1/5, so R > 0.0375 and 1−2s² > 0.1+0.025 = 1/8.

By the intermediate value theorem there is θ with 2s² = 1−1/c exactly, i.e. s = h_c/√2.

**The bound on R.** Put w = 1−h_c. Then 1/c = 1−(1−w)² = 2w−w², and t ↦ 2t−t² increases on [0,1]. So √2R ≤ w is equivalent to 2√2R − 2R² ≤ 1/c,
and 1/c = 1−2s² is given by (5). We have to show 1/(6q) + (σ+2√3)R/3 ≥ 2√2R. By (3) and (4), 1/q ≥ R(2√3+2|ζ|−6R). So the left side is at least

  R( √3/3 + |ζ|/3 − R + σ/3 + 2√3/3 ) = R( √3 + (|ζ|+σ)/3 − R ).

With τ = sin²(ψ/2) ∈ [0,1/4], |ζ|+σ = √(1+8τ) + 4√(1−τ) is a concave function of τ, with values 5 at τ=0 and 3√3 > 5 at τ=1/4, so it is ≥ 5.
The bracket is at least 1.732+1.666−0.112 > 2.829 > 2√2. So the block is c-good.

**Type.** (3, 6q−3) = α_0(1,c−1)+β_0(1,c) with β_0 = 6q−3c and α_0 = 3−β_0: (α_0,β_0) = (0,3) for odd c and (−3,6) for even c. This proves
Proposition 3 for c = 5 and all c ≥ 7.

## 4. Special blocks for c = 3, 4, 6 and c = 2 (certified computations)

**c ∈ {3,4,6}.** Let m = 2c, n = 4c. Take the x_i at the n points of the circle of radius R at angles 2πλ/m ± θ, λ ∈ Z_m, 0 < θ < π/(2m). For a character
λ ↦ e^{2πikλ/m} of Z_m the matrix D acts by a Hermitian 2×2 matrix with diagonal entries A_k and off-diagonal entries of modulus |B_k|,

  A_k = Σ_{t=1}^{m−1} (1−2R sin(πt/m))² e^{2πikt/m}, B_k = Σ_{t=0}^{m−1} (1−2R sin(πt/m+θ))² e^{2πikt/m}.

The program certifies that there is (θ,R) with A_1+|B_1| = 0 and A_0+B_0 = 2m(1−1/c), and that at this point A_1−|B_1| < 0, A_0−B_0 < 0,
A_k±|B_k| < 0 for 2 ≤ k ≤ c, 2R < 1 and R < (1−h_c)/√2. (Characters k and −k give conjugate matrices.) So D is negative semidefinite on 1^⊥
with a kernel of dimension exactly 2 (k = ±1), its row sums are all equal to n(1−1/c), and we get a c-good block of type
(3, 4c−3) = (3−c)(1,c−1) + c(1,c). So β_0 = c ≤ 6, α_0 = 3−c ≤ 0.

**c = 2.** We use n = 15 points with x in R^4. Let χ be the Legendre symbol mod 5 (χ(±1)=1, χ(±2)=−1, χ(0)=0). In the hyperplane Σ=0 of R^5 (≅ R^4) let
u_λ = (√5/2)(e_λ − (1/5)1) and f_λ = ½Σ_t χ(t−λ)e_t, λ ∈ Z_5. These are unit vectors with ⟨u_λ,f_λ⟩ = 0 and, for λ≠μ,
⟨u_λ,u_μ⟩ = ⟨f_λ,f_μ⟩ = −1/4, ⟨u_λ,f_μ⟩ = (√5/4)χ(λ−μ). For a shape parameter φ take the 15 points

  R u_λ, R(cosφ u_λ + sinφ f_λ), R(cosφ u_λ − sinφ f_λ).

They lie on the sphere of radius R about 0. (At φ = 0 these are 5 clusters of size 3.) With y(t) = (1−R√(2−2t))², the matrix D is
block-circulant over Z_5 with 3×3 blocks, and since χ(−1) = 1 its character blocks are real symmetric. Let g_1 = (√5−1)/2, g_2 = −(√5+1)/2, and

  Y = y(−1/4), Z = y(cosφ), Z_± = y(−cosφ/4 ± (√5/4) sinφ), P_± = y(−1/4 ± (√5/2) cosφ sinφ), W = y(cos2φ), W' = y(−cos2φ/4).

The blocks of the characters ±1 are both equal to the symmetric matrix M_1 with rows

  (−Y, Z+g_1Z_+ +g_2Z_−, Z+g_2Z_+ +g_1Z_−), (·, g_1P_+ +g_2P_−, W−W'), (·, ·, g_2P_+ +g_1P_−);

for ±2 the last two indices are interchanged. The trivial character gives M_0 with entries a_00 = 4Y, a_01 = a_02 = Z+2Z_+ +2Z_−,
a_11 = a_22 = 2P_+ +2P_−, a_12 = W+4W'.

*Sphere condition.* If De = 1 with E = Σe_i ≠ 0, then the y_i lie on a sphere of radius (2E)^{−1/2}. (Put p = Σe_iy_i/E. The relation
Σ_j e_j|y_i−y_j|² = 1 says that |y_i−p|² =: ρ does not depend on i; then E = Σ_{i,j} e_ie_jD_ij = 2ρE² − 2|Σe_i(y_i−p)|² = 2ρE².)
Taking e constant on each of the three orbits, and equal on the last two, gives a 2×2 linear system with determinant
Δ = a_00(a_11+a_12) − 2a_01², and E = 5(a_11+a_12+2a_00−4a_01)/Δ.

The program certifies that there is (φ,R), φ ≈ 0.79525, R ≈ 0.18926, with det M_1 = 0 and 5(a_11+a_12+2a_00−4a_01) = 2Δ, Δ ≠ 0, and that there
−Y < 0, the leading 2×2 minor of M_1 is positive, a_11−a_12 < 0, 4a_00−8a_01+2(a_11+a_12) < 0, 2R < 1, R < (1−1/√2)/√2. So M_1 is negative
semidefinite of rank 2 (the leading 2×2 principal submatrix is negative definite, and det M_1 = 0), M_0 is negative definite on the sum-zero
vectors (test vectors (0,1,−1) and (2,−1,−1), which are M_0-orthogonal by symmetry), PDP has rank 14−4 = 10, and E = 2, s = 1/2 = h_2/√2.
This is a 2-good block of type (5,10) = 0·(1,1) + 5·(1,2), so α_0 = 0, β_0 = 5. This proves Proposition 3. ∎

**Certificates.** `python verify_blocks.py` (needs python-flint; a few seconds). Zeros of the four 2×2 systems are proved by the Krawczyk
test in 160-bit ball arithmetic with automatic derivatives, on boxes of radius 10^{−12}, and all inequalities are checked on the whole box. Expected
output (parameter, R):

    c=2 (n=15, R^4 x R^10) param 0.795250606851880998 R 0.189259192425332149 ... certified
    c=3 (n=12, R^2 x R^9) param 0.129256129380232472 R 0.108527331653315501 ... certified
    c=4 (n=16, R^2 x R^13) param 0.0650314233820079201 R 0.0791485793961206549 ... certified
    c=6 (n=24, R^2 x R^21) param 0.0116379605104801073 R 0.0514206359426071001 ... certified
    ALL CERTIFIED

## 5. Checks made, and where to look for errors

- `float_assembly.py` (floating point, not part of the proof) builds the actual points for given (a,b) and checks both dimensions and all distances.
  All 612 pairs with a ≤ 12, a ≤ b < 7a+12 pass, and so do (28,40), (29,39), (29,44), (30,47) (cases where Lin's inequality fails),
  (28,28), (40,41), (40,100), (60,89), (50,420), (20,239), (45,135). Worst distance error 7.5e-9 (rounding of square roots near 0).
- Steps most worth refereeing: (i) Lemma 1 needs the y-radii to be *exactly* equal and both parts of each block to be spherical, and the
  dimension count uses that the centres ζ_ie_i span an affine space of dimension k−1; (ii) the bound R ≤ (1−h_c)/√2 at the end of section 3;
  (iii) Lemma 2 for c = 2, where the limit 4.28 is only just above the needed 4; (iv) the ball-arithmetic program. The tightest margin there is the
  leading 2×2 minor of M_1 for c = 2, about 9.85·10^{−4}, against a ball radius below 10^{−10}.

## 6. Literature searched (22 December 2026)

Lin's paper and Swanepoel's survey (above); arXiv listing searches for equilateral sets, Petty, Karasev, equidistant points, 2025–2026; web searches;
Zenodo and hexagonmath.org searches for "equilateral" and "Petty". Nearby recent work: K. Yang, *Petty's equilateral-set conjecture in
dimension five*, [arXiv:2610.39967](https://arxiv.org/abs/2610.39967) (n = 5, any norm); a preprints.org manuscript on subspaces of L_p,
2 ≤ p ≤ 4 (known only from search snippets; the download failed); Zenodo notes on Kusner's conjecture in ℓ_1^5, ℓ_1^6, ℓ_1^7 (titles only).
None was found to treat E^a ⊕_1 E^b for all a, b. The spaces here embed in L_1, not in L_p with p ≥ 2, so the L_p manuscript, as described, does not
cover them. This is a provisional priority check.

## Remarks added after the review

An independent AI referee rederived every step and found no gap and no false step
([report](../pettysum-review/REPORT.md)). This is not human peer review. What it did, and its remarks, which are part of this
document:

- **Statement.** The quotations match Swanepoel's survey (arXiv:1702.00066) and Lin's paper (arXiv:1811.04783). Lin has
  a ≤ 27, b = a, b ≡ 0, 1, a mod (a+1), b ≥ a²+a, and every pair satisfying his inequality; the theorem here is exactly the
  question left open.
- **Certified blocks.** The certificate in `verify_blocks.py` uses ball arithmetic throughout (Newton's method only picks
  the midpoint). The referee wrote a second certificate from raw coordinates, with different equations
  (`recertify.py` in the review folder); it certifies the same four solutions. The certified angle θ lies in
  (0, π/(2m)), which the author's program does not test but the referee checked. Strict Krawczyk containment also gives
  an invertible preconditioner.
- **Margins.** The x-radius bound has more room than the text says: 3.287 against 2√2 ≈ 2.828. The remainder constants are
  4.2875 (4 needed) for c = 2 and 12.31 (5 needed) for c = 3; the unsimplified condition was also checked in ball
  arithmetic for 3 ≤ c ≤ 400.
- **Independent assembly.** The referee's own code builds the points in exactly a and b coordinates: 864 pairs with
  a ≤ 18 and ten larger ones pass, with worst distance error 2.4·10⁻¹⁵ (floating point: evidence, not proof). The integer
  bookkeeping of the decomposition was run on 172,620 pairs.
- **To cite in Section 6.** Petty's conjecture in dimension 5: Yang (arXiv:2610.39967) and Chalmers (Zenodo record
  23683864, with a Lean proof). Subspaces of L_p, 2 ≤ p ≤ 4: Chalmers (Zenodo record 23565543), which cannot apply here
  because the ℓ₁ sum is not strictly convex. Kusner-type results for ℓ₁ⁿ and ℓ_pⁿ on hexagonmath.org
  (Chalmers–Ziegler, Swanepoel, Lepsveridze) do not mention this question.
- **Priority.** No earlier solution was found (web, arXiv, Zenodo, hexagonmath.org; no citing paper of Lin's found
  through Crossref or Semantic Scholar). Not checked: MathSciNet, zbMATH, Google Scholar, one preprints.org manuscript
  (page blocked), and the python-flint/Arb library itself.
