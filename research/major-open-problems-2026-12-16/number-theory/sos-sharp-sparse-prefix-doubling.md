# Sharp doubling thresholds for sparse initial segments

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending. Write A={a_1<a_2<…}⊂positive integers, A_n={a_1,…,a_n}, N_A(x)=|A∩[1,x]|, and D(A)=limsup_{n→∞}|A_n+A_n|/n. The exact initial-segment question was posed by Vera Sós in Croot–Lev, *Open problems in additive combinatorics*, CRM Proc. Lecture Notes 43 (2007), 207–233, [§4.1 in the author copy](https://math.haifa.ac.il/seva/Papers/Montpr.pdf#page=15). This draft gives sharp thresholds, not a classification of all bounded-doubling infinite sets.

**Theorem.** For each 0<σ<β<1, let A vary over all sequences with
    c x^σ ≤ N_A(x) ≤ C x^β  for all sufficiently large x,
for some 0<c≤C<∞ allowed to depend on A. Set γ=β/σ, θ=log(1/β)/log γ, h=ceil θ. Then
    inf_A D(A) = h+3.                                           (1)
If θ is not an integer, there is a sequence in the stated class attaining the infimum. At integral θ the same infimum holds, without asserting attainment within the fixed-constant envelope. If the class is instead specified by lower and upper logarithmic growth exponents exactly σ,β, respectively, the lower bound remains valid and both boundary and nonboundary values are attained. The corresponding sharp infimum for the liminf is h+2, reached simultaneously whenever the limsup infimum above is attained by the displayed construction.

Moreover, the minimum D(A) among A of zero upper asymptotic density is 4, whereas the minimum among A of zero lower asymptotic density is 3. The proof of the density endpoints below is independent of the narrower-band lower bound.

**Prior.** Dubickas–Šarka, [*Sumsets of sparse sets*, Period. Math. Hung. 64 (2012), 169–179](https://doi.org/10.1007/s10998-012-8885-y), already give sparse sequences between arbitrarily close polynomial exponents with some bounded doubling, and an unbounded lower bound for the stronger fixed-exponent comparability hypothesis. Šarka's [2013 thesis, Theorems 4.1–4.4 and §4.5](https://epublications.vu.lt/object/elaba:2056828/2056828.pdf#page=48) gives the bounded-jump obstruction and polynomial-envelope constructions with nonoptimal constants. Our construction uses the same basic interval-block idea, with different grouping and exact thresholds. The proof below re-establishes the bounded-jump obstruction rather than importing an additional nonnegative-origin assumption in the GAP argument on thesis pp. 43–45. No claim about the separate logarithmic-order conjecture for N_A(x) comparable to exactly x^σ is made. A focused primary search for the exact thresholds and polynomial-envelope constants found no matching theorem; this is not a novelty certification.

## 1. A finite height bound in an arbitrary signed GAP

Suppose, for fixed M≥1 and γ≥1, that a_{i+1}≤M a_i^γ for i<n. Suppose A_n is contained in a translate of a 2-proper symmetric GAP of ambient rank d,
    P={ℓ(u): u∈Z^d, |u_i|≤L_i},   ℓ(u)=Σ_i b_i u_i,
where all L_i are positive integers, and “2-proper” means ℓ is injective on the integer box |u_i|≤2L_i. Rank-zero cannot contain two distinct integers. Directions of zero integer width may be removed. The translation and all steps may have either sign. Let r be the affine dimension of the lifted points u(a) of A_n in this box. With constants uniform for fixed d,M,γ,a_1,
    a_n ≤ C_{d,M,γ,a_1} (∏_i(2L_i+1))^{γ^{r-1}}        (n≥2).   (2)

To prove (2), let x(a)=u(a)−u(a_1) and renormalize coordinates by T=diag(1/(2√d L_i)). All Tx(a) lie in the unit Euclidean ball. Use the norm of this transformed coordinate system, and write W_0={0}, R_0=0. For a chosen subspace W_i put R_i=sup_{x∈W_i, ||Tx||≤1}|ℓ(x)| and S_i=R_i+a_1. If R_{i−1}<a_n−a_1, choose x_i=x(a_j) for the smallest j with a_j−a_1>R_{i−1}. Then x_i is outside W_{i−1}, and its predecessor satisfies a_{j−1}≤S_{i−1}, so
    ℓ(x_i)≤M S_{i−1}^γ.
Set W_i=W_{i−1}+R x_i and δ_i=dist(Tx_i,TW_{i−1})∈(0,1]. If y=w+t x_i∈W_i and ||Ty||≤1, projecting off TW_{i−1} gives |t|≤δ_i^{-1}, and ||Tw||≤1+|t|. Therefore
    S_i ≤ (M+2) S_{i−1}^γ / δ_i.                               (3)
At some index k≤r this procedure stops with a_n≤S_k, since all the lifts lie in their r-dimensional span. Its indices j are strictly increasing, though this is not needed.

Here the product of the inverse orthogonal pivot lengths, not separate pivot bounds, gives the required exponent. The integer span of x_1,…,x_k is a sublattice of Λ=W_k∩Z^d. Gram–Schmidt gives ∏_{i≤k}δ_i as the k-dimensional covolume of that sublattice in the transformed coordinates, hence at least covol(TΛ). Average the number of lattice points in translates of the ball of radius 1/2 in TW_k over a fundamental domain of TΛ. Some translate contains at least ω_k/(2^k covol(TΛ)) points, where ω_k is the volume of the k-dimensional unit ball. Subtract one of those points; all differences belong to TΛ in the unit ball. Thus
    ∏_{i≤k}δ_i^{-1}
       ≤ (2^k/ω_k) # {x∈Λ : ||Tx||≤1}
       ≤ C_d ∏_i (2L_i+1),                                      (4)
the last bound by the containing integer box |x_i|≤2√d L_i. Iterating (3) gives a fixed factor times ∏δ_i^{-γ^{k-i}}; since each δ_i≤1 and k≤r, this is at most the right side of (4) to exponent γ^{r−1}. This proves (2).

The needed signed covering follows from [Green–Ruzsa's Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2), then [Tao–Vu Corollary 1.11](https://arxiv.org/pdf/math/0701005#page=5) with t=2. Explicitly, subtract the offset of the ordinary proper progression and embed each coordinate interval [0,N_i−1] in [−(N_i−1),N_i−1]. The symmetric box has parameter volume at most 2^d times the original and hence cardinal at most that; no properness of this intermediate symmetric box is needed. Apply the stated 2-proper covering result, then restore the original offset. The output has rank ≤d(K), parameter volume ≤F(K)n for fixed doubling bound |A_n+A_n|≤Kn, with constants independent of n and A. Symmetric widths can be rounded down, preserving 2-properness and the covered integer points. In the 2-proper box, the lift is a Freiman 2-isomorphism: every pair of lifted coordinate sums is within the double box, so no extra equality of projected sums is possible.

For completeness, Freiman's dimension inequality says that a set S of m points of affine dimension r has |S+S|≥(r+1)m−binom(r+1,2). Triangulate its convex hull in the affine span using all points of S, for example by lifting them with heights ||u||², slightly generically perturbed; every individual point remains strictly lower exposed. The adjacency graph of maximal simplices across facets is connected (a generic line through a convex domain avoids codimension-two faces). Starting with one simplex and traversing a spanning tree, each newly seen vertex contributes r previously uncounted incident edges. Thus there are at least r m−binom(r+1,2) edges. All their midpoint doubles are distinct pair sums, distinct also from the m vertex doubles. This proves the inequality and gives, for any fixed K and all sufficiently large prefixes with doubling ≤K, that
    r+1 ≤ K + O_K(1/n),                                         (5)
since the covering rank is already bounded solely in terms of K.

## 2. Lower bounds, including the extra outlier unit

First, if both doubling and ratios a_{i+1}/a_i are bounded throughout an infinite sequence, (2) with γ=1 gives a_n≤C n for every n. Then for a_n≤x<a_{n+1}, N_A(x)=n≥x/C−1, so lower asymptotic density is positive. In particular, whenever lower density is zero and D(A) finite, there are arbitrarily large n with a_{n+1}>2a_n. At each of them the three sum families
    A_n+A_n,  a_{n+1}+A_n,  {2a_{n+1}}
are pairwise disjoint and
    |A_{n+1}+A_{n+1}|=|A_n+A_n|+n+1.                            (6)
This derives the outlier step, including the necessity of finding an unbounded-ratio subsequence and avoiding any assumption of nested GAPs.

Now impose c x^σ≤N_A(x)≤C x^β. For all i, after increasing a fixed constant to cover the finitely many small i, a_{i+1}≤M a_i^γ: apply the lower count at a_{i+1}−1 and the upper count at a_i. Also a_n≥(n/C)^{1/β} eventually. For any fixed real K<h+2, any sufficiently large prefix with doubling ≤K has lifted affine rank r≤h by (5). Its estimate (2) would give a_n=O_{K,A}(n^{γ^{h−1}}), uniformly over just those prefixes, whereas γ^{h−1}<γ^θ=1/β. Hence there cannot be arbitrarily large such prefixes. This proves
    liminf_{n→∞}|A_n+A_n|/n ≥ h+2.
Since β<1 gives zero upper asymptotic density, (6) now implies D(A)≥h+3 if D(A) is finite. If it is infinite the lower bound is immediate. This order of quantifiers allows the selected outlier indices to depend on A.

The same bound holds if the lower and upper logarithmic growth exponents are exactly σ and β: for every sufficiently small ε>0 the envelope with exponents σ−ε, β+ε holds eventually. Its θ(ε) tends to θ and, since θ>h−1 strictly, its ceiling is at least h for small ε. Apply the proved lower bound.

## 3. Sharp enveloped examples, including the integral transition

Let I_j be the integer interval starting at M_j and of length L_j=floor(M_j^β), starting with M_0 sufficiently large. Set
    M_{j+1}=ceil(B M_j^γ)
with fixed B≥1. The intervals are disjoint, lengths grow with L_j/L_{j−1}→∞, and x∈[M_j,M_{j+1}) gives N_A(x)≤Σ_{i≤j}L_i≤2L_j eventually. While x lies in I_j, N_A(x)≥L_{j−1}≳M_j^σ≳x^σ. In the gap after I_j, N_A(x)≥L_j≳M_{j+1}^σ≥x^σ up to the same kind of fixed constant. Both comparisons use M_{j+1}≤(B+1)M_j^γ and γσ=β. Thus A=∪I_j satisfies the required envelope.

At a prefix taking t≥1 points of I_j (j>h), write D=I_{j−1} of length L, B_t for the t new points, and S for all earlier blocks. Cover S by h intervals: the h−1 individual blocks I_{j−h},…,I_{j−2} and the single interval from 1 to the end H of I_{j−h−1}, covering all remaining older blocks. For h=1 the individual list is empty. Let U be the sum of these covering lengths. The six sum families D+D, D+B_t, B_t+B_t, D+S, B_t+S, S+S are bounded respectively by
    2L, L+t, 2t, hL+U, ht+U, (h+1)U.
Thus every such prefix has
    |A_n+A_n|/n ≤ h+3 + (h+3)U/(L+t),                            (7)
since n≥L+t. This includes all prefix lengths, not just the end of a block.

All h−1 individual older lengths are o(L). For i=j−h−1, iterating the definitions gives
    M_{j−1}≥B^{1+γ+…+γ^{h−1}} M_i^{γ^h},
and H=(1+o(1))M_i. If h>θ, then βγ^h>1 and U/L→0; (7) attains the lower bound. If h=θ, then
    limsup U/L ≤ B^{−β(1+γ+…+γ^{h−1})}.
Taking B as large as desired preserves the class (with its own positive finite envelope constants) and makes the error in (7) arbitrarily small. This proves the infimum at the integral transition as well; it does not assert nonattainment or attainment in that case.

To attain the lower bound at integral θ when only the exact logarithmic exponents are specified, instead take M_{j+1}=ceil((j+1) M_j^γ). The product of the h consecutive prefactors in the displaced-start inequality tends to infinity, so U/L→0. Also log M_{j+1}/log M_j→γ. The count comparisons above, now in logs with o(1) errors, imply lower exponent ≥σ and upper exponent ≤β. The ratios at x=M_j−1 and at the right end of I_j tend to σ and β, respectively, since L_j dominates all earlier lengths and the block ends are (1+o(1))M_j. This gives exact exponents and attainment. In the nonintegral case the original fixed-prefactor sequence already has these two exact exponents by the same test points.

At the endpoint of a complete block I_j, instead cover all the earlier blocks by h intervals: I_{j−h+1},…,I_{j−1} and the span through I_{j−h}. The same length estimate gives total U_j=o(L_j) in the attainment cases and limsup U_j/L_j arbitrarily small in the constant-envelope integer-transition cases. The three mass bounds 2L_j, hL_j+U_j, (h+1)U_j give endpoint ratio at most h+2+(h+2)U_j/L_j. Combined with §2 this proves the liminf statement, using the same sequences (or the same family of arbitrarily good sequences).

## 4. Density endpoints (independent lower route)

The gcd g of all differences a_i−a_1 is already the positive gcd of a sufficiently long finite initial segment: the successive positive gcd values decrease only finitely often. Freiman's classical [3k−4 theorem, quoted precisely in Hamidoune–Plagne p. 134](https://ems.press/content/serial-article-files/38118#page=2) implies that if |A_n+A_n|≤3n−4, then A_n lies in an AP of length ≤2n−3 whose step divides g once the gcd has stabilized. In particular a_n−a_1≤(2n−4)g then.

For zero upper density, a_n/n→∞; hence all sufficiently large prefixes have doubling at least 3−3/n. If D(A) finite, (6) independently gives D(A)≥4. Sharpness follows already from the direct interval calculation (7) with h=1, e.g. M_{j+1}=M_j³, L_j=floor(M_j^{3/4}): the earliest interval span H≤2M_{j−2}=o(L_{j−1}), all counts have zero upper asymptotic density, and doubling limsup ≤4. The count-to-density assertion also follows directly by bounding N_A(x)≤2M_j^{3/4} for M_j≤x<M_{j+1}.

For zero lower density, along a subsequence x the count n=N_A(x) obeys n=o(x), so a_{n+1}/(n+1)>x/(n+1) is unbounded. The same 3k−4 argument gives D(A)≥3. For equality choose successive disjoint intervals I_j beginning at M_j and length L_j with M_j/(end I_{j−1})→∞ and L_j/M_j→∞. Then lower density is zero just before a new block, and at each full block endpoint E_j the density tends to 1. At a prefix taking t points of a new block, all earlier elements are in [1,E] with E the preceding endpoint, and their number N satisfies N/E→1. The old-old, cross, and new-new capacities sum to at most 2E+(E+t)+2t=3(E+t). Divide by N+t to get D(A)≤3.
