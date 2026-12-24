# Sparse nonuniform alphabets: Poisson-grid profile limits for longest alignments

Candidate proof, 17 December 2026. The old uniform fixed-d limit is prior, not a novelty claim. The contributions here are the atom-profile law for arbitrary nonuniform sparse alphabets and a no-rate diffuse criterion for arbitrary matching predicates, including the long-word shape transfer. No assertion about exact constants for fixed non-sparse letter laws.

## 1. Statements

Fix integer d ≥ 2. The input consists of d independent words, with independent identically distributed letters in each word (the distributions may differ between words). A deterministic measurable match predicate on one letter from each word is allowed. Write L_m(b) for the longest strict coordinate-wise chain of matching index tuples in words of integer lengths b=(b_1,…,b_d). The index m labels a sequence of models. Set ρ_m=probability of one match and a_m=ρ_m^(−1/d), with 0<ρ_m→0. Let x∈(0,∞)^d be fixed. Write G(x)=(∏x_j)^(1/d).

**Profile theorem (ordinary equality matching, common letter law).** Rank the probabilities p_{m,i} in nonincreasing order, padding by zeros if necessary. Suppose a_m p_{m,i}→θ_i for every fixed i, where ρ_m=Σ_i p_{m,i}^d. Necessarily Σθ_i^d≤1. Construct a locally finite random subset P_θ of the nonnegative orthant as follows:
- The bulk is a homogeneous d-dimensional Poisson process of intensity 1−Σθ_i^d.
- For each i, take d independent one-dimensional rate-θ_i Poisson processes Π_{ij}; put in all points of Π_{i1}×⋯×Π_{id}. These processes for different indices and the bulk are mutually independent.

Use strict coordinate comparisons, even among points of a grid sharing a coordinate. Let H_θ(y) be its longest chain in ∏[0,y_j]. Define
\[
 \Xi_\theta(x)=\lim_{t\to\infty}\frac{\mathbb E H_\theta(tx)}{t}
             =\sup_{t>0}\frac{\mathbb E H_\theta(tx)}t .
\]
For any n=n_m with n/a_m→t∈[0,∞), L_m(⌊nx⌋) converges in distribution and mean to H_θ(tx). If n/a_m→∞, then L_m(⌊nx⌋)/(n/a_m)→Ξ_θ(x) in L² (and hence in mean and probability). Also
\[
 a_m\,\Gamma_m(x)\longrightarrow\Xi_\theta(x),
 \qquad
 \Gamma_m(x)=\lim_{n\to\infty}\frac{\mathbb E L_m(\lfloor nx\rfloor)}n .
\]
Every subsequence of sparse probability vectors has a further subsequence with a profile, by compactness and the bound (a_m p_{m,i})^d≤1/i. Thus the profile description includes all subsequential limits. Without profile convergence it does not assert a unique scalar limit.

In particular θ=0 gives Ξ_0(x)=c_dG(x), the usual homogeneous Poisson chain constant, and θ=(1,0,…) gives Ξ_θ(x)=min_j x_j, since one product grid has chain length the minimum of its d independent coordinate counts. The latter profile is realized by p_{m,1}=m^−1 and distributing all remaining mass evenly among m^3 other labels, for d≥2: the residual d-power is O(m^{−3(d−1)})=o(m^−d). So requiring just p_{m,1}→0 cannot give the diffuse constant (already different in d=2, where c_2=2).

**Diffuse theorem (arbitrary matching predicate and separate letter laws).** For nonempty proper S⊂[d], let
\[
 \rho_m(S)=\mathbb E[\Pr(\mathrm{match}\mid (X_j)_{j\in S})^2],
\]
where X_j are independent letters from the respective words. If ρ_m(S)=o(ρ_m^{\,2-|S|/d}) for every such S, all the conclusions above hold with θ=0 and thus Ξ=c_dG. No rate in the little-oh is needed. For ordinary equality with a common law, this criterion is equivalent to p_{m,1}=o(ρ_m^{1/d}): indeed ρ_m(S)=Σ p_{m,i}^{2d−|S|}, bounded above by ρ_m p_{m,1}^{d−|S|} and below by p_{m,1}^{2d−|S|}.

## 2. First moments and continuum shapes

For any integers b_j and r≥1, the expected number of strict length-r matching chains equals ρ_m^r∏_j binom(b_j,r). The position tuples have disjoint input coordinates along the chain, so the match events are independent, even with dependence elsewhere in the array. In particular
\[
 \Pr(L_m(b)\ge r)\le (eG(b)/(a_m r))^{dr}.                     \tag{1}
\]

The continuum expected number of strict r-chains of P_θ in a rectangle of sides y equals (∏y_j)^r/(r!)^d, also for the normalized pure-grid versions with Σθ_i^d=1 and no bulk. To see this, tag each successive chain point either as bulk or as one grid label. In all lanes the r coordinates are distinct. The factorial moment formula on the independent one-dimensional clocks gives a factor θ_i^d for each grid-i point, and the d-dimensional Poisson factorial moment formula gives a factor 1−Σθ_i^d for each bulk point. Integrate over the product of the d simplices of increasing r coordinates, of volume (∏y_j)^r/(r!)^d. The nonnegative sum over tags gives intensity factor 1 to the power r. The same calculation at r=1 gives expected point count equal to volume on every bounded Borel region, so local finiteness follows and deterministic rectangular boundaries contain no point almost surely. The chain tail bound (1) likewise holds for H with G(b)/a_m replaced by G(y).

Consequently, on bounded scaled rectangles, convergence in total variation of chain lengths implies uniform convergence of their expectations: truncate length at R_0, bound the truncated discrepancy by R_0 times the total variation, and let R_0→∞ using (1). For all continuum models here, F(y)=EH(y) is monotone and satisfies F(y+z)≥F(y)+F(z), by concatenating chains in the origin and upper-corner boxes and translation invariance of the model. Independence of these boxes is not required for this expectation. It is continuous, since in a common realization the difference in heights on nested rectangles is at most the count in their difference, of mean the volume difference. For every y, the limit Ξ(y)=lim_{t→∞} F(ty)/t=sup_{t>0}F(ty)/t follows by tiling consecutive diagonal boxes of fixed side vector sy (or Fekete and monotonicity). It is finite and at most eG(y) by (1) at r>(e+δ)tG(y) and δ→0, is homogeneous of degree one, monotone and superadditive. On positive side vectors it is continuous by the bounds Ξ((1−δ)y)≤Ξ(z)≤Ξ((1+δ)y) when these vectors bracket z. The bound eG controls the extension to vectors with a zero coordinate; there F=Ξ=0.

For homogeneous Poisson, a positive diagonal volume-preserving linear map preserves both the point law and the order; thus Ξ(y)=c_dG(y), with c_d the unit-cube chain constant. Its identification with the fixed-count Bollobás–Winkler constant follows by bounding a Poisson count of mean t^d between (1±δ)t^d with probability→1, using the fixed-count chain law and tail (1) for the Poisson chain to pass to means. For a sole rate-one grid, EH(ty)/t→min y_j by the Poisson variance bound on each coordinate count. More generally the formulas here identify Ξ_θ as the growth rate of the explicit profile process, not a closed form for all θ.

## 3. Local profile law, by Poissonizing the *words*

Put λ_{m,i}=a_m p_{m,i}; Σλ_{m,i}^d=1. Use independent rate-λ_{m,i} clocks for every symbol i and lane j. In each lane the merged clock has rate a_m, and its ordered labels are iid with law p_m. The symbol-i matches in continuous time are exactly the i-th Cartesian grid. There is no independent jitter of matched tuples: several tuples from the same occurrence genuinely share its coordinate, and strict chains use at most one of them. Denote the pure-grid process by P_m.

Fix R<∞ and consider [0,R]^d. For i≤K couple the axis clocks of P_m to those of P_θ on [0,R] by coupling intensities; the disagreement probability is at most dRΣ_{i≤K}|λ_{m,i}−θ_i|. For a remaining label of rate λ≤1, a nonempty grid with more than one point requires one count≥2 and all other counts≥1. Its probability is ≤C_{d,R}λ^{d+1} by independence. Otherwise retain one point only if all d counts equal 1, which has probability q_λ=e^(−dRλ)(Rλ)^d. Conditional on this event its coordinates are independent uniforms; retained events for different symbols are independent. Coupling each such Bernoulli uniform point to an independent Poisson process of total mean q_λ costs at most C q_λ² in total variation. Changing the aggregated intensity to Σ_{i>K}λ_{m,i}^d costs at most C_{d,R}Σ_{i>K}λ_{m,i}^{d+1}, by |q_λ−(Rλ)^d|≤C_{d,R}λ^{d+1}. The discarded multi-point error and these two errors are bounded by C_{d,R} max_{i>K}λ_{m,i}, since Σλ_{m,i}^d=1 and 2d≥d+1. This is at most C_{d,R}(K+1)^−1/d uniformly. Countably many labels cause no problem, since expected matches are summable; finite truncations and the same coupling bounds give the assertion.

With K fixed, the bulk intensity just obtained tends to 1−Σ_{i≤K}θ_i^d. Changing this to 1−Σ_all θ_i^d and adding the remaining profile grids costs at most 2R^dΣ_{i>K}θ_i^d in probability of any discrepancy. First m→∞ then K→∞ proves total variation convergence of P_m on the fixed cube. The argument couples actual point configurations and therefore preserves exact coordinate coincidences.

De-Poissonize carefully. For b_j≤R a_m integer put y_j=b_j/a_m and ε_m=a_m^−1/4. On the same clocks, with probability 1−O_{d,R}(a_m^−1/2), simultaneously in the d lanes, the count by time (y_j−ε_m)_+ is ≤b_j and the count by time y_j+ε_m is ≥b_j. This is the variance bound with deviations a_m ε_m; if y_j−ε_m≤0 the lower condition is automatic. The word prefixes sit between these two boxes. The expected number of P_m points in their difference is its volume, at most C_{d,R} ε_m. If the difference has no point, all three strict chain lengths (two time boxes and the fixed prefixes) coincide, also with the time-box chain at y. Therefore the local convergence holds uniformly in the choice of integer b with b_j≤R a_m, both in total variation of chain lengths and, by (1), in expectation. The uniform statement means a supremum of differences of laws or expectations for individual b, not a simultaneous event for all b.

## 4. Local diffuse law for general matching predicates

In an integer rectangle of sides ≤R a_m let I_u indicate a match at cell u. Its dependence neighborhood comprises cells sharing at least one index with u in the same lane, including u itself: jointly all cells outside use no letter from u. For distinct u,v sharing exactly S, E[I_u I_v]=ρ_m(S), by conditioning on the shared letters. The Arratia–Goldstein–Gordon process approximation ([AGG 1989, Theorem 2](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf#page=3)) couples the full indicator array to independent Poisson counts of mean ρ_m per cell, with failure probability at most a constant times
\[
 (R a_m)^{2d-1}\rho_m^2+
 \sum_{\emptyset\ne S\subsetneq[d]}(R a_m)^{2d-|S|}\rho_m(S)=o(1).
\]
Constants may depend on d. Here the first term also bounds the diagonal count, the second counts the ordered pairs with the respective shared coordinates, and the outside-neighborhood term is zero. Jitter each Poisson point uniformly within its scaled grid cell of side length 1/a_m; this is the homogeneous intensity-one continuum process on the rectangle. The expected number of distinct ordered point pairs sharing a grid coordinate row in any lane is O_{d,R}(a_m^−1), counting pairs within the same cell by its factorial moment as well. On the complement, strict chains of the rounded cells are exactly continuous strict chains. This proves the same uniform local comparison on bounded scaled rectangles as §3, and (1) passes it to expectations.

## 5. Local-to-global transfer at any growth rate

Use either model above. In both,
\[
 \lim_{m\to\infty}\sup_{0\le b_j\le R a_m}
       |\mathbb E L_m(b)-F(b/a_m)|=0
 \quad\text{for every fixed }R<\infty .
\]
Choose M=M_m→∞ sufficiently slowly that the same expectation error e_m→0 for every b_j≤2M a_m (ordinary diagonal choice; no quantitative rate needed). Write L=⌊M a_m⌋, n_j=⌊n x_j⌋, T=Σn_j, and w=n/a_m→∞. The lower bound is diagonal concatenation: for fixed R>0, fit ⌊n/(R a_m)⌋ rectangles of sides ⌊R a_m x⌋. Consequently liminf E L_m(⌊nx⌋)/w≥F(Rx)/R; take the supremum. For the upper bound if T<L use the local comparison and F(n/a_m componentwise)≤Ξ((n_j)_j/a_m) directly. Assume now T≥L.

**Rounded block types.** Fix 0<ε<1/20, let s=⌈ε L⌉, and put q=⌈T/L⌉≤2T/L=O_x(w/M). A strict chain can be visited by a nondecreasing unit-step lattice path from 0 to (n_j)_j, arranged to pass directly from u−1 to u by d consecutive steps for every matched tuple u (1 denotes the vector of all ones). For consecutive matches v,u we have v≤u−1, so these groups of steps do not overlap. Cut the path at times L,2L,…, and the endpoint. At most one matched tuple is lost per cut, namely if the cut falls strictly inside its d-step group. Every surviving match belongs to a block whose index intervals in all lanes are (a_{i−1,j}, a_{i,j}], for exact cut positions a_i.

Record only the vector floor(a_i/s) at each cut and a bit declaring block i thick if every exact lane increment is at least 3s. For one type enlarge each interval to
\[
 (s\lfloor a_{i-1,j}/s\rfloor,\ 
       \min(n_j,s\lfloor a_{i,j}/s\rfloor+s)] .
\]
These intervals are determined by the recorded type, contain the exact ones, and expand each side by at most 2s. Use only realizable types (compatible with at least one path, independently of the letter values). There are at most B_ε^q types, where one may take B_ε=2(⌈1/ε⌉+3)^d, since each L-step cut increases any coordinate by at most L. Rounded side lengths are at most L+2s≤2M a_m for all large m. On thick boxes, a fixed letter lies in at most two rounded boxes: two such boxes with an intervening thick box are separated in every lane before rounding by at least 3s, which cannot be swallowed by two enlargements of at most s each toward each other. There may be arbitrarily much repeated use in thin boxes, which are handled separately.

**Thick contribution.** For type τ let Y_τ be the sum of the individual LCS heights in its thick rounded boxes, with no requirement that their optimizing chains combine. Its mean is at most
\[
 \sum_{i\ \rm thick}\bigl[\Xi(b_i/a_m)+e_m\bigr]
 \le \Xi(((n_j)_j+2qs\,\mathbf1)/a_m)+q e_m
 \le w\Xi(x+C_x\epsilon\,\mathbf1)+q e_m .                   \tag{2}
\]
Here use superadditivity and monotonicity of Ξ, since the sum of all true lengths in lane j is n_j. Also s≤2εL for large m, q≤2T/L and T≤nΣx_j, so C_x=8Σx_j suffices.

For each input letter ℓ let Y_{τ,ℓ} be the same sum with that index forbidden in every involved box, without reindexing any intervals or changing the recorded cuts. Then 0≤Y_τ−Y_{τ,ℓ}≤2. In each box a deletion causing a loss must hit a position in any one chosen optimizing chain. Counting its d positions per match and summing over boxes yields Σ_ℓ(Y_τ−Y_{τ,ℓ})≤dY_τ. Hence Y_τ/2 is (d,0)-self-bounding in the sense of [Boucheron–Lugosi–Massart, 2009, Theorem 1](https://doi.org/10.1214/EJP.v14-690). For 0<λ≤c'_d sufficiently small the mgf bound gives log E exp[λ(Y_τ−E Y_τ)]≤C'_d λ² E Y_τ. Since (2) is O_{x,d}(w), Jensen and the sum over types give, at λ=M^−1/2, 
\[
 E\max_\tau Y_\tau \le
 w\Xi(x+C_x\epsilon\,\mathbf1)+q e_m+O_{x,d}(\lambda w)+q\log(B_\epsilon)/\lambda
 =w\Xi(x+C_x\epsilon\,\mathbf1)+o_{\epsilon,x,d}(w).          \tag{3}
\]
This uses no independence between enlarged boxes.

**Thin contribution.** Every thin rounded box has one side at most 5s and all sides at most L+2s, so m_i=G(b_i)/a_m≤μ=C_d ε^{1/d}M. Let X_τ be the maximum number of matches in a single strict chain assigned to sequential thin boxes of this type (no thick matches required in this definition). If there is such a chain of length ≥r, truncate it to r, with nonnegative counts r_i by block totaling r. For this prescribed vector the number of choices is bounded by ∏_{i,j}binom(b_{i,j},r_i), ignoring overlap constraints only in this enumeration. Each actually admissible global strict chain uses disjoint positions in every word, so all r match events for it have probability ρ_m^r. The first-moment bound is thus
\[
 \prod_{r_i>0}(e m_i/r_i)^{dr_i}
 \le (e q\mu/r)^{dr}
\]
by log-sum, with impossible boxes of zero side omitted. There is no product-of-probabilities assertion for non-admissible, repeated-position choices. The number of count vectors is at most 2^{r+q}, even when q=1, so
\[
 \Pr(\max_\tau X_\tau\ge r)
 \le B_\epsilon^q\,2^{r+q}(e q\mu/r)^{dr}.
\]
For r≥C_d[q\mu+q(1+\log B_\epsilon)+1] with a sufficiently large constant this is ≤exp(−r) (e.g. make e qμ/r≤1/8 and absorb q log(2B_ε)≤r), giving
\[
 E\max_\tau X_\tau=O_d(q\mu+q(1+\log B_\epsilon)+1)
     \le O_{x,d}(\epsilon^{1/d}w)+o_{\epsilon,x,d}(w).
\]
The deterministic bound is L_m(n_j)≤q+max Y_τ+max X_τ by cutting an optimal chain. Combine with (3), then send ε→0 using continuity of Ξ on positive vectors. This proves the normalized mean limit for every n/a_m→∞, even if it grows more slowly than log a_m (no multiplication of a small probability by total word length).

The same one-optimum deletion argument for the original chain has increments ≤1 and sum ≤d L_m; conditional variances tensorize to give Var L_m≤Σ E[(L_m−L_{m,ℓ})²]≤d E L_m. Therefore the normalized convergence is in L². For fixed m the expected prefix lengths along ⌊n x⌋ are superadditive, concatenating disjoint pieces and using ⌊(n+n')x_j⌋≥⌊nx_j⌋+⌊n'x_j⌋. The limit defining Γ_m exists, and choose n_m sufficiently large to approximate it to o(1/a_m) while n_m/a_m→∞, proving the iterated claim. For bounded n_m/a_m the local laws §§3–4 and the expected volume of deterministic boundary slabs give the stated distribution and mean convergence, including t=0.

## 6. Primary comparison and limits of the claim

- [Chvátal–Sankoff (1975)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/longest-common-subsequences-of-two-random-sequences/056EC0426982CDB22099F381DE53912B) introduced the classical random-word limit. [Dancik (1998)](https://doi.org/10.1017/S096354839800368X) derived the fixed-d uniform Θ(k^{−1+1/d}) regime as k→∞.
- [Kiwi–Loebl–Matoušek, 2005, Theorem 1](https://arxiv.org/pdf/math/0308234#page=3) proves the uniform two-word limit 2, already at arbitrary joint rates n/√k→∞, with exponential tails. [Kiwi–Soto, 2009, §4, p.12 of arXiv version](https://arxiv.org/pdf/0810.1066#page=12) explicitly credits José Soto’s August 2006 thesis for the uniform fixed-d limit k^{1−1/d}γ_{k,d}→c_d. The [U. Chile department record](https://www.dim.uchile.cl/~axosses/DIM_50.pdf#page=96) independently lists that thesis; its old cited repository URL was unavailable in this search, so no priority claim is made for joint rates or aspect variation in the uniform-only specialization. The uniform theorem is not the headline.
- [Bollobás–Winkler, 1988](https://digitalcommons.memphis.edu/facpubs/5904/) is the primary comparison for the longest-chain constant c_d. AGG process approximation is used only for the distinct-law arbitrary-predicate diffuse theorem; the common-law profile proof uses word clocks.
- [Li–Ren–Wen, 2026, Theorem 1.2](https://doi.org/10.1017/S000497272610104X) concerns equal-uniform laws with d≥c log k, a different asymptotic order. Their introduction's Θ comparison alone is not adequate to infer fixed-d uniform novelty.
- Targeted primary searches for nonuniform large-alphabet LCS, diffuse collision criteria, and mixed product-grid/Poisson profile constants did not locate the §1 extensions; this is a priority screen, not certified novelty. No exact Chvátal–Sankoff constant at a fixed non-sparse law, no large-d limit here, and no claim that the arbitrary-predicate small-overlap condition is necessary.
