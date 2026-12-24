# Operator permanent-on-top in a dimension-free spectral collar

Research manuscript. The proof passed an independent hostile check; literature screening is preliminary. The threshold is deliberately not optimized. Full scaled diagonal dominance (comparison spectral radius ≤1) is not claimed. Current priority screen in §6; distinct from ordinary Lieb (recent full claims) and from the scalar strong permanent inequality on the full SDD cone.

**Theorem.** Let A be a complex Hermitian correlation matrix of any order and put W_{ij}=|a_{ij}| off the diagonal, W_{ii}=0. If δ=ρ(W)≤1/100, then its Schur power matrix satisfies `Π(A)≼per(A) I`. Since each row sum is per(A), the permanent is the largest eigenvalue. For arbitrary positive diagonal normalize by diagonal congruence, which scales every permanent product and all of Π(A) by the same positive factor. Equivalently a positive vector v with Wv≤v/100 suffices (Perron–Frobenius blockwise gives the converse), so uniform absolute row sums are not required. The hypothesis on δ already ensures A is positive definite by the comparison quadratic form bound.

## 1. Cycle polymers and interpolation

Write Π(A) as the right/left regular convolution over the symmetric group, with U_c the unitary representing a cycle c. One convention gives conjugated cycle weights; use that convention consistently, since all estimates use magnitude. Explicitly Π(A)_{σ,τ}=∏_i A_{σ(i),τ(i)}=w_{τσ^{-1}}, and the left regular action (U_π f)(σ)=f(π^{-1}σ) gives Π(A)=Σ_π w_{π^{-1}} U_π. Thus choose weight w_c as the corresponding coefficient. Cycles on disjoint vertex supports commute. All operators on subsets below are embedded in the same regular representation of S_n by fixing the other vertices; in particular each operator on a subset commutes with every permutation supported on its complement.

Use unoriented polymers: a transposition e has operator activity X_e=q_e U_e and scalar activity b_e=q_e, where q_e=W_e². An unoriented simple cycle c of length m≥3 has X_c=w_c U_c+conj(w_c)U_c^*, with scalar b_c=2 Re(w_c), and write q_c=|w_c|=∏_{e∈c}W_e. Choose s_e=q_e and s_c=2q_c respectively. X_c is Hermitian with norm at most s_c and |b_c|≤s_c. Zero-weight polymers can be discarded. For a vertex set U let H_U(t), 0≤t≤1, be the hard-core partition operator summing products over vertex-disjoint families of polymers inside U, using activity
`T_c(t)=(1−t)b_c I+t X_c.`
Then H_[n] (0)=per(A)I, H_[n] (1)=Π(A). The derivative is the exact identity
`−H_U'(t)=Σ_{c⊆U} (b_c I−X_c) H_{U\V(c)}(t),`
because the differentiated polymer is disjoint from all others in that term. Every product displayed in this identity is of commuting Hermitian factors.

## 2. Positive operator residuals from scalar negative activities

For T a vertex subset write Z_−(T) for the scalar hard-core partition function with activities −s_c. Fix R=9/10. We have
`sup_v Σ_{c∋v} s_c R^{−(|c|−1)} ≤ Σ_{m≥2} δ^m R^{−(m−1)} ≤ 1/8900 < 1−R. `
For m=2 the sum through v equals (W²)_{vv}. For m≥3 each simple unoriented cycle gives two directed closed walks starting at v, so its s_c contributions are bounded by (W^m)_{vv}≤δ^m; symmetric W has operator norm δ. The claimed numerical bound sums the geometric series at δ=1/100.

Induct on |T| with the recursion
`Z_−(T)=Z_−(T−v)−Σ_{c∋v,V(c)⊆T} s_c Z_−(T\V(c)).`
The induction bounds Z_−(T\V(c))≤R^{−(|c|−1)} Z_−(T−v) and shows Z_−(T)≥R Z_−(T−v)>0, starting at Z_−(∅)=1. No convergence argument is needed.

Now Y_c(t)=T_c(t)+s_c I≽0. Expanding termwise by choosing Y or −s yields
`H_U(t)=Σ_{vertex-disjoint F of polymers in U} Z_−(U\V(F)) ∏_{c∈F}Y_c(t).`
Products here are PSD because their factors commute by disjoint support. Retaining only families avoiding v and using the ratio from the scalar recursion gives `H_U(t)≽R H_{U−v}(t)≽0`. In particular for every e⊂V(c),
`H_{U\e}(t) ≽ R^{|c|−2} H_{U\V(c)}(t).`
We will multiply this inequality only by I−U_e≽0, which commutes with both residual sides. It does not assert an ordering between noncommuting cycle factors.

## 3. Phase cost with any one omitted edge

For c of length m≥3, decompose U_c spectrally; its eigenvalues are mth roots of unity. On each nontrivial eigenvalue we have
`|sin θ|/(1−cos θ) ≤ cot(π/m).`
Consequently
`b_c I−X_c ≽ −2q_c(1+cot(π/m))(I−Re U_c).`
On eigenvalue 1 both sides are zero. Omit *any* one edge f of c. The cycle c is a product of the m−1 transpositions along the remaining path (one of the two orderings gives c, the other c^{-1}; the Hermitian real part is unchanged). Telescoping the product on a vector and using Cauchy–Schwarz gives
`I−Re U_c ≼ (m−1) Σ_{e∈c,e≠f}(I−U_e).`
Indeed `||(I−U_c)v||²/2` is the left quadratic form, each summand in the product telescope is a unitary prefix times (I−U_e)v, and `||(I−U_e)v||²/2` is the corresponding transposition quadratic form. Thus the prefactor in the combined bound is at most `2m² q_c`.

## 4. Fractional omission via trace estimates

For fixed m≥3 make a max-flow network with one node per unoriented simple m-cycle c (supply (m−1)q_c), one node per undirected edge e, and a cycle-to-incident-edge capacity q_c. Put edge sink capacity `C_m W_e²`, with `C_m=2(m−1)δ^{m−2}`. This is a finite network; real capacities are allowed. The condition to route all supplies is exactly, for every set F of undirected edges,
`Σ_c q_c (|c∩F|−1)_+ ≤ C_m Σ_{e∈F}W_e².`
In fact fix F as the edge nodes on the source side of a cut; the cheaper of the two choices for each cycle node costs min((m−1)q_c,(m−|c∩F|)q_c). Subtracting these minima from the total source supply yields the left side.

To verify every cut, replace (k−1)_+ by binomial(k,2). Let W_F retain W's entries on the undirected edges F and zero elsewhere. Every unordered pair of distinct F edges on a simple unoriented m-cycle is included at least once with its full weight in
`Σ_{a+b=m−2} tr(W_F W^a W_F W^b).`
Indeed take a direction around the cycle and start on a marked edge; the other marked step determines a. All closed walks in the traces have nonnegative weights, so multiple counting only increases this bound. Each trace is at most `||W_F||_F² δ^{m−2}=2δ^{m−2}Σ_{e∈F}W_e²` by Hilbert–Schmidt Cauchy–Schwarz and the operator norm bound on W. This proves the cut condition with exactly m−1 possible splits. In particular no control of unweighted row sums is used.

A feasible allocation g_ce has 0≤g_ce≤q_c, row sum (m−1)q_c and edge sum ≤C_m W_e². It literally gives a distribution of omitted edges for each c with q_c>0 by assigning omitted probability 1−g_ce/q_c to its incidence e; these m probabilities are nonnegative and sum to one. Thus average the inequality of §3 with that distribution; the transposition e is charged at most 2m² g_ce for that cycle.

## 5. Derivative sign and conclusion

Multiply the averaged inequality for a cycle c by the commuting PSD H_{U\V(c)}(t). Change each resulting transposition charge to use H_{U\e}(t) by §2, at the factor R^{−(m−2)}. The order comparison is valid because I−U_e commutes with both sides. Sum over cycles and use the exact derivative identity in §1. The transposition's own positive contribution has coefficient W_e² at (I−U_e)H_{U\e}(t). Its total negative charge is at most
`W_e² Σ_{m≥3}4m²(m−1)(δ/R)^{m−2} < W_e².`
At δ/R≤1/90 the initial term (m=3) is 4/5 and successive term ratios are at most 4/135 (use (m+1)/m≤4/3 and m/(m−1)≤3/2). Sum ≤108/131. Thus −H_U'(t)≽0 for all t (only U=[n] needed; the same allocation on the ambient graph bounds every U). Integrate to get Π(A)≼per(A)I. If U or edge sets are empty the formulas reduce to the identity; zero-weight edges cannot be charged.

## 6. Scope and priority

Schubr, *Permanent-on-top: a sharp vertex-cover threshold, cycles, long paths, high girth, bases and circulants*, Edition 1, November 26, 2026, [paper record](https://research.luminaryoddities.org/all-research?edition=1&paper=permanent-on-top-vertex-cover-cycles-girth-circulants), [actual PDF](https://research.luminaryoddities.org/LO-2026-0216/v/1/files/Permanent_On_Top_Vertex_Cover_Cycles_Girth_Circulants.pdf), DOI 10.5281/zenodo.24566670, has a related hard-core operator criterion and sparse support applications. Its Lemma 2.8 uses the same scalar negative-activity site-ratio induction, and its equation (2a) includes least-edge removal; neither is claimed as new here. Its §§7.1–7.2 use matching-dependent charges controlled by support degree and girth, rather than a bound on the absolute comparison spectral radius. Whether other allocations in that framework furnish further spectral collars is not excluded. Our exact structural ingredient is the simultaneous fractional omitted-edge max-flow bound controlled by the absolute comparison spectral radius via two marked-edge traces. Schubr's later *Chollet's permanent inequality for diagonally dominant factors and every graph Laplacian* claims the scalar Bapat–Sunder inequality throughout the entire SDD cone; that statement is different from the operator POT conclusion here. Sra [arXiv:2612.21528](https://arxiv.org/abs/2612.21528) claims ordinary Lieb in all dimensions, not POT (false over all PSD matrices) or its generalized subgroup variant. The target here is explicitly the surviving operator subclass.

For any order the support may be the complete graph, with arbitrary Hermitian phases at modulus ≤1/[100(n−1)], or nonuniform matrices satisfying the spectral rather than row-sum constraint (e.g. a star with equal correlations 1/[100 sqrt(n−1)] reaches arbitrarily large maximum absolute row sum). The Hall allocation handles nonuniform weighted spectral control; a per-cycle choice of the smallest edge followed by two unweighted rooted path sums does not safely do that. For δ near 1 the derivative budget simply fails; it is not shown necessary, and no counterexample to the full SDD POT subclass is asserted.
