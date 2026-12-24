# A uniform-in-the-weights strong Lefschetz theorem via Pascal transversality

Research note, 16 December 2026, companion to the fixed-support punctual and mixed results. **Quantifiers:** every weight, but an open dense set of schemes in each prescribed curvilinear partition stratum. In particular this does not replace the fixed-scheme assertions of the [punctual](lefschetz-punctual.md) or [mixed-support](lefschetz-mixed.md) theorems. The homogeneous degree e is fixed before taking the open set.

### Statement

Let K be algebraically closed of characteristic zero, S=K[X₀,…,X_{n−1}], n≥3, and put r_j=binom(n+j−1,j). Fix an integer N≥1, a partition N=n₁+⋯+n_b into positive lengths, and m=min{j≥0:r_j≥N}. Assume e≥1, e≥2m−1, and
    (n−1)(e−2j) ≥ N−r_j             for every 1≤j<m.               (P)
For a general curvilinear subscheme Z⊂P^{n−1} with b distinct support points and component lengths n₁,…,n_b, **every** nonzero degree-e socle functional Φ factoring through Z gives a strong Lefschetz apolar algebra A_Φ. This includes arbitrary nonzero coefficients and arbitrary partial supports in the reduced case, and arbitrary (even degenerate) local linear functionals in the nonreduced case. Neither the linear Lefschetz element nor its open set is claimed independent of Φ.

A simple sufficient numerical range is
    n=3:  e≥max(2m−1,1+ceil(N/2));
    n≥4: e≥max(2m−1,1+ceil((N−1)/(n−1))).
Indeed (P) amounts to (n−1)e≥N+2j(n−1)−r_j. In the plane r_j≥4j−2. For n≥4 the difference r_{j+1}−r_j≥n(n−1)/2≥2(n−1) for j≥1, so the right side is largest at j=1. One may always just use (P). For example N=10,15,21 in three variables give e≥6,9,12 respectively. The e=2m−1 endpoint does **not** presume dim A_m=N.

### Transversality criterion

Choose a chart X₀=1 containing Z and write D for its algebra, of vector-space dimension N. Denote the image of homogeneous degree j by E_j⊂D, so E₀=K and E_j⊂E_{j+1}. We prove for general Z the following simultaneous assertions:
1. dim E_j=min(r_j,N), in particular E_m=D.
2. For each 1≤j<m and **every** r_j-plane B⊂D*, the pairing
       B × E_j → K,     (β,a) ↦ β(L^{e−2j} a)                       (U)
   is perfect for some L∈E₁, equivalently its determinant is not identically zero as a polynomial in the coefficients of L. Here r_j<N.

This property is open in algebraic families with a fixed trivialization of the N-dimensional D and of the evaluated E_j on the indicated rank loci. Indeed at fixed j the bad pairs of parameter and B are cut out by the simultaneous vanishing of all coefficients of the determinant in the linear-form variables. On Grassmannian charts these are polynomial equations independent of the chosen frames up to a nonzero scalar. Projecting this closed locus along the projective Grassmannian gives a closed set, by properness. The same argument applies to arbitrary flat families of independently specified subspaces E_j and E₁ of a fixed D; multiplication is computed in D. We will use it first for such a family of subspaces, then for actual schemes.

### Single prototype

For N≤n a general E₁=D and no j in (U) is needed; the construction here also witnesses maximal rank. Suppose N>n. Take D₀=K[t]/t^N, with the following affine graph coordinates:
    X₀=1,     X_i=(1+t)^{(m+1)^{i−1}}  for 1≤i<n.
In particular X₁=1+t is a uniformizer after translation. In each degree j≤m the evaluated monomials are powers (1+t)^q for distinct exponents q, by uniqueness of the base-(m+1) expansion of the exponents. The matrix binom(q,h) at distinct q and h=0,…,s−1, for s≤N, is invertible when square by the Vandermonde formula (the h-th polynomial has leading coefficient 1/h!). Thus the pivot valuations in E_j are 0,1,…,min(N,r_j)−1. The same rank assertion works when N≤n by using the n distinct degree-one powers, with N=1 separate. Equivalently one may simply take 1,t,…,t^{N−1} as part of the coordinate span in this small case.

For λ≠0 apply the automorphism t↦λt to D₀. Divide each pivot vector of order a, normalized to initial coefficient one, by λ^a after this substitution. At λ=0 the resulting bases are still independent and span
    E₁^0=span(1,t,…,t^{n−1}),      E_j^0=span(1,t,…,t^{r_j−1}),   j<m.
These limiting subspaces need not be the evaluation spaces of a single scheme: that is why (U) was stated for independent subspaces.

Fix j and write r=r_j, p=e−2j, H=(n−1)p≥N−r. In the limit choose L=(1+st)^{n−1}∈E₁^0. Multiplication by L^p on E_j^0 has matrix
    U_{i,a}=binom(H,i−a) s^{i−a},      0≤i<N, 0≤a<r,
with an entry zero outside the binomial range. For every size-r set I={i₀<⋯<i_{r−1}}, its minor is a positive integer times s^{Σ_a(i_a−a)}. Indeed 0≤i_a−a≤N−r≤H. The unweighted binomial entries count paths in H steps, each increment 0 or 1, from position a to i_a. Intersecting families cancel by swapping tails at the first meeting in the determinant expansion. Disjoint paths preserve order and at least one family exists: at time u=0,…,H take positions max(a,i_a−H+u), strictly increasing in a. This proves the minor assertion in characteristic zero.

For an arbitrary r-plane B⊂D₀*, take any full-row-rank representing matrix B with columns indexed 0,…,N−1. Among its independent r-column sets there is a unique one maximizing Σ i. Greedily accept independent columns in descending order: for every suffix of columns the greedy basis contains the rank of that suffix, at least the count in any competing basis. Equivalently its sorted indices dominate those of every other basis componentwise and strictly in at least one position for a different basis. Cauchy–Binet for det(BU) therefore has a unique nonzero highest power of s, proving (U) in the limit for every B. It follows by Grassmannian properness that (U) holds for some λ≠0 simultaneously for all B and j. All nonzero λ give the same property, since the common automorphism permutes the B-planes. This proves (U) for the actual fixed prototype.

### Splitting into every prescribed partition

The affine graph with the same coordinate polynomials and algebra
    D_λ=K[t]/(∏_{a=1}^b(t−α_a λ)^{n_a}),           α_a distinct,
is finite flat with the displayed power basis 1,t,…,t^{N−1}; multiplication matrices are polynomial in λ. It gives the prototype at zero and disjoint graph jets of precisely the desired lengths otherwise. Both maximal-rank assertions and (U) are open on the rank loci by the same properness argument, hence hold on a nonempty open among schemes of the prescribed partition. If N≤n use the corresponding small-case graph described above to get E₁=D.

For precision about generality, the ordered parameterization by supported jets is irreducible. Each component is given on an affine chart by n−1 polynomials in its own parameter truncated modulo t^{n_a}, with the vector of linear coefficients nonzero for n_a>1 and unrestricted when n_a=1. Distinct constant terms for the support points are imposed as an open condition. This is an irreducible open in affine space, and maps surjectively to the embedded curvilinear schemes on the chart with those ordered lengths: a linear coefficient that is a unit of first order guarantees that the coordinate functions generate the whole local algebra. Changing the chart by the irreducible projective linear group covers all configurations, and forgetting order preserves irreducibility. Openness can be checked directly on this parameterization, or on the corresponding stratum using local trivializations of the finite flat evaluated algebra on charts avoiding the support. Thus “general” means an open dense set of supports in each partition type, not a general choice of weight on that support.

### All weights, including vanishing and degenerate local ones

Since e≥m except for the trivial case N=1 (when m=0), evaluation in degree e is onto, and Φ corresponds to a nonzero φ∈D*. Set
    I={a∈D:φ(aD)=0},     D'=D/I,     N'=dim D'.
The descended weight is Frobenius on D' by construction, since I is an ideal and exactly the pairing radical. For every j<m, j≥1, E_j has image E'_j⊂D' of dimension min(r_j,N'). Otherwise every L^p E_j would project to a space of dimension smaller than min(r_j,N'). If N'≥r_j take an r_j-plane B⊂(D')*⊂D*; if N'<r_j take an r_j-plane B containing (D')*. Either choice contradicts (U) by the rank bound. For j=0 the assertion holds directly, and for j≥m surjectivity is automatic.

Fix 1≤j≤floor(e/2). We have E_{e−j}=D since e≥2m−1. Hence the degree-j quotient A_j identifies with E'_j by the perfect pairing on D'. If E'_j=D', a unit linear evaluation gives a perfect pairing (take X₀). Otherwise j<m, E_j injects into D', and
    B={β_a: x↦φ(ax) | a∈E_j}
is an r_j-plane in D*. Applying (U) gives a perfect matrix Φ(ab L^{e−2j}), equivalently the required symmetric multiplication isomorphism. For j=0, Φ(L^e) is not identically zero since pure powers span in characteristic zero. A single L works for all j by taking the product of these nonzero determinants. For arbitrary source and target degrees i≤h, multiplication by L^{h−i} injects when i+h≤e by composition to the symmetric isomorphism, and is surjective otherwise by duality. This proves SLP. In particular the Hilbert function is min(r_i,r_{e−i},N'), also at e=2m−1.

For N=1 a nonzero weight gives a one-variable power and SLP directly. Statements of determinant nonvanishing descend over any characteristic-zero base field when the geometric data are defined after extension.

### Literature and limitations

* [Martins–Miró-Roig](https://arxiv.org/html/2608.12621v1), definition preceding §3 and Theorems 5.1 and 5.4, take a general affine tuple of linear forms. This is a broader socle range for general sums, but does not by that quantifier give every scaling on one fixed generic projective support, let alone all weights on general nonreduced supports of each partition. Cite their SLP statement as Theorem 5.4; Theorem 5.1 computes the generic linear Jordan type.
* [Altafi](https://arxiv.org/pdf/2007.10684), Theorems 4.3 and 4.5, treats all nonzero weights on sets of points on rational normal curves or on plane conics, under the stated degree hypotheses. This overlaps some small reduced cases. The conic-like limit above is not itself an evaluated conic scheme in every degree: the independent spaces and every-B condition matter.
* [Abdallah–Altafi–Iarrobino–Seceleanu–Yaméogo](https://arxiv.org/abs/2203.01258), include the codimension-three Sperner ≤6 case and generic members of fixed Hilbert-function loci. A generic member assertion alone does not give the uniformity in φ or every partition here. The generic projective-support/nonreduced-weight statements have not been certified for priority.
* This theorem does not imply SLP on every Z of a given length or for all Gorenstein algebras. It is independent in scope from the fixed curvilinear-point theorem and all mixed partitions with a component of length ≥8 on the ternary septic. It says nothing about smoothability limits without the properness and explicit specialization argument above.
