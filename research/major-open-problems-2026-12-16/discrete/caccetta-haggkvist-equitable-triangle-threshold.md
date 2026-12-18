# Caccetta–Häggkvist triangles with two equitable types, and with dense equitable cross blocks

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

**Theorem.** Let \(D\) be a nonempty finite oriented graph partitioned into nonempty cells \(V_1,\dots,V_k\), and assume that on each cell the number of outgoing and incoming neighbors in each other cell (and in itself) is constant, independently of the vertex. Assign positive weights constant per cell. Assume every vertex has outgoing neighbor weight at least one third of the total weight. Then there is a directed triangle whenever either:
1. \(k\le2\), with no other condition on densities or group action; or
2. \(k\) is arbitrary and every directional cross density is at least \(1/3\), i.e. each vertex in \(V_i\) has at least \(|V_j|/3\) outgoing neighbors in \(V_j\) for all distinct \(i,j\).

This includes every orientation with an automorphism subgroup having at most two orbits (arbitrary group, orbit sizes and constant positive weights), and also equitable graphs with no such symmetry. It proves the sharp triangle instance of Caccetta–Häggkvist on these classes, not other girth thresholds or the unrestricted conjecture. The [independent abelian two-orbit proof and asymptotic sharpness example](caccetta-haggkvist-abelian-two-orbits.md) do not use the new Seymour theorem.

## 1. Quotient of the weighted non-neighbor inequality

Write \(n_i=|V_i|\). Let \(p_{ij}\) be the number of outgoing neighbors in \(V_j\) of a vertex in \(V_i\), divided by \(n_j\). Equitability in both directions plus counting arcs shows that the corresponding incoming proportion from \(V_j\) is \(p_{ji}\): both compute the number of arcs \(V_j\to V_i\) divided by \(n_i n_j\). In particular the induced graph on \(V_i\) is regular in both directions with common in/outdegree \(n_i p_{ii}\). Write \(N_{ij}=p_{ij}-1/3\), and let \(X_i\) be the total original weight of cell \(V_i\). The degree hypothesis reads \(NX\ge0\) with \(X>0\).

We use [OpenAI, *A proof of Seymour's second-neighborhood conjecture*, September 23, 2026, Theorem 1.1 and Corollary 5.1(i)](https://mathcommunity.github.io/oai-math-revised/papers/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026/paper.pdf). For any nonnegative vertex weighting it provides a vertex of second out-neighbor weight at least first out-neighbor weight, where the second neighborhood excludes the first. The **unweighted imported theorem** has a Lean formalization; no Lean claim is made for the present corollary. If desired, its weighted use here follows directly from the unweighted theorem by positive rational approximation of any hypothesized strict failure and replacing each vertex by an independent twin set with multiplicity proportional to its approximated weight. There are no two-cycles, so a path of length two cannot return to the original vertex, ensuring the resulting first and second sets have precisely the claimed multiplicities.

Assume for contradiction there is no triangle. Then \(N_2^+(v)\) is disjoint from \(v,N_1^+(v),N_1^-(v)\). For any alternate positive cell weights \(Y_i\) (so each member of \(V_i\) has weight \(Y_i/n_i\)), the weight of \(N_2^+(v)\) less the weight of \(N_1^+(v)\), for \(v\in V_i\), is at most
\[
 \sum_j (1-2p_{ij}-p_{ji})Y_j -Y_i/n_i
 =-(2N+N^\top)Y\big|_i-Y_i/n_i .
 \tag{1}
\]
The negative self term is essential to the exact threshold. Thus it suffices to find \(Y>0\) with \((2N+N^\top)Y\ge0\), as (1) would then be strictly negative for every vertex.

## 2. A positive-matrix certificate allowing arbitrarily many cells

Suppose \(N_{ij}\ge0\) for distinct \(i,j\). Split the indices into the weak components of the directed positive off-diagonal support of \(N\), so that \(N\) is block diagonal accordingly. On each block choose \(c>0\) making \(A=N+cI\) nonnegative. Since \(NX\ge0\) and \(X>0\), \(AX\ge cX\) on the block and \(\rho(A)\ge c\) by Perron–Frobenius (also for reducible \(A\)). By Levinger's spectral-radius inequality for the combination \((2A+A^\top)/3\), its spectral radius is at least \(\rho(A)\); for a reducible nonnegative \(A\) this follows by adding a vanishing positive matrix and continuity if needed. This inequality is the positive-matrix theorem proved in [Fiedler, *Numerical range of matrices and Levinger's theorem*, LAA 220 (1995)](https://doi.org/10.1016/0024-3795(94)00073-M), and also stated in [Altenberg–Cohen, LAA 614 (2021), §1.1](https://arxiv.org/pdf/2007.02618#page=2). The matrix \(2A+A^\top\) is irreducible on each weak component: each original off-diagonal positive entry gives a pair of opposite positive entries in it. Its strictly positive Perron vector \(Y\) therefore has
\[
 (2N+N^\top)Y=(\rho(2A+A^\top)-3c)Y\ge0
\]
on that block. Concatenate such vectors, including scalar blocks, proving the claim by (1).

For \(k=1\) the off-diagonal condition is empty. For \(k=2\) it follows from the hypotheses under triangle-freeness: in each regular induced cell weighted Seymour with equal weights gives \(n_i-1\ge3n_i p_{ii}\). Consequently \(\alpha_i=1/3-p_{ii}>0\). The two equations \(NX\ge0\) now imply \(N_{12}\ge\alpha_1 X_1/X_2>0\) and \(N_{21}\ge\alpha_2 X_2/X_1>0\). This proves case 1 and also explains why an assumption on cross densities is unnecessary with exactly two cells.

An equivalent spectral-free certificate in the two-cell case is to write \(P=p_{12}-1/3\), \(Q=p_{21}-1/3\), \(\alpha=\alpha_1,\beta=\alpha_2\). Then \(PQ\ge\alpha\beta\) and \((2P+Q)(P+2Q)\ge 9PQ\). The product strictly exceeds \((3\alpha-1/n_1)(3\beta-1/n_2)\), the latter having nonnegative factors. Choose \(Y_1/Y_2>0\) strictly between \((3\beta-1/n_2)/(P+2Q)\) and \((2P+Q)/(3\alpha-1/n_1)\), interpreting the upper endpoint as infinity when its denominator is zero. Both right sides of (1) are then negative. This is independent confirmation of the endpoint constant and the unequal-weight formulation.

## Priority and scope

[Davis's deficient-vertex equality case](https://itsdavis.com/solved-conjectures/results/caccetta-haggkvist/proof/) likewise uses the weighted second-neighborhood theorem and triangle-free disjointness, but concerns an indegree-deficiency support under different hypotheses. It does not give the equitable reweighting result here.

Caccetta–Häggkvist was posed in *On minimal digraphs with given girth*, Congressus Numerantium 21 (1978), 181–187. The September Seymour paper's Corollary 6.1 gives a triangle if minimum **in-degree and out-degree** both meet the one-third threshold, and gives the diregular case; neither requires or establishes our outdegree-only equitable statement. In example families with two types an entire cell may have normalized indegree below one third; the reweighting in (1) is different from assuming a global indegree bound. The classical vertex-transitive theorem of Hamidoune is one type only. Recent cyclic-layer work requires only forward arcs between layers, whereas here each cell and both directions between cells can contain arcs. Searches of primary literature, including equitable/outregular/biregular and two-orbit variants, did not locate this conclusion. The general Caccetta–Häggkvist conjecture remains open; in particular, for three or more types the proof makes no assertion without the cross-density condition.
