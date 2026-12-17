# Bounded relative order at a fixed attachment budget, and bounded high-density exponent

**Deterministic theorem.** Fix \(d\ge2\). Restrict the integer top boundary to a nonempty family \(S\) of \(s\) selected \(d\)-vertex facet rows, and ignore zero columns. Assume each touched top column meets at least two selected rows, the rows are connected through touched top columns, and the relative matrix has full rational row rank. Write \(v=|V(S)|\), \(h=s-v+d-1\), and
\[
                        B_d(h)=hd\binom{(h+1)(d-1)}d .
\]
Then the relative cokernel is finite and
\[
                        |\operatorname{coker}A_S|
                              \le 2^h(d+1)^{B_d(h)}.            \tag{1}
\]
The important point is independence from \(s\) and \(v\) at fixed \(d,h\). This handles every budget, not just the previously classified elementary-two budgets \(h\le2\).

**Random corollary.** For each fixed \(d\ge3\), at every sufficiently large fixed \(c\), the actual integral \(H_{d-1}\) torsion in \(Y_d(n,c/n)\) has, with probability \(1-O_{d,c}(1/n)\), all cyclic prime-power factors of order at most
\[
       M_d=2^{d-1}(d+1)^{
                          d(d-1)\binom{d(d-1)}d}.
\]
In particular only primes \(\le M_d\) can occur, and the **whole** group's exponent divides \(\operatorname{lcm}(1,2,\ldots,M_d)\). This bounds the prime-power orders, not the total number of factors or the order of the group. The density is fixed as \(n\to\infty\), and there is no assertion at onset or about the optimal bound \(M_d\).

## 1. A fixed budget bounds branch columns

Order the rows in a connected traversal, so every added row shares a ridge of \(d-1\) vertices with a previous row. Each step adds zero or one vertex; the number of zero steps is exactly \(h\). Order the original labels by their appearance (with arbitrary order within the initial row), and form their graph by including all pairs lying in some selected facet row.

An ear that adds a fresh label puts in exactly \(d-1\) edges to earlier labels, namely to its old ridge. It adds **no** edges between earlier labels: the old ridge already belongs to one earlier row and is a clique. A zero step adds old-old edges only; for each of its \(d\) labels it can contribute at most \(d-1\) new neighbors. Thus a label outside the union of the zero rows has at most \(d-1\) backwards neighbors in the **final** label graph, and every label has at most \((h+1)(d-1)\). The initial \(d\) labels satisfy the same bound, since they started as one clique. The union of the zero rows contains at most \(hd\) labels.

If a top has at least three supported facets, its \(d+1\) labels form a clique in this graph. Indeed out of three distinct omissions of a label, at most two can omit an endpoint of any given pair. Such a **branch** top's latest label therefore has at least \(d\) backwards neighbors. It must occur in a zero row by the preceding accounting; once that label is given, the top is specified by choosing \(d\) of its backwards neighbors. Distinct tops are distinct subsets. Consequently the number of branch columns is at most \(B_d(h)\).

## 2. Compress the pair graph and charge unbalanced pieces to the same budget

All other touched columns impose a signed pair relation on two selected rows. Take their signed graph on \(S\), including isolated vertices, and eliminate along a spanning tree of each component using its unit relations. After these operations each component has one remaining generator. A component with inconsistent signs has a remaining relation \(2z=0\) (and all other remaining pair relations are zero or this relation up to sign); call it unbalanced. Otherwise it has no remaining pair relation.

Let \(S_i\) be the row sets of the pair components and \(h_i=|S_i|-|V(S_i)|+d-1\). Each \(S_i\) is ridge-connected, so \(h_i\ge0\). If \(h_i=0\), it admits a row traversal in which every addition is an ear. Orient a new row to agree with earlier rows along its sole old ridge, if it meets any there. Earlier rows on that ridge already agree by induction, and there is no other ridge on which a new agreement is needed. By the integer boundary-of-boundary signs, agreeing induced orientations on their common ridge turn a two-entry boundary column into a difference of the corresponding row generators. This makes the whole pair component balanced. Hence every unbalanced component has \(h_i\ge1\).

The component budgets add as a lower bound. Contract the pair components in the connected row-adjacency graph using all touched top columns. The contraction is connected; intercomponent adjacencies can only come from branch columns. Order the contracted vertices so that each next component has a row adjacent through one such top to an earlier component. The two rows share a \((d-1)\)-vertex ridge, hence \(V(S_i)\) intersects the previous label union in at least \(d-1\) labels. For disjoint row sets adjoining \(S_i\), the increase in \(s-v+d-1\) is exactly \(h_i+|V(S_i)\cap V(\mathrm{previous})|-(d-1)\), at least \(h_i\). It follows that \(h\ge\sum_i h_i\), and in particular the number \(E\) of unbalanced pair components is at most \(h\).

Let \(B\) be the number of balanced pair components. After the unit eliminations the compressed presentation has \(E+B\) generators, with the relations \(2z_i=0\) on the \(E\) unbalanced coordinates and the branch relations. Since the relative cokernel has full rational row rank, the projected branch columns have rank \(B\) on the balanced coordinates: choose \(B\) of them giving a square nonsingular projected matrix \(Q\). Each such column has \(\ell_1\)-norm at most \(d+1\), even after collecting signed contributions from originally distinct rows of the same pair component. Hadamard gives \(|\det Q|\le (d+1)^B\). Keeping only those \(B\) branches and the \(E\) relations \(2z_i\) gives a finite quotient of the presentation's generator lattice of order \(2^E|\det Q|\) by block triangularity. The actual relative group is a quotient of that finite group, so its order is at most \(2^h(d+1)^{B_d(h)}\), since \(B\) does not exceed the number of branch columns. This proves (1).

## 3. Use the high-density marked bound without a normalized-rank theorem

Use just the primitive-prime-power certificate estimate (2) in the [fixed high-density rank manuscript](linial-meshulam-fixed-high-density-all-d-rank.md), not its leading-rank conclusion or any rational-shadow theorem. At fixed sufficiently large \(c\) the rate there satisfies \(\rho_d(c)<1\). With \(m=d+1\), its joint first moment over all support sizes and prime powers is \(O_{d,c}(n^{-1})\) for minimum primitive detector supports that have \(d+f-v\ge d+1\); here \(f\) counts **all** sampled top columns touching the support. Thus with probability \(1-O_{d,c}(1/n)\) every such detector has \(f\le v\). Minimum support gives full rational relative row rank \(s\le f\) and row connectivity as in that proof. Therefore \(h=s-v+d-1\le d-1\).

If an invariant factor of the original torsion has \(p\)-primary order at least \(p^k\), the torsion splits off the finitely generated boundary cokernel, so there is a homomorphism to \(\mathbb Z/p^k\) evaluating by a unit on some torsion element. Minimize its support while preserving this property. Its restriction factors through the relative row cokernel using all touched columns, and still evaluates by a unit on the projected torsion element. Thus \(p^k\) divides the order of that relative cokernel. By (1), monotonicity of its bound in \(h\), and \(h\le d-1\), this order is at most \(M_d\). The exception probability was already joint over all prime powers. This gives the asserted bounded prime-power factors and their least-common-multiple exponent bound, without the basis-cap or validation parts of the fixed-density rank proof.


## 4. The whole later process, and a uniform weighted log defect

The same bounded-exponent conclusion holds **simultaneously** at all realized states of the independent uniform birth process with \(np\ge C'_d\), still with failure \(O_d(n^{-1})\), for a sufficiently large fixed \(C'_d\). There is also the high-density process bound
\[
  \mathbb E\sup_{np\ge C'_d}
      \left(\log|T_n(p)|-
                \dim_{\mathbb F_2}(T_n(p)/2T_n(p))\log 2\right)
                                      =O_d(n^{d-4}).             \tag{2}
\]
Here \(T_n(p)\) is the actual integral codimension-one torsion. This strengthens the fixed-density arithmetic error, not the leading-rank claim, and says nothing on the remaining supercritical interval below this large cutoff.

Take \(C'_d\) a sufficiently large integer, and cover scaled densities by unit cells \([\ell,b]\) with \(\ell\ge C'_d,\ b=\min(\ell+1,n)\) and \(\ell<n\). If at any time in a cell a primitive minimum detector has \(m\) available marks, its required faces have appeared by \(b/n\), and its gauge-forbidden faces have not appeared at \(\ell/n\). For each labeled certificate these are disjoint face labels, so use \(b/n\) for the presence factors and \(e^{-\ell s/(d+1)}\) for absence. The same rooted tree and unmarked basis-extra count as the homogeneous estimate now uses \(b\) throughout its presence factors, with auxiliary variable \(u=[b(2^d-1/2)]^{-1}\). The root costs \(n^d\), a repeat saves \(1/n\) times a fixed polynomial in \(s\), and a marked extra costs \(b/n\) times its \(O_d(s^2)\) old-label choices. The bounded number of ways to select the marked kinds gives an overall factor at most \((1+b)^m\) times a polynomial in \(s\) with coefficients depending only on \(d,m\). A marked extra belonging to the rational basis leaves a factor \(u^{j_0}\le1\) after summing the unmarked basis extras; any marked extra outside the basis just pays its one recorded presence. The Smith/Hadamard bound for candidate primitive prime powers and coefficients is unchanged. In particular no additional density-dependent prefactor is hidden in the weighted tree:
\[
  \mathbb E\!\left[\text{sum of support sizes of counted codes on }[\ell,b]\right]
  \ \le C_{d,m} n^{d-m}(1+b)^m
       \sum_{s\ge1}\operatorname{poly}_{d,m}(s)\,
      \left[\sqrt{d+1}\,e b(2^d-\tfrac12)e^{-\ell/(d+1)}\right]^s.   \tag{3}
\]
This code count permits all choices of support and basis compatible with the endpoint conditions, not a basis selected at one deterministic time. Incompatible required/forbidden labels are discarded before relaxing the enumeration.

Choose the cutoff so the bracketed rate is uniformly below \(1/2\). The sum over \(s\) in (3) is then bounded by a constant times the rate; summing the resulting \((1+b)^{m+1}e^{-\ell/(d+1)}\) over all unit cells, even to infinity, gives a finite constant. Thus the **total across cells** of these weighted certificate counts has expectation \(O_{d,m}(n^{d-m})\). For \(m=d+1\) this excludes with failure \(O_d(1/n)\) every detector having \(f>v\) at any realized later time. The deterministic bound then implies in every state the same \(M_d\) bound and least-common-multiple exponent as in §3.

For (2), use \(m=4\), by the [elementary-two relative theorem at budget two](linial-meshulam-relative-exponent-two-all-d.md): any minimum primitive detector for an odd prime power or \(2^k\) with \(k\ge2\) must have \(f\ge v-d+4\). Fix any one state in a cell. In each prime-and-power layer, reductions of the minimum primitive detectors span the reduced character space by the annihilator argument; a fixed support contributes through its **actual** relative group on all touched columns in this state. Summed over the arithmetic layers with weights \(\log p\), each distinct support \(S\) contributes at most the log-order of that finite relative group, bounded by \(O_d(|S|)\) using any full rational basis in the state and Hadamard. Thus the log defect at that state is bounded by the sum of those charges for distinct exceptional minimum supports. Each of these supports is witnessed by at least one code included in (3) for its cell. If the same support occurs at several times with different rational bases, no common basis is needed: the uniform charge \(O_d(|S|)\) holds at each state and the cell count includes every compatible basis. The sum of charges over all cells therefore dominates the supremum pointwise, and its expectation is \(O_d(n^{d-4})\) by (3). Nonleading mod-two certificates have no role in this defect bound and still can have only three marks.

The finite-matrix bound (1) also bounds just the torsion order without the full-row-rank hypothesis. After pair compression let \(R\) be the rank of the branch projections on balanced coordinates. Choose \(R\) independent projected branch columns and a nonsingular \(R\)-row minor on those coordinates. With all \(E\) unbalanced \(2z_i\)-rows and their \(E\) columns this is a maximal-rank minor of the compressed matrix (rank \(E+R\)). The Smith torsion order divides its determinant, bounded by \(2^h(d+1)^R\) as before. This observation is not needed for the random bounds, whose minimum detectors already give full row rank.

**Order of the defect.** The [addition-chain construction](linial-meshulam-addition-chain-torsion.md) for modulus 4 gives a subgroup isomorphic to \((\mathbb Z/4)^r\) with \(r=\Omega(n^{d-4})\) with high probability at each fixed supercritical density when \(d\ge5\). Each such generator contributes at least one unit of \(\log2\) to the log defect. Hence the exponent of \(n\) in (2) is sharp for \(d\ge5\) (use a fixed later density for the process supremum). In dimension four that construction yields a positive lower probability for every fixed number of such factors, not a with-high-probability lower bound.
