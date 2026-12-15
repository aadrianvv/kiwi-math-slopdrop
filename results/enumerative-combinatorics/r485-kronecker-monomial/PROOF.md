# A missing midpoint and NP-complete monomial support for Kronecker products

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r485.md). This is not peer review or formal verification.

Proposed proof. See the [scope and literature review](../../../review/reports/r485.md).

For partitions $\lambda,\mu$ of the same integer, set
$$
F_{\lambda,\mu}=s_\lambda*s_\mu
   =\sum_\nu g(\lambda,\mu,\nu)s_\nu ,
$$
the **internal** Kronecker product. A prime on a partition denotes transposition. A polynomial is SNP if every lattice point of the convex hull of its exponent vectors occurs.

**Theorem.**

1. Let $x=(21,19,16,14,12,6)$. In $F_{x',x}$, the monomials with exponent vectors
   $$
   (33,28,21,3,3),\qquad (31,30,21,5,1)
   $$
   occur, but their midpoint $(32,29,21,4,2)$ does not. This holds on any number of variables at least five, padding exponents with zeros. In particular, the degree-88 product is not SNP.
2. **KronMonomial**, deciding whether $[X^a]F_{\lambda,\mu}>0$, is NP-complete under polynomial-time many-one reductions, even in unary and for $\lambda=\mu'$. Hardness persists with the promise that $a$ is in the Newton polytope.

Part 1 refutes the conjecture in [Monical–Tokcan–Yong, Example 2.34 (2017 preprint)](https://arxiv.org/pdf/1703.02583v1#page=12), restated as Conjecture 1.3 of [Panova–Zhao](https://arxiv.org/pdf/2311.10276#page=2). Part 2 answers the [open problem in their published §7.2](https://escholarship.org/content/qt9dq590m9/qt9dq590m9.pdf?v=lg#page=27). They give special SNP cases, NP membership and reasons for doubting unrestricted SNP. We use the discrete-tomography mechanism behind [Ikenmeyer–Mulmuley–Walter (IMW), §§2–3](https://arxiv.org/pdf/1507.02955#page=16); their *Kronecker coefficient* hardness and its permutation X-ray source are prior results. The point here is that a complete **monomial face** can be read off by the same mechanism, without interference from other Schur constituents.

## 1. A matching face

Choose strictly increasing lists of real labels $r_1<\cdots<r_m$ and $c_1<\cdots<c_m$, and a strictly decreasing list $q_1>\cdots>q_d$. Consider triples $(i,j,k)\in[m]\times[m]\times[d]$ of cost
$$
r_i+c_j-q_k.
$$
Let $B$ be the set of all negative-cost triples and let $u,v,b$ be its three vectors of marginal counts. Put $x=u+\mathbf{1}$ and $y=v+\mathbf{1}$, partitions of $|B|+m$ because the cost increases along each index. Form a bipartite graph with edge $(i,j)$ of color $k$ whenever $r_i+c_j=q_k$. Write $h(M)$ for the vector of color counts of a perfect matching $M$.

**Face lemma.** Every exponent $z$ in $F_{x',y}(X_1,\ldots,X_d)$ satisfies
$$
 q\cdot z\le q\cdot b+\sum_i r_i+\sum_j c_j.
$$
The sum of the terms attaining equality, with coefficients, is exactly
$$
 X^b\sum_{M\ \mathrm{perfect}} X^{h(M)}. \tag{1}
$$

*Proof.* In alphabets $U,V$ of size $m$ and $X$ of size $d$, dual Cauchy gives
$$
 \prod_{i,j,k}(1+U_iV_jX_k)
   =\sum_{\alpha,\beta}s_\alpha(U)s_\beta(V)F_{\alpha',\beta}(X).
 \tag{2}
$$
Indeed apply dual Cauchy to $U$ and the product alphabet $VX$, then expand $s_{\alpha'}(VX)$ using the ordinary Kronecker coefficients. This single transpose is essential.

The coefficient of $U^xV^yX^z$ on the left counts subsets of triples with those three marginals. On the right it is
$$
 \sum_{\alpha,\beta} K_{\alpha,x} K_{\beta,y}
                         [X^z]F_{\alpha',\beta},
$$
with nonnegative summands including $[X^z]F_{x',y}$ with multiplier one. Every subset costs at least the sum of the negative costs
$r\cdot u+c\cdot v-q\cdot b$. Its cost at the prescribed marginals is $r\cdot x+c\cdot y-q\cdot z$, giving the inequality.

At equality, no term with $(\alpha,\beta)\ne(x,y)$ can contribute. Indeed the two Kostka factors require that $\alpha,\beta$ dominate $x,y$, respectively. If one comparison is strict then
$r\cdot\alpha+c\cdot\beta< r\cdot x+c\cdot y$ by summation by parts. A positive contribution would also give a term $U^\alpha V^\beta X^z$ in (2), below the absolute minimum cost. Thus the subset count equals the desired single monomial coefficient. Finally a subset of minimum cost contains every negative-cost triple, no positive-cost triple, and here exactly one zero-cost triple for each row and column. The color is unique on every allowed edge; this is precisely (1). $\square$

## 2. The hole

Use the lists
$$
 r=c=(0,1,2,3,4,6),\qquad q=(9,8,6,2,1).
$$
Counting pairs $r_i+c_j<q_k$ gives $b=(31,28,19,3,1)$, and counting by row or column gives $u=v=(20,18,15,13,11,5)$. Thus $x=y$ is as stated. In increasing row-label order, consider these two perfect matchings, written by their column labels:
$$
\begin{array}{c|c|c}
\text{columns}&\text{sorted sums}&h(M)\ \text{in }q\text{-order}\\\hline
(1,0,4,6,2,3)&(1,1,6,6,9,9)&(2,0,2,0,2)\\
(6,1,0,3,4,2)&(2,2,6,6,8,8)&(0,2,2,2,0)
\end{array}
$$
Adding $b$ gives the two exponents in the theorem. Their midpoint would require exactly one edge of sum $1$. But the row and the column labeled $1$ each have only the neighbors $0,1$. They must be paired to each other or must both be paired with the opposite $0$, giving zero or two edges of sum $1$. This excludes the midpoint by (1), since the exposing equation is affine.

Specializing extra variables to zero preserves coefficients on the first five variables, proving the assertion for all larger alphabets. In particular one may use enough variables for both input partitions to fit.

## 3. Complexity

For membership recall the formula used by Panova–Zhao,
$$
 [X^a]F_{\lambda,\mu}
 =\sum_{\rho_i\vdash a_i}\!
 c^\lambda_{\rho_1,\ldots,\rho_k}\,
 c^\mu_{\rho_1,\ldots,\rho_k}.
$$
Indeed this coefficient is the inner product of the product character with the character induced from the trivial representation of the Young subgroup of block sizes $a_i$. Restrict both representations to that subgroup and use the Littlewood–Richardson rule. Two chains of LR tableaux with common sequence of contents give a unary NP certificate. For binary entries in explicit lists one may use row counts of each letter instead of writing the boxes. All intermediate shapes and contents in a positive chain have at most the final shape's number of rows. Rows are weakly increasing, so the counts give row intervals; column strictness is checked on overlaps between adjacent rows, and the reverse-row-reading ballot inequalities at the ends of constant-letter runs. All these operations take polynomial bit time.

For hardness take the following permutation X-ray problem. Given $m$ and nonnegative integer counts $D_s$ for $0\le s\le 2m-2$, with
$$
 \sum_s D_s=m,\qquad \sum_s sD_s=m(m-1),
$$
decide whether some permutation $\pi$ of $\{0,\ldots,m-1\}$ has exactly $D_s$ indices $i$ with $i+\pi(i)=s$. This is the NP-hard unary family of [IMW, (3.6) and Theorem 3.7](https://arxiv.org/pdf/1507.02955#page=19), from [Brunetti–Del Lungo–Gérard, §3](https://www.sciencedirect.com/science/article/pii/S0024379501004372). See also the direct permutation formulation in [Brunetti–Del Lungo–Gritzmann–de Vries, Theorem 2](https://pure.rug.nl/ws/portalfiles/portal/177726331/On_the_reconstruction_of_binary_and_permutation_matrices_under_binary_.pdf#page=8). To spell out the equivalence, set their $r=m-1$. The full simplex with coordinate sum $<2r$ is forced, all remaining points lie on the layer of sum $2r$ by minimal total index sum, and two residual marginals are the indicator lists of $0,\ldots,r$. Thus the remaining points are exactly $(2r-i-\pi(i),i,\pi(i))$, whose first marginal is the reversed count list required in (3.6). Equivalently, fill the simplex and add any such permutation.

Apply the lemma with
$$
 r=c=(0,1,\ldots,m-1),\qquad q=(2m-2,2m-3,\ldots,0).
$$
Here $x=y$ and the graph is complete. Take $a=b+(D_{2m-2},\ldots,D_0)$. Its dot product with $q$ attains the bound by the two displayed conditions. Hence its monomial coefficient in $F_{x',x}$ is exactly the number of realizing permutations, giving the reduction. The boxes have polynomial volume $m^2(2m-1)$, so the partitions, their transposes and exponents have polynomial unary size. Pad all input lists with zeros to a common length if needed.

Finally, to land within the promised Newton polytope, first test by rational linear programming whether a doubly stochastic matrix $(p_{ij})_{0\le i,j<m}$ has anti-diagonal sums $\sum_{i+j=s}p_{ij}=D_s$. If not, the original answer is no; send it to the fixed midpoint no-instance of §2. If so, Birkhoff–von Neumann expresses this matrix as a convex combination of permutation matrices. Their color counts give exactly the prescribed vector after taking that combination, so (1) places $a$ in the convex hull of the support. The yes/no answer is unchanged. This last reduction establishes hardness with the stated promise; it requires no general algorithm for Kronecker Newton-polytope membership. $\square$
