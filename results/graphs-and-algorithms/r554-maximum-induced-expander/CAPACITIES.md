# Capacitated inputs and the row convention

This is a scope extension of the square-root rounding argument, not another gap example. It states a specific weighted formulation; it does not attribute this exact formulation on irregular weighted graphs to Oveis Gharan–Rezaei. The inputs below are feasible data, not the output of an assumed exact SDP solver.

## 1. Weighted relaxation

Take an undirected graph with positive rational edge capacities $c_e$ (combine parallel edges and discard zero edges and loops), weighted degrees $d_i=\sum_{e\ni i}c_e$, and $\Delta=\max_i d_i>0$. For $2\le s=\delta n\le n$, the objective on $B$ uses the ordinary induced Laplacian
$$
 L_{c[B]}=\sum_{e=ij,\ i,j\in B}c_e L_{ij},
 \qquad L_{ij}=(e_i-e_j)(e_i-e_j)^*
$$
acting only on the coordinates in $B$ with counting measure. The supplied witness has $\lambda>0$, symmetric nonnegative pair demands $y$, nonnegative edge weights $x$ not identically zero, and vertex capacities $z$ satisfying
$$
 \sum_{ij\in E}x_{ij}L_{ij}\succeq\lambda\sum_{i<j}y_{ij}L_{ij},
 \qquad p_i=\sum_j y_{ij}\ge z_i\ge\max_{e\ni i}\frac{x_e}{c_e},
 \qquad s y_{ij}\le p_i.                                           \tag{1}
$$
Empty maxima are zero. Thus $x_e$ already includes the capacity, and it is the **fraction** $x_e/c_e$ that replaces the occurrence of $x_e$ in [Oveis Gharan–Rezaei, (5)](https://arxiv.org/pdf/1511.02786#page=5). Equivalently one can name these fractions as variables and put $\sum c_e(x_e/c_e)L_e$ in the PSD comparison. For unit capacities the canonical choice $z_i=\max_{e\ni i}x_e$ gives their original row comparison. Allowing the vertex variable between that maximum and $p_i$ does not change feasibility without any further constraint.

Optionally require a specified $h^*\ge0$ and
$$
 \sum_i d_i z_i-2\sum_e x_e \le h^*\sum_i z_i.                      \tag{2}
$$
Here $z_i$ are supplied as variables, so (2) is linear; replacing them by their lower bounds need not preserve (2) on an irregular graph with some $d_i<h^*$. In the regular case $d_i=\Delta$ and $0\le h^*\le\Delta$, decreasing $z$ to the canonical maxima preserves (2). With unit capacities this is exactly the additional constraint of [SDP 2, (7)](https://arxiv.org/pdf/1511.02786#page=6).

As usual the matrix convention is unordered demands, allowing diagonal demands satisfying the same spread constraint. Every set $B$ with $|B|\ge s$ and positive induced gap has a witness at that gap: choose $x_e=c_e$ on its internal edges and zero elsewhere, $z_i=1$ on $B$ and zero elsewhere, and $y_{ij}=1/|B|$ on $B\times B$ and zero elsewhere. Its left side in (2) is exactly the total capacity across the boundary. Thus (2) is valid if that boundary is at most $h^*|B|$. The rounding bound below also works if diagonal demands are forbidden, or if the right matrix sum counts both orientations.

## 2. Rounding

Put
$$
 P=\sum_i p_i>0,\qquad
 H_x=\frac{\sum_i d_i z_i-2\sum_e x_e}{P}.
$$
Then $0\le H_x\le\Delta$ and under (2) also $H_x\le h^*$. In deterministic polynomial bit complexity in the graph and rational witness, one can return $B$ with
$$
 |B|\ge\max(2,3s/8),\qquad
 \lambda_2(L_{c[B]})\ge
 \frac{c_0\lambda}{(1+\log(1/\delta))^2}
         \exp(-C_0\sqrt{H_x/\lambda})
$$
for absolute constants $c_0,C_0>0$. As in the unweighted theorem there is no output boundary guarantee.

To prove it, the diagonal comparison from (1) gives $p_i>0$ if and only if $z_i>0$, since $p_i-y_{ii}\ge p_i/2$ and $\sum_{e\ni i} x_e\le d_i z_i$. Moreover
$$
 H_xP=\sum_{ij\in E}\big[c_{ij}(z_i+z_j)-2x_{ij}\big]
     \ge\sum_{ij\in E} c_{ij}|z_i-z_j|.
$$
Use the continuous dyadic scale $\ell(u)=j+u/2^j-1$, $j=\lfloor\log_2 u\rfloor$, and tents of width $W=\max(1,\lceil200\sqrt{H_x/\lambda}\rceil)$ as in [the boundary-sensitive SDP 2 proof](SDP2-BOUNDARY.md). On every positive-$x$ edge
$$
 x_{ij}(\ell(z_i)-\ell(z_j))^2
    \le4c_{ij}|z_i-z_j| ,
$$
since $\ell'(u)\le2/u$ on its linear pieces and $\log^2 r\le r-1$ for $r\ge1$. The tent transition energy with weights $x$ is thus at most $16H_xP/W^2$. The within-window density factor is again at most $2^{2W+1}$.

In [the square-root rounding argument](SQRT-ROUNDING.md), §§2–4, replace every induced energy by its capacity-weighted version $\sum_{ij\in E(A)} c_{ij}\|F_i-F_j\|^2$. All uses of the common-prefix bound, sign projection expectation, and threshold contribution are either pointwise on edges or sums with nonnegative coefficients, so every inequality survives with the same constants. The size balances, four-wise seed family, prescribed masses $p_i$ on assigned vertices and the local margins do not change. The final demand energy is still at least $P/64$. The only further comparison needed in a window $A$ is $x_{ij}\le c_{ij}\max_{i\in A}z_i$ for internal edges. Hence if $\gamma$ is the largest recorded quotient (zero if none),
$$
 \frac{\lambda P}{64}\le
 \left(32H_x/W^2+C\gamma\,J^2 2^{2W}\right)P,
 \qquad J=10^{18}(1+\lceil\log_2(n/s)\rceil)
$$
for an absolute $C$. The first term is less than $\lambda/128$; taking the recorded set with maximum quotient gives the result.

For the bit implementation, a disconnected induced graph again gives an exact rational zero-sum contrast. In a connected induced set of $m\ge2$ vertices, let $c_-,c_+$ be the smallest and largest positive internal capacities. Its gap lies in $[c_-/m^2,m c_+]$: use a path from a minimum to a maximum of a centered unit vector for the lower bound, and compare with the complete graph at capacity $c_+$ for the upper. Starting at $c_-/(2m^2)$, double the rational spectral test threshold until the first failure, in at most $O(1+\log m+\log(c_+/c_-))$ steps. Each test uses rational congruence on the zero-sum subspace with a negative witness on failure, as in §7 of the companion. Clearing denominators uses only the sum of the input bit lengths; minors of the cleared matrices and the back substitutions have polynomial bit length. The resulting induced witness quotient is between the gap and twice the gap. At size two the exact gap is twice the sole edge capacity, or zero. Each witness depends only on the original induced capacities, so there is no iterative precision growth in the spectral tests. All subsequent load sums, projections, quadratic threshold means, dyadic scales and comparisons have polynomial bit length exactly as in the unweighted proof.
