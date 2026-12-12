# The local parameter of the folded cube has order two-thirds

**Research draft, 12 December 2026.** In the notation of [Lü and Ye, Theorem 2.3 and Question 7.2](https://arxiv.org/abs/2012.00396v2), we propose
$$
\varphi(F_n)=\Theta(n^{2/3}).
$$
This determines the order in both parities. It leaves the precise even-to-odd ratio open. The [companion proof](../r130-folded-cube-measurements/PROOF.md) treats the two global parameters.

Fix the base vertex represented by the all-positive sign vector. By transitivity we can use this base throughout. Append it as an extra row to a family of sign queries. A family works if the readings $|Ax|$ on $x\in\{-1,1\}^n$, given up to a common additive constant, determine the reading on the base row. This is equivalent to the definition because the distance for row $a$ is $(n-|a\cdot x|)/2$. In particular two inputs whose absolute reading vectors differ by a nonzero constant on **all** rows including the base certify failure.

## Lower bound by rounding a segment of a zonotope

Let $A$ have $k$ rows including the base and write $a_i$ for its columns. In its $d$-dimensional row space $E\subset\mathbb R^n$ put
$$
s_i=\sup_{0\ne w\in E}|w_i|/\|w\|_1 .
$$
Then $\sum s_i\le d$. Indeed take a basis $w_1,\ldots,w_d$ maximizing the absolute determinant in fixed coordinates among vectors of $\ell_1$ norm at most one. By replacement of one basis vector, each coefficient of any unit vector is at most one in modulus. Thus $s_i\le\sum_j |(w_j)_i|$.

Choose $i$ with $s_i\le k/n$. For every $u\in\mathbb R^k$ this yields
$$
(n/k-1)|u\cdot a_i|\le\sum_{j\ne i}|u\cdot a_j|.
$$
The right side is the support function of the sum of the segments $[-a_j,a_j]$ over $j\ne i$. By separation there are $z_j\in[-1,1]$ satisfying
$$
\sum_{j\ne i}z_j a_j=(n/k-1)a_i .
$$

We can round these coefficients to signs with error at most $C\sqrt{k}$ in each row, for an absolute $C$. Here are details of this standard linear discrepancy step. At a vertex of the box intersected with these equalities at most $k$ coordinates are strictly between the endpoints, since any more would allow a nonzero dependence perturbing them in both directions. On the remaining at most $k$ columns, every subset admits signs with row sums bounded by $C_0\sqrt k$ by [Spencer's six standard deviations theorem](https://doi.org/10.1090/S0002-9947-1985-0784009-0) for $k$ sets on $k$ points. For a sign matrix, apply the set theorem to the positive entries of each row and to the full ground set, padding by empty sets or dummy elements to $k+1$ and using twice the positive sum minus the total. Rescale the remaining coefficients to $[0,1]$ and approximate by dyadics. Round successively from denominator $2^j$ to $2^{j-1}$ by signing just the odd numerators. The errors sum to at most $C_0\sqrt k\sum_{j\ge1}2^{-j}$. Rescale back and pass to a constant subsequence of the finitely many signed outputs.

If $n/k-1>C\sqrt k+1$, every coordinate of the rounded sum has magnitude greater than one and the sign of the corresponding entry of $a_i$. Completing the input by $+1$ or $-1$ on coordinate $i$ changes every absolute reading by exactly two, with the same orientation. The family fails. This gives $k=\Omega(n^{2/3})$.

## Upper bound with no logarithmic loss

Use the odd blocks and the constant-probability estimate of [Section 1 of the companion](../r130-folded-cube-measurements/PROOF.md#1-removing-the-offset). There are $r=\lceil10n^{2/3}\rceil$ blocks, and for any two feasible profiles $u,v$ and nonzero shift $h$, the set
$$
D(u,v,h)=\{z\in\{-1,1\}^r:|z\cdot u|-|z\cdot v|\ne h\}
$$
has uniform measure at least an absolute $\epsilon>0$. We show $O(r)$ queries hit all these sets.

On any $M$ query points, the number of distinct incidence patterns of $D$ is at most $(C_1 M/d)^d$ for $M\ge d=2r+1$. Indeed the parameters $u,v,h$ lie in dimension $d$. For each query it suffices to know the signs, including zeros, of the two dot products and the four forms $\pm z\cdot u\pm z\cdot v-h$. The total number of faces of $6M$ hyperplanes in dimension $d$ is at most $\sum_{i=0}^d 2^i\binom{6M}i$. This follows by adding one hyperplane at a time, as each old face split into three contributes at most two new faces per face of the induced arrangement. The binomial sum gives the bound.

For completeness take two independent batches of $N$ random queries. If the first misses any set, select such a set from the finite family. With conditional probability at least $1/2$ the second batch hits it at least $\epsilon N/2$ times by a binomial tail bound for large $N$. Conversely, pool both batches and randomly split them into equal halves. Conditional on the pool, any incidence pattern with at least $\epsilon N/2$ hits has probability at most $2^{-\epsilon N/2}$ of putting them all in the second half. Thus the failure probability is at most
$$
2(2C_1N/d)^d 2^{-\epsilon N/2}<1
$$
for $N$ a sufficiently large constant multiple of $d$. The selected queries rule out every nonzero shift. Adding the base row if needed proves the upper bound.

The ingredients are classical maximal-determinant bases, discrepancy rounding and the double-sampling argument for epsilon nets. The proposed application to the local folded-cube question uses the fact that changing a single input bit can imitate a constant offset after rounding.
