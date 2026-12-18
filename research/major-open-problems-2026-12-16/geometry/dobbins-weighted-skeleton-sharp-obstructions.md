# Sharp individual weights and uniform rigidity for weighted barycenters in polytope skeleta

For a convex polytope \(P\), let \(P^{(k)}\) denote the union of its faces of dimension at most \(k\). [Dobbins, Invent. Math. 2015, §1](https://arxiv.org/abs/1312.4411) asked for the weighted version of his theorem on barycenters of points in a skeleton. The problem with possibly different skeleton dimensions and weights is [Blagojević–Frick–Ziegler, Problem 3](https://arxiv.org/html/1411.4417v2). [Dobbins–Frick, *Barycenters of points in polytope skeleta*, §3](https://arxiv.org/html/1809.01613v1) define \(\Lambda(n,k)\) as the positive normalized weights for which \(\sum_i\lambda_i x_i\), \(x_i\in P^{(k)}\), gives every point of every \(nk\)-polytope \(P\). Their Theorem 3.3 bounds each \(\lambda_i\le(k+1)/(nk+1)\), and their Corollary 3.4 excludes each fixed unequal vector once \(k\) is sufficiently large depending on the vector. Here a product obstruction improves this to the uniform rigidity
\[
 \boxed{\quad \Lambda(n,k)=\{(1/n,\ldots,1/n)\}\qquad(k\ge n-1).\quad}
\]
We give the sharp underlying one-constrained-point result, the full two-point classification, and additional necessary joint inequalities. We do not characterize \(\Lambda(n,k)\) for \(1<k<n-1\), or all vectors for \(k=1\). Searches for the sharp coefficient, uniform rigidity, and product thresholds located no exact prior; the balanced theorem and its product-of-simplices obstructions are expressly credited below.

## 1. Sharp weight of one constrained point

For \(0\le k\le d\) put \(m=1+\lfloor d/(k+1)\rfloor\). The universal assertion
\[
 P=\lambda P^{(k)}+(1-\lambda)P\qquad\text{for every convex }d\text{-polytope }P
\]
holds if and only if \(0\le\lambda\le1/m\).

For sufficiency use [Dobbins–Frick Theorem 2.2](https://arxiv.org/html/1809.01613v1): writing \(d=mt+r\), \(0\le r<m\), every target point is the equally weighted mean of \(m-r\) points in \(t\)-faces and \(r\) points in \((t+1)\)-faces. Since \(d<m(k+1)\), we have \(t\le k\) and at least one point in \(P^{(k)}\). Combine the other points into one unconstrained point to obtain weight \(1/m\) at the constrained one, then decrease that weight by absorbing the difference into the unconstrained point using convexity. If \(m=1\), then \(k=d\) and this is immediate.

For necessity take \(P=(\Delta^{m-1})^{k+1}\times[0,1]^{d-(k+1)(m-1)}\) and the target equal to the product of the simplex barycenters and the cube center. A face of a Cartesian product is a product of faces, and dimensions add. Each point of \(P^{(k)}\) therefore projects to a vertex in at least one of the \(k+1\) simplex factors. The corresponding barycentric coordinate in that factor's target is \(1/m\), while the constrained summand contributes exactly \(\lambda\) there and every other contribution is nonnegative. Hence \(\lambda\le1/m\). This combines the balanced theorem with a product witness of the kind used for different purposes in Dobbins–Frick Proposition 2.3.

Grouping every other summand into the unrestricted one gives
\[
 \lambda_i\le\frac1{\,1+\lfloor nk/(k+1)\rfloor}\qquad(\lambda\in\Lambda(n,k)).
\]
For \(k\ge n-1\), the denominator is \(n\), so every weight is \(1/n\), and the equal vector is known by Dobbins. For \(k=1\), the maximum individual weight over \(\Lambda(n,1)\) is exactly \(1/(1+\lfloor n/2\rfloor)\): equality is attained by Dobbins–Frick Theorem 3.1 with its splitting parameter \(1\), one singleton group if \(n\) is odd or two singleton groups if \(n\ge4\) is even, and the remaining groups of size two. The \(n=2\) case is the already-known equal vector, and \(n=1\) is tautological. Sharpness here is for the maximum individual coordinate, not a classification of all weights.

## 2. Complete two-point classification

For positive weights \(\lambda,1-\lambda\), if both prescribed skeleta are all of \(P\), there is no restriction. If exactly one is proper, §1 gives the exact range for its weight. If both dimensions \(k_1,k_2<d\), the classification is
\[
 \lambda=\frac12,\qquad
 \min(k_1,k_2)\ge\lfloor d/2\rfloor,\qquad k_1+k_2\ge d.
\]
Indeed §1 in both coordinates gives that both weights are at most \(1/2\), and at weight \(1/2\) its same bound forces each dimension at least \(\lfloor d/2\rfloor\). When \(k_1+k_2<d\), each of the finitely many Minkowski sums of a face of dimension at most \(k_1\) and one of dimension at most \(k_2\) has dimension \(<d\), so these cannot cover \(P\). The sufficient conditions are precisely the balanced \(n=2\) cases of Dobbins–Frick Theorem 2.2 and enlargements of the skeleta; that balanced classification is prior. If one weight is zero, only the other point matters and its dimension budget must be \(d\) or higher.

## 3. Joint product obstruction: rigid number of heavier weights

Let \(\lambda_1\ge\cdots\ge\lambda_n>0\) be in \(\Lambda(n,k)\), \(k\ge1\). For any integer \(b\ge1\) with \(kb\le nk\), set \(h=nk-kb\). Then
\[
 (h+1)\lambda_j+\sum_{i<j}\lambda_i\le1
 \qquad\text{whenever }\lambda_j>1/(b+1).
\tag{1}
\]
Use \(P=(\Delta^b)^k\times\Delta^h\), with target the barycenter in each of the first \(k\) factors, and any desired probability vector \(z\) in the last. Any \(x_i\) of weight \(>1/(b+1)\) cannot project to a vertex in **any** of the first \(k\) factors, by the barycentric coordinate obstruction. Since \(\dim F_P(x_i)\le k\), its last coordinate must therefore be a vertex. Thus each such weight must fit wholly in a coordinate bin of capacity \(z_\ell\). If (1) fails, put \(S=\sum_{i<j}\lambda_i\), \(a=(1-S)/(h+1)\), and choose \(z=(S+a,a,\ldots,a)\). Then each of the first \(j\) weights is \(>a\), and would have to fit in the first bin, yet their sum \(S+\lambda_j>S+a\). This is impossible.

In particular \(b=n-1\) gives \(h=k\); if \(j\) weights exceed \(1/n\), the left side of (1) is strictly greater than \((k+j)/n\). Hence the number of larger-than-average coefficients is at most \(\max(0,n-k-1)\). The \(k=n-2\) regime permits at most one weight above \(1/n\), a coupled conclusion not implied by the individual coefficient bound.

## 4. Independent cube obstruction, exact on the cube

For the cube alone in the critical dimension \(d=nk\), \(k\ge1\), the exact criterion on normalized positive weights sorted as \(a_1\le\cdots\le a_n\) is
\[
 a_2=a_1,\qquad a_j\le a_1+\cdots+a_{j-1}\quad(3\le j\le n)
\]
(with \(n=1\) tautological). To see necessity, choose all \(d\) target coordinates equal to a scalar \(t\) not among the finitely many subset sums of the weights. In each coordinate a solution must have at least one summand coordinate strictly between \(0\) and \(1\). Each of the \(n\) rows has at most \(k\) such coordinates, so the matrix has exactly one in each column and exactly \(k\) in each row. For any row \(i\), this requires \(t\) to lie in the union of intervals of length \(a_i\) starting at all subset sums of the other weights. As the allowed \(t\)'s are dense and the union is closed, each such union covers \([0,1]\). Conversely, if each such union covers \([0,1]\), allocate \(k\) distinct coordinate slots to each row, and for each target coordinate choose values with only its allocated row allowed to be fractional, by the corresponding interval. These independent choices produce the desired cube points.

For a given row of weight \(w=a_i\), sort the other weights \(b_1\le\cdots\le b_{n-1}\). Their intervals cover exactly when \(b_j\le w+\sum_{\ell<j}b_\ell\) for all \(j\): the partial covered interval doubles by its \(b_j\)-translate, with no gap precisely under this inequality; if the inequality fails, no subset sum starts strictly between the preceding sum and \(b_j\). Necessity for the smallest-weight row gives the displayed criterion. It also implies this inequality for every row: if the omitted \(a_i\) is after the weight being compared, it is at least that weight; if before, it replaces its missing copy in the prefix sum. These cube constraints are necessary, not shown sufficient for general polytopes.
