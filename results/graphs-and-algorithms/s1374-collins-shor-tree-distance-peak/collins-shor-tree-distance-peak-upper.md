# The universal upper half of the Collins–Shor tree-distance peak conjecture

Research draft, 18 December 2026. For a tree \(T\) on \(n\ge3\) vertices, let \(D\) be its distance matrix and, for \(0\le k\le n-2\), let
\[
 d_k(T)=-2^{k+2-n}[x^k]\det(xI-D).
\]
These are the positive normalized coefficients used in [Aalipour et al., ELA 34 (2018), Conjecture 1.2](https://jupiter.math.nycu.edu.tw/~chlin/Publications/Articles/GRWCds1.pdf#page=4).

**Theorem.** Every maximizing index \(p(T)\) of \(d_k(T)\) satisfies
\[
 \left\lfloor\frac n2\right\rfloor-2\ \le\ p(T)\
 \le\left\lceil (1-1/\sqrt5)n\right\rceil.
\]
For odd \(n\) the left side can be improved to \(\lfloor n/2\rfloor-1\). Thus the universal upper endpoint in Collins–Shor is established exactly, and the lower endpoint up to a uniformly bounded error. The exact conjectural lower endpoint \(\lfloor n/2\rfloor\) is not claimed.

**Priority and normalization.** [Collins, *On a conjecture of Graham and Lovász about distance matrices*, Discrete Applied Mathematics 25 (1989), 27–35](https://doi.org/10.1016/0166-218X(89)90044-9) states the conjecture attributed to Peter Shor with unrounded endpoints (published Conjecture 9, numbered Conjecture 1 on p. 10 of the [author copy](https://kcollins.web.wesleyan.edu/publications/unimodal.pdf#page=10)). The final Aalipour et al. give the exact floor/ceiling formulation above (an early preprint printed the stronger upper rounding $\lfloor (1-1/\sqrt5)n\rfloor$, which is not claimed here) and prove general unimodality and log-concavity; their Theorems 3.3 and 3.6 give a general upper endpoint \(\lceil2n/3\rceil\) and a diameter-dependent lower bound. The same open conjecture appears as Conjecture 2.7 in [Adam Zsolt Wagner, *Constructions in combinatorics via neural networks*](https://arxiv.org/html/2104.14516#S2.SS4). [Abiad et al. 2024](https://arxiv.org/abs/2206.07561) and [Jana–Mahato–Sivasubramanian 2025](https://doi.org/10.1007/s40314-025-03163-5) concern block graphs and other distance matrices, respectively, and do not give the original sharp upper endpoint. Focused literature and direct Kiwi/Davis repository searches did not locate its proof. The matching input is explicitly prior: Andriantiana–Razanajatovo Misanantenaina–Wagner (2019) Theorem 4.4.

## 1. The spectral-to-mode reduction

Write \(L\) for the combinatorial Laplacian and \(\tau_v=2-\deg(v)\). The [Graham–Lovász tree inverse formula](https://www.math.ucdavis.edu/~saito/data/distmat/graham-lovasz-distmat-tree.pdf) gives
\[
 -2D^{-1}=L-\frac{\tau\tau^{\mathsf T}}{n-1}.
\]
For completeness, if \(D_{ij}=\operatorname{dist}(i,j)\), then \(DL=\mathbf1\tau^{\mathsf T}-2I\), by counting the unique neighbor towards \(i\) when \(j\ne i\) and evaluating the \(i=j\) entry. Also \(D\tau=(n-1)\mathbf1\), since every edge separates a component on the far side of \(i\) with \(\tau\)-sum one (its total degrees in \(T\) equal twice its internal edges plus one). These two identities verify the inverse formula. The right-hand side has at most one negative eigenvalue and is negative on \(\mathbf1\) (the sum of \(\tau\) is two); it is nonsingular. Let its positive eigenvalues be \(\mu_1,\ldots,\mu_{n-1}\), and write its negative eigenvalue as \(-1/\rho\), where \(\rho=\lambda_{\max}(D)/2>0\). The original tree determinant is \(\det D=(-1)^{n-1}(n-1)2^{n-2}\).

Let
\[
 a(z)=\prod_{j=1}^{n-1}(1+\mu_j z)=\sum_{k=0}^{n-1}a_k z^k,\qquad a_{-1}=0.
\]
Then
\[
 -2^{2-n}\det(2zI-D)=(n-1)(1-z/\rho)a(z),\qquad
 d_k=(n-1)(a_k-\rho^{-1}a_{k-1})\quad (0\le k\le n-2).
 \tag{1}
\]
If \(k_*\) is the rightmost mode of \(a_k\), and \(k_*+1\le n-2\), then \(a_{k_*+1}<a_{k_*}\) and \(a_{k_*}\ge a_{k_*-1}\), giving \(d_{k_*+1}<d_{k_*}\) in (1). Unimodality of \(d_k\) implies \(p(T)\le k_*\). If \(k_*+1>n-2\) this is automatic.

## 2. The exact upper endpoint

The \(a_k/a(1)\) are the probabilities of a sum of independent Bernoulli variables of odds \(\mu_j\). By [Darroch 1964, Theorem 4](https://doi.org/10.1214/aoms/1177703287), every mode \(k_*\) is strictly below \(1+\sum_j\mu_j/(1+\mu_j)\). In decreasing order the \(\mu_j\) are each at most the corresponding positive Laplacian eigenvalues \(\lambda_j\), by rank-one interlacing. Consequently
\[
 k_*<1+\sum_j\frac{\lambda_j}{1+\lambda_j}.
 \tag{2}
\]
Let \(S(T)\) subdivide every edge of \(T\) once. Its adjacency matrix has block form \(\begin{pmatrix}0&B\\B^{\mathsf T}&0\end{pmatrix}\) for the unsigned incidence matrix \(B\) of \(T\). The nonzero eigenvalues are \(\pm\sqrt{\lambda_j}\), because \(BB^{\mathsf T}\) is the signless Laplacian, conjugate to \(L\) by the bipartition signs. Since \(S(T)\) is a tree, its adjacency characteristic polynomial is its signed matching polynomial (in the determinant expansion only fixed points and edge transpositions survive). Hence \(\prod_j(1+\lambda_j z)\) is the unsigned matching generating polynomial of \(S(T)\), and the sum in (2) is the mean size of its uniformly chosen matching.

The path on \(2n-1\) vertices maximizes that mean over all trees of this order, by [Andriantiana–Razanajatovo Misanantenaina–Wagner, Theorem 4.4](https://arxiv.org/html/1903.09825#S4). Their path formula (8) gives, setting \(\alpha=1-1/\sqrt5\) and \(\varphi=(1+\sqrt5)/2\),
\[
 \mathbb E|M(P_{2n-1})|
 =\alpha n-\frac25-\frac{2n}{\sqrt5(\varphi^{4n}-1)}.
\]
Thus \(p(T)\le k_*<\alpha n+3/5\), which implies the claimed \(p(T)\le\lceil\alpha n\rceil\).

## 3. A two-index lower error

The following uses the same reduction, but does not settle the exact lower endpoint. Write \(m=\lfloor n/2\rfloor\), \(b(z)=\prod_j(1+\lambda_j z)=\sum_k b_k z^k\), and \(\widetilde b(z)=b(z)/(1+\lambda_1 z)\), where \(\lambda_1\) is the largest eigenvalue. Root \(T\) anywhere. In \(S(T)\) fix the matching \(M_*\) choosing, for each subdividing vertex, its child endpoint. It has \(N=n-1\) edges. Conditionally on the edges \(Q\) of a uniform matching outside \(M_*\), the number of chosen edges has law \(|Q|+\operatorname{Bin}(R,1/2)\), where \(R\ge N-2|Q|\) edges of \(M_*\) remain available (each outside edge excludes at most two). Thus each shifted binomial is centered at or above \(N/2\). At indices \(m-1,m\), every term is nondecreasing, with strictness in one term: if \(n\) is odd use \(Q=\varnothing\); if \(n\) is even use the one off-matching edge joining a subdivision vertex to the root, which excludes exactly one fixed edge. Hence \(b_m>b_{m-1}\). If \(n=2m+1\), the stronger \(b_m\ge(1+1/m)b_{m-1}\) follows in each component, since for \(q=|Q|<m\) the relevant consecutive binomial ratio is
\[
 \frac{R-m+q+1}{m-q}\ge1+\frac1m.
\]
For \(q\ge m\) the earlier coefficient is zero.

For \(m\ge2\), log-concavity of \(\widetilde b\) and \(b_m>b_{m-1}\) imply \(\widetilde b_{m-1}>\widetilde b_{m-2}\); otherwise both components of \(b_m-b_{m-1}\) from the last multiplication would be nonpositive. More generally \(b_m/b_{m-1}\le\widetilde b_{m-1}/\widetilde b_{m-2}\), since the former is a weighted average of two adjacent ratios of \(\widetilde b\), with the endpoint-zero convention. Coordinatewise increase of odds can only increase consecutive coefficient ratios: when multiplying a fixed log-concave sequence \(c\) by \(1+t z\), the derivative of the \(k\)-th ratio has the sign of \(c_{k-1}^2-c_kc_{k-2}\). Rank-one interlacing gives \(\mu_j\ge\lambda_{j+1}\), padding the latter list with the zero Laplacian eigenvalue, so \(a_{m-1}/a_{m-2}\ge\widetilde b_{m-1}/\widetilde b_{m-2}>1\).

The Rayleigh quotient of \(D\) on \(\mathbf1\) gives \(\rho>(n-1)/2\), strictly because a tree on at least three vertices has a pair at distance at least two. Newton's inequalities for \(a(z)\) of degree \(N=n-1\) show that \(a_k/a_{k-1}\ge1+4/N\) when \(1\le k\le m-2\): the next ratio is \(>1\), and the Newton factor is \(1+(N+1)/(k(N-k))\). Consequently \(d_k>d_{k-1}\) there from (1), since \(\rho^{-1}<2/N\). If \(n\) is odd and \(k=m-1\ge1\), the preceding stronger binomial estimate gives \(a_k/a_{k-1}\ge1+1/m>1+\rho^{-1}\), still enough for strict increase by (1) (for \(k=1\) use \(a_{-1}=0\)). This proves the stated lower errors. The gap is a one/two-step exact mode comparison, not a missing leading-order estimate.
