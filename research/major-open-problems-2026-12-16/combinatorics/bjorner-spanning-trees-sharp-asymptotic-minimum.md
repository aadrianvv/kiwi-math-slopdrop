# The sharp asymptotic minimum of nonnegative spanning trees

**Main result.** For the uniform spanning tree \(T\) of the complete graph \(K_n\), let
\[
 p_n=\inf_{\sum_{e\in E(K_n)}w_e=0}
          {\mathbb P}\!\left(\sum_{e\in T}w_e\ge0\right),
\]
with all weights real. There is an absolute \(C\) such that
\[
                   \frac2n-\frac C{n^2}\ \le\ p_n\ <\ \frac2n
                   \qquad(n\ge3).
\]
In particular the best constant in the leading term is exactly 2. The strict finite counterexample is incorporated in §3. The point beyond that counterexample is a uniform lower bound for **every** zero-sum weighting, and a general projection-determinantal principle that proves it.

**Original scope.** [Björner, Oberwolfach Combinatorics 2017, open problems (2), p.75](https://publications.mfo.de/bitstream/handle/mfo/3565/OWR_2017_01.pdf?isAllowed=y&sequence=1#page=71) conjectured at least \(2n^{n-3}\) nonnegative-weight spanning trees, for \(n\ge8\), under the displayed zero-sum condition. By Cayley’s count this is exactly the finite lower bound \(2/n\) which fails; the quantitative asymptotic statement above holds. The report’s explanatory note has its edge-weight sign reversed: the displayed benchmark counts trees containing a specified edge, not trees avoiding it. This is edge weighting on the spanning-tree system, not a vertex-weighted graph Manickam–Miklós–Singhi condition. Transfer current and its dependence properties are classical [Burton–Pemantle (1993)](https://arxiv.org/abs/math/0404048); we include a finite-dimensional derivation. The determinantal generating identity and cumulant expansion are standard. Targeted searches for the Björner problem and a sharp asymptotic spanning-tree weighting bound did not locate the result.

## 1. A projection-determinantal minimum principle

Let \(\mathcal X\) be a random set on \(N\) sites with a real symmetric projection kernel \(K\), meaning \({\mathbb P}(S\subseteq\mathcal X)=\det K[S,S]\). Suppose \(K_{ii}=\pi\in(0,1)\) for all \(i\) and, for some \(c>0\), all real zero-sum \(w\) satisfy
\[
        \operatorname{Var}\Big(\sum_{i\in\mathcal X}w_i\Big)
               \ \ge\ c\pi\sum_iw_i^2.
\]
Then there exists \(C_c<\infty\), depending only on \(c\), such that the corresponding infimum of nonnegativity probabilities is between \(\pi-C_c\pi^2\) and \(\pi\). The fixed sample size \(N\pi=\operatorname{rank}K\) follows by summing the first and second inclusion probabilities to obtain zero cardinality variance. This gives the upper bound by \(w_i=1_{\{i=e\}}-1/N\) for one site \(e\), so the statistic is \(1_{\{e\in\mathcal X\}}-\pi\).

We prove the lower bound uniformly. For any diagonal real \(W=\operatorname{diag}(v_i)\) with \(\sum v_i^2\le1\) and \(\|W\|\le\delta\), put \(Y=\sum_{i\in\mathcal X}v_i\). By expanding principal minors,
\[
 \mathbb E e^{tY}=\det(I+(e^{tW}-I)K).
\]
Expanding the logarithm at zero gives \(\kappa_2=\operatorname{tr}(W^2K)-\operatorname{tr}(WKWK)\le\pi\), since the second trace is the squared Frobenius norm of \(K^{1/2}WK^{1/2}\). The fourth cumulant is
\[
 \kappa_4=\operatorname{tr}(W^4K)-4\operatorname{tr}(W^3KWK)
       -3\operatorname{tr}(W^2KW^2K)
       +12\operatorname{tr}(W^2KWKWK)-6\operatorname{tr}((WK)^4).
\]
Indeed the terms in \(\operatorname{tr}\log(I+B)\) of lengths 1,2,3,4 use the compositions of 4, with \(B=(e^{tW}-I)K\), and cyclically equal traces can be collected. Every trace has magnitude at most \(\delta^2\operatorname{tr}(W^2K)\). For the first this is diagonal termwise; for the others use \(|\operatorname{tr} UV|\le\|U\|_F\|V\|_F\), \(\|WK\|\le\delta\), \(\|W^jK\|_F\le\delta^{j-1}\|WK\|_F\), and \(\|WK\|_F^2=\operatorname{tr}(W^2K)\) because \(K\) is a projection. For example split the cubic word into \(W^2K\) and \((WK)^2\); split the last into two copies of \((WK)^2\). These estimates require no sign assumption. Hence the centered fourth moment obeys
\[
                 \mathbb E|Y-\mathbb EY|^4
                         =\kappa_4+3\kappa_2^2
                         \le26\pi\delta^2+3\pi^2.                 \tag{1}
\]

Now normalize a nonzero zero-sum \(w\) by \(\sum_iw_i^2=1\), and put \(X=\sum_{i\in\mathcal X}w_i\). Its mean is zero. Taking \(\delta=1\) in (1), the variance hypothesis and \(L^1,L^2,L^4\) interpolation give
\[
 \mathbb E X_+=\tfrac12\mathbb E|X|
   \ge \frac{(\mathbb EX^2)^{3/2}}{2(\mathbb EX^4)^{1/2}}
   \ge b\pi,\qquad b=c^{3/2}/(2\sqrt{29}).
\]
Consider only weights with \(\mathbb P(X\ge0)\le\pi\); the rest already satisfy the bound. We claim a uniform positive weight lower bound \(\max_i w_i>\delta_0\) for some \(\delta_0>0\) depending only on \(c\), whenever \(\pi\) is sufficiently small. Otherwise, for a fixed \(\delta_0\), drop the weights below \(-\delta_0\), setting them to zero. The resulting statistic \(Y\) has \(|v_i|\le\delta_0\), \(\sum v_i^2\le1\), \(Y\ge X\), and \(0\le\mathbb EY\le\pi/\delta_0\) because the sum of absolute discarded weights is at most \(\delta_0^{-1}\sum w_i^2\). With \(A=\{X\ge0\}\), Hölder and (1) imply
\[
 \mathbb EX_+\le \mathbb E(Y1_A)
 \le \pi^2/\delta_0+
       (26\pi\delta_0^2+3\pi^2)^{1/4}\pi^{3/4}.
\]
Choose \((52\delta_0^2)^{1/4}<b/4\), then \(\pi\) small enough that \(3\pi\le26\delta_0^2\) and \(\pi/\delta_0<b/4\), a contradiction. This is a finite uniform estimate, not just an assertion about a selected subsequence.

For \(e\) with \(w_e>\delta_0\), condition on its inclusion. The other sites have the kernel \(K^e=K_{\bar e,\bar e}-K_{\bar e,e}K_{e,\bar e}/\pi\), by the Schur complement on each joint inclusion determinant. It is a positive contraction with diagonals at most \(\pi\): it is positive by the Schur complement and bounded above by the principal submatrix of \(K\). Hence the same second-cumulant formula gives \(\operatorname{Var}(X\mid e\in\mathcal X)\le\pi\). The conditional mean is
\[
 \mathbb E(X\mid e\in\mathcal X)
   =(1-\pi)w_e-\pi^{-1}\sum_{i\ne e}w_i K_{ie}^2
   \ \ge\ (1-\pi)\delta_0-\sqrt\pi .
\]
The error bound uses \(|K_{ie}|\le\pi\) by positivity, \(\sum_iK_{ie}^2=\pi\) by projection, and Cauchy–Schwarz. For all sufficiently small \(\pi\) the mean is at least \(\delta_0/2\); Chebyshev gives
\(\mathbb P(X\ge0)\ge\pi(1-4\pi/\delta_0^2)\).
Enlarge the constant to cover the remaining \(\pi\), and include the identically zero weighting separately. This proves the principle.

## 2. The complete-graph variance and conditional mean

Choose an arbitrary edge orientation and write \(B\) for the \(n\)-by-\(\binom n2\) signed incidence matrix. Then \(BB^T=nI-J\) and \(K=B^TB/n\) is a rank \(n-1\) projection of constant diagonal \(\pi=2/n\). For an elementary transfer-current derivation, choose an orthonormal basis of \(\mathbf1^\perp\) as columns of \(U\), and put \(Z=U^TB/\sqrt n\). Its rows are orthonormal, and its full-size column minors are zero off spanning trees and of common absolute size on the trees. For the latter, deleting any row of a tree's incidence matrix gives determinant \(\pm1\) by leaf removal, so its column-volume squared before normalization is \(n\) by Cauchy–Binet. Thus \(\det(Z_T)^2\) is the uniform tree law. Cauchy–Binet applied to \(\det(Z\operatorname{diag}(1+a)Z^T)\), followed by the rectangular determinant identity, gives \(\mathbb E\prod_{e\in T}(1+a_e)=\det(I+\operatorname{diag}(a)K)\). Comparing coefficients proves all inclusion probabilities.

For centered weights let \(s_v=\sum_{e\ni v}w_e\). The squared off-diagonal entries of \(K\) are \(1/n^2\) on pairs of distinct adjacent edges and zero on disjoint edges. The covariance formula therefore yields
\[
 \operatorname{Var}X
   =\left(\frac2n-\frac2{n^2}\right)\sum_e w_e^2
          -\frac1{n^2}\sum_v s_v^2
   \ge \frac1n\sum_e w_e^2.
\]
In fact the unsigned incidence matrix \(B_+\) satisfies \(B_+B_+^T=(n-2)I+J\); \(s=B_+w\) lies in \(\mathbf1^\perp\) since the edge weights sum to zero. Therefore \(\|s\|^2=\langle B_+^T s,w\rangle\le\sqrt{n-2}\|s\|\|w\|\). This gives the hypothesis with \(c=1/2\). In this case the exact conditional mean in §1 is
\((1-2/n)w_e-(2n)^{-1}\sum_{f\ne e:\ f\cap e\ne\varnothing}w_f\);
the adjacent sum is \(O(\sqrt n)\) under normalization, and the conditional variance is at most \(2/n\). Thus the lower bound is \(2/n-O(n^{-2})\) uniformly over the original weights.

## 3. Explicit strict upper witness at each size

Fix a vertex \(v\), one of its edges \(e\), and \(N=\binom n2\). Let
\[
 w_f=1-n1_{\{v\in f\}}+N1_{\{f=e\}}.
\]
The total is \(N-n(n-1)+N=0\). For a tree \(T\),
\(w(T)=n-1-nd_T(v)+N1_{\{e\in T\}}\);
hence \(w(T)\ge0\) exactly when \(e\in T\) and \(d_T(v)\le\lfloor n/2\rfloor\). The \(v\)-star contains \(e\) and is excluded for every \(n\ge3\), proving strictness. For example the count at \(n=8\) is \(64974<65536\): the general count is
\[
 (n-1)^{-1}\sum_{d=1}^{\lfloor n/2\rfloor}
                 d\binom{n-2}{d-1}(n-1)^{n-1-d},
\]
because Prüfer words give the degree distribution and the neighbors of \(v\) are symmetric conditional on degree. This witness is not claimed to be the exact finite optimizer.
