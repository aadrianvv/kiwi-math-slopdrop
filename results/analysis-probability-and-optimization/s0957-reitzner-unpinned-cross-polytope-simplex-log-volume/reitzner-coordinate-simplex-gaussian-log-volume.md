# Reitzner’s coordinate-simplex population: a log-volume CLT and no affine volume limit

Research candidate, 19 Dec 2026.

**Statement.** Let \(V_d\) be the Euclidean \(d\)-volume of the convex hull of \(d+1\) independent uniform points in \(T^d=\operatorname{conv}(0,e_1,\ldots,e_d)\). Then
\[
  \frac{\log V_d-\mu_d}{\sqrt{\tfrac12\log(d+1)}}\ \Rightarrow\ N(0,1),
  \qquad
  \mu_d=-\tfrac12\log(d!)-(d+1)\log(d+1)+\tfrac12\log(d+2).
  \tag{1}
\]
There are no deterministic affine scalings \(b_d(V_d-c_d)\), \(b_d\ne0\), converging weakly to a nondegenerate finite law. The same statements transfer to any sequence of population simplices by the deterministic volume factors.

**Source and prior scope.** [Reitzner, Oberwolfach Report 10/2017, printed p.520](https://publications.mfo.de/bitstream/handle/mfo/3574/OWR_2017_10.pdf?isAllowed=y&sequence=1#page=22) asks for ordinary-volume CLTs in four populations, one of them the uniform simplex. The answer for this population is negative literally, positive after logarithms. This is separate from the cube and pinned \(\ell_p\) theorems of [Alonso-Gutiérrez et al.](https://arxiv.org/pdf/1906.02471), the Euclidean case of [Grote–Kabluchko–Thäle](https://arxiv.org/pdf/1708.00471), and the accompanying unpinned \(\ell_p\) result. The noncentral determinant limit needed here was already **stated, with a proof, in greater generality** in [Girko, 1997 Russian original, §4, Theorem 3](https://www.mathnet.ru/eng/tvp1712) (English 1998). He also explicitly uses the deterministic border and its initial perpendicular in the same proof. [Nguyen–Vu, *Law of the determinant*, introduction, PDF p.2](https://arxiv.org/pdf/1112.0752#page=2) identify an unverified inverse step in (3.7) of Girko's prerequisite Theorem 2 and neither use nor prove his noncentered statement. The inverse objection alone does not disprove the continuous exponential specialization, for which the relevant minors can be almost surely invertible. We give an independent proof for the geometric exponential case, using a log-scale spectral projection estimate and direct control of the last heights instead of the disputed regularization. We neither claim Girko's statement as new, nor declare the disputed step for general variables repaired. No other questions on moments or expected volume are answered here.

## 1. Dirichlet columns and a deterministic row

Write \(n=d+1\). If \(E=(E_{ij})\) has independent rate-one exponentials, \(s_j=\sum_i E_{ij}\), then \(E_j/s_j\) are the barycentric coordinates of the independent uniform points. This follows by the change of variables from positive coordinates to their sum and simplex proportions, with Jacobian \(s^{n-1}\), which makes each sum \(\Gamma(n,1)\) independent of its own proportions. The affine volume ratio is the absolute determinant of the barycentric columns. Thus
\[
    \log V_d=\log|\det E|-\log(d!)-\sum_{j=1}^n\log s_j .      \tag{2}
\]
Indeed the linear map on barycentric coordinates preserves their affine sum-one hyperplane, and its induced map on the one-dimensional quotient by the linear sum-zero hyperplane is the identity. Its determinant is therefore the determinant of the linear tangent-space map giving the volume ratio.

Let \(G=E-\mathbf1\mathbf1^T\). The deterministic border
\[
   H=\begin{pmatrix}G&\mathbf1\\ -\mathbf1^T&1\end{pmatrix}
   \quad\text{has}\quad \det H=\det E .
   \tag{3}
\]
Its last row \(r=(-\mathbf1^T,1)\) is deterministic, of squared norm \(n+1\). All top rows \(X_i=(\xi_{i1},\ldots,\xi_{in},1)\) are independent; the \(\xi_{ij}\) are centered exponentials of variance one. In particular \(\mathbb E X_iX_i^T=I_{n+1}\) exactly (regard \(X_i\) as a column for this identity). Apply Gram–Schmidt with \(r\) first. Write \(P_i\) for the orthogonal projection in \(\mathbb R^{n+1}\) onto the complement of the span of \(r,X_1,\ldots,X_{i-1}\); put \(k=n+1-i\), \(D_i=\|P_iX_i\|\), \(W_i=(D_i^2-k)/k\), and \(\mathcal F_i=\sigma(X_1,\ldots,X_i)\). The determinant polynomial is not identically zero on the positive orthant of the entries of \(E\) (use a strictly positive perturbation of the identity), so it is nonzero almost surely. All projection ranks are therefore \(k\). Then \(W_i\) is a martingale difference and
\[
 \log\det(E)^2 = \log(n+1)+\log(n!)+\sum_{i=1}^n \log(1+W_i).
 \tag{4}
\]

## 2. Conditional moments and the diagonal bound

For any such \(P=P_i\), write its blocks as \(P=\bigl(\begin{smallmatrix}A&b\\ b^T&q\end{smallmatrix}\bigr)\), with \(A\) of size \(n\), and let \(\mu_j=\mathbb E \xi_{11}^{\,j}\). The conditional variance, multiplied by \(k^2\), is
\[
  k^2\mathbb E(W_i^2\mid\mathcal F_{i-1})
   =2k+(\mu_4-3)\sum_{j=1}^n A_{jj}^{\,2}
           -2q^2+4\mu_3\sum_{j=1}^n A_{jj}b_j .
   \tag{5}
\]
In fact \(D_i^2=\xi_i^TA\xi_i+2b^T\xi_i+q\), and independence gives the quadratic-form variance \(2\operatorname{tr}A^2+(\mu_4-3)\sum_j A_{jj}^2\), linear variance \(4\|b\|^2\), and the stated covariance term. Use \(\operatorname{tr}P^2=k=\operatorname{tr}A^2+2\|b\|^2+q^2\). The last two error terms in (5) are \(O(1+\sqrt{k})\), since \(q\le1,\ \|b\|^2=q-q^2\) and \(\sum A_{jj}^2\le k\).

There is also a uniform fourth-moment estimate \(\mathbb E(W_i^4\mid\mathcal F_{i-1})\le C/k^2\). For the centered diagonal part of \(\xi^TA\xi\) this follows by expanding the fourth power of the independent centered sum, using the eighth moment of \(\xi\); the bound is \(C(\sum_j A_{jj}^2)^2\). For the off-diagonal part, randomly split the index set into \(I,J\) by independent fair labels and write this part as four times the split average of \(\sum_{u\in I,v\in J}A_{uv}\xi_u\xi_v\). Jensen bounds its fourth moment by a constant times the average fourth moment of the split sum. Conditional on the \(I\) variables, the independent \(J\) variables give a bound \(C\bigl(\sum_{v\in J}|\sum_{u\in I}A_{uv}\xi_u|^2\bigr)^2\). By Cauchy–Schwarz and the independent linear fourth-moment estimate, the expectation is at most \(C(\sum_{u,v}|A_{uv}|^2)^2\le C k^2\). The same linear estimate handles \(2b^T\xi\). Dividing by \(k^4\) proves the claim.

For the diagonal contribution, we show
\[
  \sum_{i=1}^n k^{-2}\sum_{j=1}^n (P_i)_{jj}^{\,2}
     =O_P(\log\log n).                                      \tag{6}
\]
Let \(m_0=\lfloor n/\log n\rfloor\) and \(L=n-m_0\). By the quantitative Marčenko–Pastur law for the full square centered iid array \(G\) ([Tao–Vu, Theorem F.2](https://arxiv.org/pdf/0903.0614#page=38), with the rate stated for sufficiently many finite moments), with probability \(1-o(1)\) at least \(4m_0\) singular values of \(G\) are at most \(C\sqrt n/\log n\) for a sufficiently large fixed \(C\). Indeed the normalized limiting singular-value density is bounded below near zero and the quoted polynomial error is \(o(1/\log n)\). Keeping the first \(L\) rows and passing to their left covariance is principal-submatrix interlacing, losing at most \(m_0\) of those small eigenvalues. Removing any one column only decreases that left covariance. Let \(B_j\) be this \(L\)-row matrix with column \(j\) deleted. Choose a measurable rank-\(m_0\) orthogonal projection \(Q_j\) in the intersection of its bottom \(2m_0\) left singular space with \(\mathbf1^\perp\). There is enough dimension, and
\[
     \|Q_j B_j\|\le C\sqrt n/\log n
\]
on the above common event. This projection is independent of the deleted column \(g_j\) of the \(L\)-row array.

Truncate each entry of \(g_j\) at magnitude \(C_1\log n\) and recenter; this gives independent centered entries of variance \(1+o(1)\) and subgaussian norm \(O(\log n)\). Projection kills the deterministic recentering because \(Q_j\mathbf1=0\). [Hanson–Wright, Theorem 1.1](https://arxiv.org/abs/1306.2872) conditional on the undeleted columns bounds the lower-tail probability of projected norm below \(\sqrt{m_0/2}\) by \(2\exp[-c m_0/\log^4 n]\) for all large \(n\). The union bound, including the exponential tails for all untruncated entries, gives \(\|Q_j g_j\|\ge\sqrt{m_0/2}\) for all \(j\) with probability \(1-o(1)\); no conditioning on the common spectral event is needed for this estimate.

If \(u\) is any unit vector orthogonal to the first \(L\) augmented random rows, then \(v_j g_j+B_j v_{-j}+\mathbf1 u_{n+1}=0\) for \(v\) its first \(n\) coordinates. Project with \(Q_j\). Hence for every \(j\le n\),
\[
    |v_j|\sqrt{m_0/2}\le\|Q_jB_j\|\le C\sqrt n/\log n.
\]
Thus every projection \(P_i\) with \(i-1\ge L\), by subspace inclusion, has diagonal entries \((P_i)_{jj}\le C'/\log n\) for \(j\le n\) on a common event of probability \(1-o(1)\). The last coordinate need not obey this bound; its variance contribution is already included in the summable errors of (5). For \(k>m_0\) use \(\sum_{j\le n}(P_i)_{jj}^2\le k\) and \(\sum_{k>m_0}1/k=O(\log\log n)\); for \(k\le m_0\) use the maximum bound times \(\sum_j(P_i)_{jj}\le k\), giving \(O(1)\). This proves (6).

## 3. Small last heights and the logarithmic limit

We first show a conditional lower-tail estimate \(\Pr(D_i\le\epsilon\mid\mathcal F_{i-1})\le C\sqrt{\epsilon}\) for \(0<\epsilon<1/4\), independent of every projection and rank. Any unit vector \(v=(v',v_{n+1})\) in the range gives \(D_i\ge |v'\cdot \xi_i+v_{n+1}|\). For any unit coefficient vector \(a\), the variable \(a\cdot\xi_i\) has a bounded density with an absolute bound. If a coefficient has magnitude at least \(1/2\), condition on all the other entries and use the bounded density of that scaled exponential. Otherwise the characteristic function has modulus \(\prod_j(1+t^2 a_j^2)^{-1/2}\le(1+t^2/4)^{-2}\), since \(\log(1+t^2 x)\ge4x\log(1+t^2/4)\) for \(0\le x\le1/4\). Fourier inversion gives the bound. If \(\|v'\|\ge\sqrt\epsilon\) it gives probability \(O(\sqrt\epsilon)\) for the required small interval; otherwise the offset satisfies \(|v_{n+1}|\ge\sqrt{1-\epsilon}\), and Chebyshev gives probability \(O(\epsilon)\) since the centered variance is at most \(\epsilon\). This verifies the lower tail even at rank one without a projection-direction limit theorem.

Put \(m=\lfloor(\log n)^{1/4}\rfloor\). For \(k<m\), this lower tail bounds \(\mathbb E[(-\log D_i^2)_+\mid\mathcal F_{i-1}]\) uniformly, while \(\mathbb E[(\log(D_i^2/k))_+\mid\mathcal F_{i-1}]\le \mathbb E[D_i^2/k\mid\mathcal F_{i-1}]=1\). Thus the sum of absolute contributions \(|\log(D_i^2/k)|\) over \(k<m\) has expectation \(O(m\log(m+1))=o(\sqrt{\log n})\).

On \(k\ge m\), the fourth-moment estimate and the union bound show that all \(|W_i|\le1/2\) with probability \(1-o(1)\). The sum of cubic remainders in \(\log(1+W_i)=W_i-\tfrac12W_i^2+O(|W_i|^3)\) is \(o_P(1)\) by the bound \(\sum_{k\ge m} C k^{-3/2}=o(1)\). The sum of the differences \(W_i^2-\mathbb E(W_i^2\mid\mathcal F_{i-1})\) is \(o_P(1)\) since it is a martingale sum with variance at most \(C\sum_{k\ge m} k^{-2}=o(1)\). Equations (5)–(6) now show
\[
   \sum_{k\ge m}\mathbb E(W_i^2\mid\mathcal F_{i-1})
       =2\sum_{k=m}^n\frac1k+O_P(\log\log n)
       =2\log n+O_P(\log\log n).
\]
The conditional Lindeberg condition for \(W_i/\sqrt{2\log n}\) follows directly from \(\sum_{k\ge m}\mathbb E(W_i^4\mid\mathcal F_{i-1})\le C\sum_{k\ge m}k^{-2}\). The martingale central limit theorem (e.g. [Hall–Heyde, Corollary 3.1](https://www.stat.yale.edu/~mjk56/MartingaleLimitTheoryAndItsApplication.pdf#page=67)) gives \(\sum_{k\ge m}W_i/\sqrt{2\log n}\Rightarrow N(0,1)\). Combining the contributions in (4), including the centering from \(-\tfrac12\sum W_i^2=-\log n+o_P(\sqrt{\log n})\), gives
\[
   \frac{\log|\det E|-\tfrac12\log(n-1)!-\tfrac12\log(n+1)}
        {\sqrt{\tfrac12\log n}}\Rightarrow N(0,1).
\]
Finally \(\sum_j\log s_j=n\log n+O_P(1)\) by independence and the gamma log mean and variance \(\psi(n)=\log n+O(1/n)\), \(\psi_1(n)=O(1/n)\). This yields (1) without an independence assertion between the logarithmic numerator and denominator.

For the original ordinary-volume question, (1) with divergent log scale implies that for any fixed \(0<u_1<u_2<u_3<1\) the corresponding volume quantiles satisfy \(Q_d(u_1)/Q_d(u_2)\to0\) and \(Q_d(u_2)/Q_d(u_3)\to0\). Therefore the first successive gap divided by the second tends to zero. Any affine normalization with positive slopes preserves this ratio. If it converged to a finite nondegenerate law, choose three continuity points of the limiting quantile function with the first two quantiles strictly different: the lower normalized gap would converge to a positive number and the upper one stay bounded, a contradiction. A subsequence with a constant slope sign handles arbitrary nonzero slopes by reflection if needed.
