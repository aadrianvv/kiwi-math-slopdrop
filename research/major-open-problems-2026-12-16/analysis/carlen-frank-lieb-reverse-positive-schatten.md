# A reverse triangle inequality for arbitrary positive Schatten summands

Research companion to [*Reverse almost-orthogonality below the Hilbert exponent for positive Schatten operators*](carbery-reverse-positive-schatten.md), 17 December 2026. Independent external review pending.

For \(1<p<2\) this gives a fixed-weight trace inequality for arbitrary finite positive families, rather than choosing the weights from a Perron eigenvector. It is the positive noncommutative counterpart of the **reverse** direction of Carlen–Frank–Lieb [*Inequalities that sharpen the triangle inequality for sums of \(N\) functions in \(L^p\)*](https://arxiv.org/abs/1902.04399), Corollary 1.2, (1.15), for their averaged-powers overlap \(\widetilde\Gamma_p\) in (1.13). Their scalar finite-\(n\) improvement in Theorem 1.1 is not being transferred here. The operator overlap here uses square-root products, not a trace of separately powered operators.

**Theorem.** Let \(n\ge2\), \(1<p<2\), and \(T_i\ge0\) belong to \(S_p\). Write \(q=n-1\) and \(A=\sum_i \|T_i\|_{S_p}^p>0\). Set
\[
 \widetilde\Gamma=
 \frac{2}{q A}\sum_{i<j}\|T_i^{1/2}T_j^{1/2}\|_{S_p}^p.
\]
Then \(0\le\widetilde\Gamma\le1\), and
\[
 \boxed{\displaystyle
  \left\|\sum_i T_i\right\|_{S_p}^p
  \ \ge\ A\left(1+q\,\widetilde\Gamma^{\,1/(p-1)}\right)^{p-1}.} \tag{1}
\]
The overlap bound follows from Schatten Hölder and AM–GM:
\(\|T_i^{1/2}T_j^{1/2}\|_{S_p}^p
 \le \sqrt{\|T_i\|_{S_p}^p\|T_j\|_{S_p}^p}\).
The exponent is the smallest possible for each fixed \(n\) in the positive Schatten setting. It is also smallest uniformly in \(n\) for commuting families (the scalar prior).

**Proof.** By homogeneity normalize \(A=1\), and first take finite rank. Write \(F=\sum_i T_i\), \(L=\operatorname{Tr}F^p\), and restrict to its positive support; let
\[
 \rho=F^p/L,\qquad R_i=F^{-1/2}T_i F^{-1/2},\qquad
 m_i=\operatorname{Tr}(\rho R_i).
\]
Then \(\sum R_i=I\) and \(\sum m_i=1\). The modular endpoint lemma in §2 of the companion applies to this decomposition **without** a Perron hypothesis. More explicitly, set \(\theta=2/p-1\), and let \(\overline B_{ij}\) be the mean of
\(\|R_i^{1/2}\rho^{1/2+it/2}R_j^{1/2}\|_{S_2}^2\)
with respect to the common normalized left harmonic measure at \(\theta\) on \(0<\operatorname{Re}w<1\). Each unaveraged matrix has both marginals \(m_i\), and hence \(\sum_{ij}\overline B_{ij}=1\). The same Hilbert–Schmidt/trace-norm interpolation with these boundary means gives (companion (3), then the polar identity \(R_i^{1/2}F R_j^{1/2}=U_i T_i^{1/2}T_j^{1/2}U_j^*\))
\[
 \frac{\|T_i^{1/2}T_j^{1/2}\|_{S_p}^p}{L}
 \le \overline B_{ij}^{\,p-1}(m_i m_j)^{(2-p)/2}. \tag{2}
\]
Zero summands satisfy it with \(m_i=\overline B_{ij}=\overline B_{ji}=0\).

Let \(D=\sum_i\overline B_{ii}\). Summing (2) on the diagonal and applying Hölder with weights \(p-1\) and \(2-p\) gives
\[
 \frac1L\le D^{p-1}\left(\sum_i m_i\right)^{2-p}=D^{p-1}.
\]
On the off-diagonal, the same Hölder and Cauchy–Schwarz give
\[
 \frac{q\widetilde\Gamma}{L}
 \le (1-D)^{p-1}\left(\sum_{i\ne j}\sqrt{m_i m_j}\right)^{2-p}
 \le (1-D)^{p-1}q^{2-p}.
\]
Indeed \((\sum_i \sqrt{m_i})^2-\sum_i m_i\le n-1\). Insert \(D\ge L^{-1/(p-1)}\), use \(L\ge1\) (from the diagonal inequality), and rearrange to obtain (1). For general \(S_p\) families, spectral truncation gives convergence of \(T_i\) in \(S_p\) and their square roots in \(S_{2p}\); products converge in \(S_p\) by Hölder, so (1) follows without any assumption about the supports of limiting decompositions.

For uniform optimality, take diagonal \(H_i\) equal to \(t^{1/p}\) on a common coordinate, \((1-t)^{1/p}\) on private coordinate \(i\), and zero elsewhere, where \(0<t<1\); take \(T_i=n^{-1/p}H_i\). Then \(A=1\), \(\widetilde\Gamma=t\) and \(L=1-t+t n^{p-1}\). Applying a purported bound with overlap exponent \(b\), dividing by \(n^{p-1}\), and letting \(n\to\infty\) would require \(t\ge t^{b(p-1)}\), hence \(b\ge1/(p-1)\). This is the scalar sharpness mechanism, not a novelty claim.


**Sharpness at every fixed \(n\) for positive matrices.** In \(\mathbb C^{n+1}\) take \(v_i=\sqrt r\,e_0+\sqrt{1-r}\,e_i\), \(0<r<1\), and let \(T_i=n^{-1/p}P_{v_i}\). Then \(A=1\) and \(\widetilde\Gamma=r^p\) because \(\|P_{v_i}P_{v_j}\|_{S_p}=r\) for \(i\ne j\). The nonzero eigenvalues of \(\sum P_{v_i}\) agree with those of the Gram matrix of the \(v_i\): \(1+qr\) once and \(1-r\) with multiplicity \(q\). Thus
\[
 L(r)=\frac{(1+qr)^p+q(1-r)^p}{n}.
\]
If exponent \(b\) were valid in (1), then \(G(r)=(L(r)^\tau-1)/q\ge r^{pb}\), where \(\tau=1/(p-1)\). Both sides tend to one at \(r=1\), so the left derivative inequality \(G'(1-)\le pb\) is necessary. But \(L(1)=n^{p-1}\), \(L'(1-)=pq n^{p-2}\), and therefore \(G'(1-)=p\tau\). This forces \(b\ge \tau\) for every prescribed \(n\); the claimed exponent in (1) is sharp. The obstruction is genuinely noncommutative, since the sharper finite-\(n\) scalar exponent in Carlen–Frank–Lieb has no contradiction with this example.
