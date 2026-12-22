# Reverse almost-orthogonality below the Hilbert exponent for positive Schatten operators

Research draft, 17 December 2026. Independently checked in draft; external review pending.

Carbery, *Almost-orthogonality in the Schatten–von Neumann classes*, J. Operator Theory 62 (2009), 151–158, §3.2, explicitly asks for a meaningful question or result in the range \(1<p<2\). We give a sharp reverse spectral estimate for **positive** families with a prescribed choice of weights. It uses square-root overlaps, not the larger product quasi-norms employed in the upper inequality. It does not assert a fixed-weight inequality for every positive choice of weights or a cancellation-insensitive lower bound for arbitrary operators.

## 1. Statement

Let \(1<p<2\), \(p'=p/(p-1)\), and let \(H_1,\ldots,H_n\) be nonzero positive operators in the Schatten class \(S_p(\mathcal H)\), normalized by \(\|H_i\|_{S_p}=1\). Put
\[
 \beta_{ij}=\|H_i^{1/2}H_j^{1/2}\|_{S_p},
 \qquad M=(\beta_{ij}^{\,p'}),\qquad \lambda=\|M\|_{\ell^2\to\ell^2}.
\]
The entries are symmetric and in \([0,1]\) by Hölder, and the diagonal is one. Let \(u\ge0\) be any unit eigenvector of \(M\) for \(\lambda\). Such a vector exists by the Perron–Frobenius theorem; the largest eigenvalue of a symmetric entrywise nonnegative matrix is its operator norm. Then
\[
 \boxed{\displaystyle
 \left\|\sum_{i=1}^n u_i^{2/p}H_i\right\|_{S_p}
       \ \ge\ \lambda^{1/p'}.} \tag{1}
\]
Equivalently this provides the claimed lower bound for the norm of the positive synthesis operator from \(\ell^p\) to \(S_p\), with the witness given by the top eigenvector rather than by another optimization. An arbitrary non-normalized family uses \(H_i=T_i/\|T_i\|_{S_p}\) and hence weights \(u_i^{2/p}/\|T_i\|_{S_p}\) on the original operators.

The exponent \(p'\) in the matrix entries is optimal: it cannot be decreased uniformly in \(n\), even if one is allowed to choose the best weights, and even for diagonal positive operators. At \(p=2\) the same normalization gives equality since the matrix is the Hilbert–Schmidt Gram matrix. For \(p>2\) the reverse sign for the positive synthesis norm, with the same square-root overlap, follows from the proof of Chen–Ivanisvili–Madrid–Wang, arXiv:2606.04116, §2.2: their interpolation only requires a bound on each square-root block \(H_i^{1/2}H_j^{1/2}\), before they estimate that bound by the larger product norm. The upper result is prior, not claimed here.

## 2. The modularly averaged two-endpoint inequality

Work first with finite-rank operators. Discard indices with \(u_i=0\) in the proof: the compressed nonzero-coordinate vector is still a unit \(\lambda\)-eigenvector of the compressed matrix. Write \(a_i=u_i^{2/p}\), \(F=\sum_i a_iH_i\), \(L=\operatorname{Tr}F^p\), and restrict the Hilbert space to \(\operatorname{supp}F\), a finite-dimensional space on which \(F\) is strictly positive. Every active \(H_i\) has support in this space since all summands are positive. Set
\[
 \rho=F^p/L,\qquad R_i=F^{-1/2}a_iH_iF^{-1/2},\qquad
 m_i=\operatorname{Tr}(\rho R_i).
\]
Then \(\rho>0\), \(\sum_i R_i=I\), \(m_i>0\) for the active indices, and \(\sum_i m_i=1\). For every real \(t\) set
\[
 B_{ij}(t)=\left\|R_i^{1/2}\rho^{1/2+it/2}R_j^{1/2}\right\|_{S_2}^2 .
\]
Cyclicity of trace, \(\sum R_i=I\), and multiplication of the two complex powers give
\[
 \sum_j B_{ij}(t)=m_i,\qquad \sum_i B_{ij}(t)=m_j. \tag{2}
\]
This identity is the reason for averaging a common set of imaginary powers rather than estimating every pair by a separate supremum.

Let \(\theta=2/p-1\in(0,1)\). Denote by \(\nu_\theta\) the probability distribution of the imaginary coordinate on the *left* boundary of the strip \(0<\Re w<1\), as seen by harmonic measure at \(w=\theta\), conditional on exiting through that boundary. The left harmonic measure has total mass \(1-\theta\), and the right has total mass \(\theta\). Define \(\overline B_{ij}=\int B_{ij}(t)\,d\nu_\theta(t)\). The two marginal identities (2) hold for \(\overline B\), in particular \(\sum_{ij}\overline B_{ij}=1\).

We claim
\[
 \|R_i^{1/2}\rho^{1/p}R_j^{1/2}\|_{S_p}
 \ \le\ \overline B_{ij}^{(1-\theta)/2}(m_i m_j)^{\theta/2}. \tag{3}
\]
For a direct proof, consider \(X(w)=R_i^{1/2}\rho^{(1+w)/2}R_j^{1/2}\). On the left its Hilbert–Schmidt norm is \(B_{ij}(t)^{1/2}\). On the right
\[
 \|X(1+it)\|_{S_1}
 \le \|R_i^{1/2}\rho^{1/2}\|_{S_2}
       \|\rho^{it/2}\rho^{1/2}R_j^{1/2}\|_{S_2}
 =\sqrt{m_i m_j}.
\]
To interpolate with the actual boundary averages, if \(X(\theta)\ne0\) take an \(S_{p'}\)-unit supporting dual matrix \(Y\) with \(\operatorname{Tr}(YX(\theta))=\|X(\theta)\|_{S_p}\). In a singular value decomposition \(Y=U|Y|\), use the analytic dual family \(Y(w)=U|Y|^{(p'/2)(1-w)}\) on the positive singular support, zero on the kernel. Then \(Y(\theta)=Y\), its \(S_2\)-norm on the left is one and its operator norm on the right is at most one. The scalar analytic \(f(w)=\operatorname{Tr}(Y(w)X(w))\) is bounded on the strip. Apply the Poisson/three-lines estimate to the bounded-above subharmonic \(\log(|f(w)|+\epsilon)\). Bound its left integral by Jensen as
\(\int\log(B_{ij}(t)^{1/2}+\epsilon)\,d\nu_\theta(t)\le \log(\overline B_{ij}^{1/2}+\epsilon)\), using Cauchy–Schwarz for the square root. Bound the right by \(\log(\sqrt{m_i m_j}+\epsilon)\). Letting \(\epsilon\downarrow0\) proves (3), including zero left bound; if \(X(\theta)=0\) it was automatic. All analytic families are bounded since the spectra are finite and imaginary powers have norm one on the positive support.

Now the product of the \(S_p\)-normalized \(H_i^{1/2}\) and \(H_j^{1/2}\) enters exactly. The map \(Z_i=R_i^{1/2}F^{1/2}\) satisfies \(Z_i^*Z_i=a_i H_i\). Its polar decomposition \(Z_i=U_i(a_i H_i)^{1/2}\) gives \(R_i^{1/2}F R_j^{1/2}=Z_i Z_j^*=U_i(a_i H_i)^{1/2}(a_j H_j)^{1/2}U_j^*\), with left and right isometries on the respective supports. Thus the nonzero singular values are unchanged by dropping \(U_i,U_j^*\). Since \(\rho^{1/p}=F/L^{1/p}\), raising (3) to the power \(p\) yields
\[
 \frac{u_i u_j\,\beta_{ij}^{p}}{L}
 \ \le\ \overline B_{ij}^{\,p-1}(m_i m_j)^{(2-p)/2}. \tag{4}
\]
Indeed \((a_i a_j)^{p/2}=u_i u_j\).

## 3. Summing at the Perron weights, approximation, and optimality

Put \(\tau=1/(p-1)>1\) and \(v_i=u_i(u_i^2/m_i)^{(\tau-1)/2}\). Raise (4) to power \(\tau\), divide by \((m_i m_j)^{(\tau-1)/2}\), and sum. Equation (2) gives
\[
 v^{\mathsf T} Mv\ \le\ L^\tau. \tag{5}
\]
For the other direction, the numbers \(P_{ij}=M_{ij}u_iu_j/\lambda\) form a probability on pairs whose two marginals are \(u_i^2\), by \(Mu=\lambda u\). Weighted AM–GM, or Jensen for the exponential, gives
\[
 \frac{v^{\mathsf T}Mv}{\lambda}
 \ \ge\ \exp\left((\tau-1)\sum_i u_i^2
                         \log\frac{u_i^2}{m_i}\right)\ \ge\ 1 .
\]
The last sum is the relative entropy of the probability vector \(u_i^2\) with respect to \(m_i\), nonnegative by \(\log x\le x-1\). Therefore \(\lambda\le L^\tau\), which is (1).

For arbitrary \(S_p\) operators, truncate each \(H_i\) spectrally and renormalize. The truncated sequence converges in \(S_p\); square roots converge in \(S_{2p}\) by the individual spectral expansions and the normalization tending to one. Products converge in \(S_p\) by Hölder. To preserve the particular top eigenvector in case the top eigenvalue is repeated, use the following equivalent component argument. Edges are the pairs for which \(\beta_{ij}>0\). Across different connected components \(H_i^{1/2}H_j^{1/2}=0\), so their support subspaces are orthogonal. On each component the Perron eigenvalue is simple and the normalized nonnegative eigenvector is unique, including singleton components. Under spectral truncation the block entries converge, and each component's finite-graph connectedness persists eventually, hence its normalized nonnegative top eigenvector converges. The finite-rank estimate passes to that component separately. Any top eigenvector of the original matrix is a weighted sum of such unit vectors on top-eigenvalue components, with weights \(s_\gamma\ge0\), \(\sum s_\gamma^2=1\). The \(S_p\) norm raised to \(p\) sums on the orthogonal support subspaces, each weighted by \(s_\gamma^2\), proving (1) for the given vector.

To see optimality fix \(0<t<1\) and use diagonal matrices indexed by a common coordinate and by \(n\) private coordinates, with \(H_i=t^{1/p}\) on the common coordinate, \((1-t)^{1/p}\) on private coordinate \(i\), and zero elsewhere. Then \(\|H_i\|_{S_p}=1\), and \(\beta_{ij}=t^{1/p}\) for \(i\ne j\). The \(p\)-th power of the optimal synthesis norm is
\[
 1-t+t n^{p-1},
\]
since \(\|\sum_i a_i H_i\|_{S_p}^p=(1-t)\sum a_i^p+t(\sum a_i)^p\) for \(a_i\ge0\), and Hölder is sharp at equal weights. If one used exponent \(c\) in place of \(p'\) in the matrix entries of (1), the putative lower bound to power \(p\) is \((1+(n-1)t^{c/p})^{p-1}\). Divide by \(n^{p-1}\) and let \(n\to\infty\): the needed \(t\ge t^{c(p-1)/p}\) fails when \(c<p'\). This is the common/private indicator example already used by Chen et al. for sharpness in the opposite direction above two.

## 4. Scope and prior

The square-root overlap is essential to the statement. If it is replaced by the direct analogue of Carbery's usual \(\alpha_{ij}=\|H_iH_j\|_{S_{p/2}}^{1/2}\), where \(S_{p/2}\) denotes the Schatten quasi-norm, the stated reverse inequality at its Perron weights already fails for \(4/3<p<2\). Take two rank-one projections with underlying vectors of inner-product modulus \(0<r<1\). They have \(\alpha_{12}=r^{1/2}\), and the Perron weights are equal. The left-hand side to power \(p\) is \(((1+r)^p+(1-r)^p)/2=1+\frac12p(p-1)r^2+O(r^4)\); the proposed right side to power \(p\) is \((1+r^{p'/2})^{p-1}\), larger at sufficiently small \(r\) since \(p'/2<2\). This does not assert a failure at every exponent or for every other weighting rule. Square-root overlaps agree with his original coefficients in the nonnegative scalar case and for commuting positive families.

- A. Carbery, [Almost-orthogonality in the Schatten–von Neumann classes](https://jot.theta.ro/jot/archive/2009-062-001/2009-062-001-007.pdf), §3.2. This is an open-ended question, not a prespecified lower inequality. The result answers it in the positive-family spectral-weighted sense described above.
- Z. Chen, J. de Dios Pont, P. Ivanisvili, J. Madrid, H. Wang, [Almost-Orthogonality in \(L^p\) Spaces: A Case Study with Grok](https://arxiv.org/abs/2605.05192), Thm. 1.1 and Prop. 2.1, and Z. Chen, P. Ivanisvili, J. Madrid, H. Wang, [Carbery's inequality in the Schatten–von Neumann classes](https://arxiv.org/abs/2606.04116), Thm. 1.1. They give upper estimates above two; the latter answers Carbery's separate §3.3, (3.1), precisely.
- E. A. Carlen, R. L. Frank, P. Ivanisvili, E. H. Lieb, [Inequalities for \(L^p\)-norms that sharpen the triangle inequality and complement Hanner's inequality](https://arxiv.org/abs/1807.05599), Thm. 1.1 treats a stronger two-function fixed-weight scalar reverse estimate. Their operator discussion is a different trace inequality. The present theorem is for arbitrary finite families, and for noncommuting positive operators. Targeted searches did not find a prior for the lower spectral estimate (1).
