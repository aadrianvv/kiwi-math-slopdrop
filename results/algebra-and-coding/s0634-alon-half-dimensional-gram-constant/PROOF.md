# Alon’s half-dimensional Gram approximation at the \(n^{-1/2}\) scale

**Source and scope.** In the [2017 Oberwolfach Combinatorics report, Problem Session (3), printed p. 75](https://ems.press/content/serial-article-files/46666#page=71), Noga Alon conjectures that the inner products of \(n\) unit vectors in \(\mathbb R^n\) can all be approximated in \(\mathbb R^{n/2}\) to additive error \(1000/\sqrt n\). We prove this with constant 16, exact preservation of the norms, and target \(\lfloor n/2\rfloor\) for every \(n\ge2\). The question is same-family Gram approximation. [Alon–Klartag, Theorems 1.2 and 2.5](https://arxiv.org/pdf/1610.00239) have distinct left and right vectors in the \(\Theta(n)\)-dimensional, \(O(n^{-1/2})\)-error bipartite regime; taking the two input families equal does not make the two output families equal. The perturbation count for the spectral box below is the Barvinok–Pataki method, in the eigenvalue-capped form of [Tantipongpipat–Samadi–Singh–Morgenstern–Vempala, Theorem 1.7 and Corollary 2.1](https://proceedings.neurips.cc/paper_files/paper/2019/file/2201611d7a08ffda97e3e8c6b667a1bc-Paper.pdf#page=5). The additional step here is to count only the active entry constraints, via the Frobenius energy of the spectral tail. [Vishesh Jain, *The Sharp Dimension Bound in the Johnson–Lindenstrauss Lemma* (August 2026), Theorems 1.1–1.2](https://arxiv.org/pdf/2608.13782#page=3) already imply the same-family half-dimensional \(O(n^{-1/2})\) scale with an unspecified absolute constant, even with exact unit norms after normalization. For Theorem 1.1, include the origin and use distortion \(\epsilon=K/\sqrt n\) with \(K\) a sufficiently large absolute constant; its dimension bound is below \(\lfloor n/2\rfloor\) for large \(n\). Rescale the embedding, then use polarization and normalize its images of unit vectors. Small \(n\) can be absorbed into the absolute error constant. This note gives the explicit constant 16 via a short exact-diagonal rank argument rather than a new asymptotic scale. We do not infer an explicit numerical constant from Jain's stated theorem.

## 1. A rank bound for arbitrary Gram matrices

Let \(G\) be a real \(n\times n\) positive semidefinite matrix of trace \(T\), and fix \(L,\varepsilon>0\). There is a positive semidefinite \(H\) with the same diagonal as \(G\) and \(\max_{i,j}|H_{ij}-G_{ij}|\le\varepsilon\), such that
\[
 \operatorname{rank}H\le
 \frac{T}{L}+\sqrt{2n+\frac{2LT}{\varepsilon^2}}.
 \tag{1}
\]
It can be chosen with \(\ker G\subseteq\ker H\).

Decompose \(G=G_{\rm top}+G_0\) by keeping exactly the eigenvalues greater than \(L\) in \(G_{\rm top}\). Thus \(0\preceq G_0\preceq L I\). Write \(U=\operatorname{im}G_0\), and let \(P_U\) be its orthogonal projector. Choose an extreme point \(B\) of the nonempty compact convex set
\[
 \left\{B:\ 0\preceq B\preceq L P_U,\quad
 B_{ii}=(G_0)_{ii}\ (1\le i\le n),\quad
 |B_{ij}-(G_0)_{ij}|\le\varepsilon\ (i<j)\right\}.
\]
It contains \(G_0\). Both \(B\) and \(G_0\) have trace \(T_0=\operatorname{tr}G_0\), and \(\operatorname{tr}(BG_0)\ge0\) by positive semidefiniteness. Hence
\[
 \|B-G_0\|_F^2\le L\operatorname{tr}B+L\operatorname{tr}G_0=2LT_0.
\]
If \(m\) unordered off-diagonal pairs are at one of their two interval bounds, then \(2m\varepsilon^2\le 2LT_0\).

Let \(r\) be the number of eigenvalues of \(B\) strictly between 0 and \(L\), and \(b\) the multiplicity of \(L\). Symmetric perturbations supported on the \(r\)-dimensional interior eigenspace form a space of dimension \(r(r+1)/2\). If this exceeds \(n+m\), a nonzero perturbation \(D\) can preserve all diagonal and active off-diagonal entries. For both \(B+\eta D\) and \(B-\eta D\) the spectral bounds persist for small \(\eta>0\), by the positive spectral margins in that eigenspace. There are only finitely many inactive entries, all with positive margins, so they also persist for sufficiently small \(\eta\). This contradicts extremality. Thus \(r(r+1)/2\le n+LT_0/\varepsilon^2\). Also \(bL\le T_0\) and \(L\operatorname{rank}G_{\rm top}\le T-T_0\). Set \(H=G_{\rm top}+B\). Its rank is at most \(T/L+r\), proving (1), and its diagonal, error and kernel assertions follow by construction.

## 2. The stated dimension and quantitative scope

For the original unit vectors, \(T=n\). With \(L=8\) and \(\varepsilon=16/\sqrt n\), (1) yields
\[
 \frac{\operatorname{rank}H}{n}\le\frac18+\sqrt{\frac2n+\frac1{16}}<\frac12
 \qquad(n\ge64).
\]
Gram vectors for \(H\) have norm one and can be taken in \(\mathbb R^{\lfloor n/2\rfloor}\). On this range they may even be obtained by a single data-dependent linear map on the input span: \(\ker G\subseteq\ker H\) ensures every linear relation among the input vectors holds among the output vectors. For \(2\le n\le64\), choosing all output vectors equal to one fixed unit vector gives error at most \(2\le16/\sqrt n\); the linear-map assertion is not needed in these small cases.

More generally, for \(T\le n\), the choice \(L=(n\varepsilon^2)^{1/3}\) gives rank at most \(\sqrt{2n}+(1+\sqrt2)n^{2/3}\varepsilon^{-2/3}\), with exact diagonal and absolute entry error. In particular the rank is \(o(n)\) whenever \(\sqrt n\,\varepsilon\to\infty\), even when that divergence is arbitrarily slow. This is an additive Gram-matrix statement, not a claim of the same dimension for relative distortion of arbitrarily short distances, or of the optimal rank tradeoff at all errors.
