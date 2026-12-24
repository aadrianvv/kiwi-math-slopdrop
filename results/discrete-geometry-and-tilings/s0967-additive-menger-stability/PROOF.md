# A sharp additive quantitative Menger theorem and the Möbius obstruction

For a finite metric space \((X,d_X)\) and a map \(g:X\to\mathbb R^d\), its additive error means
\(\max_{x,y}|\|g(x)-g(y)\|_2-d_X(x,y)|\). The diameter is normalized to at most one.

**Theorem.** If every subset of size at most \(d+3\) has a map of additive error at most \(\varepsilon\) into \(\mathbb R^d\), then the entire space has such a map of error \(O_d(\sqrt{\varepsilon})\). If the local error is instead measured on squared distances, the global squared-distance error is \(O_d(\varepsilon)\). For every fixed \(d\ge3\) the raw-distance exponent \(1/2\) is optimal. In fact for any fixed testing size \(k\ge d+3\) there are examples which already occur as subsets of \(\mathbb R^{d+1}\) and such that all \(k\)-point tests have error \(O_{d,k}(\varepsilon)\) but every global map to \(\mathbb R^d\) has error at least \(c_d\sqrt{\varepsilon}\). The theorem does not identify the optimal raw exponent in \(d=2\).

This is an additive-error stability result for Menger's classical exact congruence order \(d+3\). For contrast, [Matoušek–Sidiropoulos, Theorem 1.3 and §7, arXiv:0807.2472](https://arxiv.org/abs/0807.2472), give multiplicative local-to-global obstructions in the plane (and discuss higher dimensions), using a nonplanar graph and a different small-distance regime. Their theorem does not imply the additive upper bound or this sharp raw additive modulus on \(\mathbb R^{d+1}\) subspaces. The proof of the upper uses a standard maximum-volume Schur-complement argument, as in [Massei 2021, Lemma 1](https://doi.org/10.1007/s10543-021-00872-1) for a globally positive semidefinite matrix with spectral residual; here only local matrices are positive semidefinite after a tiny diagonal shift, and the residual is controlled locally. The new quantitative obstruction is the thin nonorientable two-sheet construction below.

## 1. Local Gram stabilization gives a global embedding

Prove first the squared-distance formulation with local error \(\xi>0\). Pick \(o\in X\), and write the anchored symmetric matrix
\[
 B_{xy}=\tfrac12(d_X(o,x)^2+d_X(o,y)^2-d_X(x,y)^2),\qquad x,y\ne o .
\]
Each principal submatrix of size at most \(d+2\) is within entrywise \(3\xi/2\) of a positive semidefinite Gram matrix of rank at most \(d\), by applying the local hypothesis including \(o\) and translating the local image of \(o\) to zero. Thus the same difference has operator norm at most \(R=3(d+2)\xi/2\). Put \(M=B+2RI\). Every such principal submatrix of \(M\) is positive definite and has least eigenvalue at least \(R\). For every \((d+1)\)-principal submatrix its last eigenvalue is at most \(3R\), since the respective local Gram matrix has rank at most \(d\).

If there are at most \(d+3\) points the local premise already applies to the whole space. Otherwise choose a \(d\)-index set \(J\) maximizing \(\det A\), \(A=M_{J,J}\), among these positive principal determinants. Use the positive semidefinite global rank-\(d\) Gram model
\[
                    V=M_{\cdot,J}A^{-1}M_{J,\cdot}.
\]
For each \(i\notin J\), the diagonal residual \(M_{ii}-V_{ii}\) equals \(\det M_{J\cup i,J\cup i}/\det A\) by the Schur formula. In this \((d+1)\)-principal submatrix the product of the first \(d\) eigenvalues is bounded by the sum of all products of \(d\) eigenvalues, which is the sum of its \(d\)-principal minors. Each of these is at most \(\det A\). Together with the last eigenvalue bound this gives
\[
            0\le M_{ii}-V_{ii}\le3(d+1)R .
\]
For two different indices \(i,j\notin J\), their \(2\times2\) residual block is positive semidefinite by the Schur complement of \(A\) in the local matrix on \(J\cup\{i,j\}\), which has size \(d+2\). Hence its off-diagonal entry is bounded in absolute value by the geometric mean of its diagonals. Entries incident with \(J\) have zero residual. It follows that
\(\|B-V\|_{\max}\le(3d+5)R\). A Gram realization of \(V\) in \(\mathbb R^d\), and \(g(o)=0\), thus gives squared-distance error at most \(4(3d+5)R=O_d(\xi)\). The proof did not assume global positivity of \(M\). If local squared error is zero, one may use \(\xi\downarrow0\) and compactness of the finitely many anchored coordinates to recover the exact theorem.

For the raw-distance hypothesis with \(\varepsilon\le1\) and diameter at most one, squaring incurs local error at most \(3\varepsilon\). Apply the preceding result and \(|\sqrt a-\sqrt b|\le\sqrt{|a-b|}\) for \(a,b\ge0\). The range \(\varepsilon>1\) can use the zero map.

## 2. The finite two-sheet Möbius obstruction

Let \(d\ge3\), use \(\mathbb R^{d+1}=\mathbb R^{d-1}\oplus\mathbb R^2\), and abbreviate
\[
 c(\theta)=(\cos\theta,\sin\theta,0,\ldots,0)\in\mathbb R^{d-1},\qquad
 v(\theta/2)=(\cos(\theta/2),\sin(\theta/2)).
\]
For \(0<\delta\le1\), take
\[
 p^\pm(\theta)=\big(c(\theta),\ \pm\delta v(\theta/2)\big)
\]
at the angles \(\theta_i=2\pi i/N\), \(0\le i<N\), with \(N=\lceil64\pi/\delta\rceil\). Include rigid base anchors \(b_0=(0,0)\) and \(b_j=(e_j,0)\) for \(1\le j\le d-1\). Give these points their actual Euclidean distances in \(\mathbb R^{d+1}\). Their diameter is at most 3 and all the labels are distinct. The sheets satisfy \(p^+(\theta+2\pi)=p^-(\theta)\) and vice versa, despite the base circle closing normally.

### Each fixed-size test can cut at an empty seam

Take a test set of at most \(k\) sites. If it contains only anchors it embeds exactly. Among its at most \(k\) distinct fibre angles choose a largest vacant open circular gap of length \(g\ge2\pi/k\); lift all represented angles to an interval of length at most \(2\pi-g\) by cutting through this gap. When an angle is shifted by \(2\pi\), switch the sign describing its fibre coordinate, so the underlying point is unchanged. Now put every test fibre site at \((c(\theta),\sigma\delta)\in\mathbb R^{d-1}\oplus\mathbb R\), using its sign \(\sigma\) after the lift; put every anchor at its base position with final coordinate zero. All distances involving an anchor are exact.

For two fibre sites at lifted angular difference \(a=|\theta-\phi|\), their two squared distances differ in absolute value by exactly
\[
                       2\delta^2(1-\cos(a/2)),
\]
for either agreement or disagreement of the signs. If \(a=0\) they coincide exactly as distances. If \(a>0\), each length is at least the common base chord \(2\sin(a/2)>0\), so the raw error is at most
\[
 \frac{\delta^2}{2}\tan(a/4)
       \le \frac{\delta^2}{2}\cot(g/4)\le\frac{2\delta^2}{g}
       \le \frac{k}{\pi}\delta^2 .                                          \tag{1}
\]
For clarity, the calculation uses \(0<a\le2\pi-g\) and
\((1-\cos(a/2))/\sin(a/2)=\tan(a/4)\); it therefore covers near-coincident base points without a spurious inverse-small-chord loss. In fact the relative squared error on a fibre pair is at most \(\delta^2/(4\sin^2(g/4))\), so for fixed \(k\) these test embeddings also have \(1+O_k(\delta^2)\) multiplicative distortion.

### There is no global cut in \(\mathbb R^d\)

Suppose a global map \(f\) into \(\mathbb R^d\) has additive error \(E\le c_d\delta\), choosing \(c_d>0\) below. For \(E\le1\) and original diameter at most 3, every squared-distance error is at most \(7E\). Let \(H\) be the span of the anchor vectors \(a_j=f(b_j)-f(b_0)\), \(1\le j\le d-1\). Their Gram matrix differs entrywise from the identity by at most \(11E\), by polarization. If \(E\le1/[22(d-1)]\), this Gram matrix has least eigenvalue at least \(1/2\). Thus \(H\) is exactly a \((d-1)\)-plane. Fix a unit normal \(n_0\).

Put \(w_i=f(p^+(\theta_i))-f(p^-(\theta_i))\). The two original fibre sites at one angle have equal distances to every anchor. Subtracting their squared-distance differences at \(b_j\) and at \(b_0\), and polarizing, gives
\[
 |\langle w_i,a_j\rangle|\le14E,\qquad
 \|\operatorname{proj}_H w_i\|_2\le14\sqrt{2(d-1)}\,E .
\]
The second inequality uses the inverse anchor Gram matrix. The total separation in the image is at least \(2\delta-E\). For example choose
\[
 c_d=\min\left\{\frac1{16},\,\frac1{22(d-1)},\,\frac1{28\sqrt{2(d-1)}}\right\}.
\]
Then the projected difference has size at most \(\delta/2\), and the signed normal separation \(\nu_i=\langle n_0,w_i\rangle\) has modulus at least \(\delta\).

Continue the indexing to \(i=N\) using \(\theta_N=2\pi\), i.e. the actual input labels \(p^+(\theta_N)=p^-(\theta_0)\) and \(p^-(\theta_N)=p^+(\theta_0)\). Along either labelled sheet, including the step to this final relabelled pair, consecutive original sites are at distance at most \(\delta/16\): angular step at most \(\delta/32\), and speed of \(p^\pm\) at most 2. Thus their image distances along each sheet are at most \(\delta/16+E\le\delta/8\). It follows that \(|\nu_{i+1}-\nu_i|\le\delta/4\); their sign cannot change because all have modulus at least \(\delta\). But \(\nu_N=-\nu_0\), a contradiction.

Dividing original distances by 3 normalizes the diameter to at most one without changing error orders. For fixed \(k\), take \(\delta\) proportional to \(\sqrt\varepsilon\) in (1). This proves the optimality assertion, with only \(O(\varepsilon^{-1/2})\) test-space sites for fixed \(d,k\). The construction is a finite Euclidean metric throughout, not the intrinsic geodesic metric of a physical paper Möbius strip.

**Scope.** A targeted search of primary approximate-Menger literature (including additive error, local-to-global low-dimensional distance matrices and Möbius metrics) and the relevant AI-math collections did not locate the sharp additive statement or this obstruction. The positive-semidefinite maximum-volume algebra and the exact zero-error case are credited above. No multiplicative guarantee or claim of a sharp \(d=2\) raw exponent is made.