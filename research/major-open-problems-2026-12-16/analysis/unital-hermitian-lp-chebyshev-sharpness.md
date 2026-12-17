# Sharp matrix-order threshold for unital Hermitian even-\(L_p\) rigidity

Research companion, 17 December 2026. Independent proof audit passed; final priority checking remains separate. This sharpness supplement belongs to the same entry as the [unital Hermitian rigidity theorem](unital-hermitian-lp-embedding-rigidity.md), not a separate placement.

**Theorem.** For every \(N\ge2\) there is a three-dimensional real linear subspace \(V_N\subset \operatorname{Herm}_N(\mathbb C)\), containing \(I_N\) and a noncommuting pair, with the following simultaneous property: \(V_N\) is linearly isometric into real commutative \(L_{2k}\) for all integers \(1\le k<N\). The embedding can use the same \(2N\) real linear coordinate functions for every such exponent (with the uniform probability normalization). Moreover \(s(V_N)=N\), where \(s(V)\) is the maximum number of distinct eigenvalues of one element of \(V\).

Together with the rigidity result at \(k\ge s(V)\), this proves that the least matrix order of any noncommuting unital Hermitian \(L_{2k}\)-embeddable subspace is exactly \(k+1\), even restricting to dimension three and real symmetric matrices. In particular the matrix-order cutoff \(2k\ge2N\) is sharp. This does not claim optimal exponents in each prescribed subspace dimension \(d>3\).

**Construction and moment identity.** Put
\[
  \theta_j=\frac{(2j-1)\pi}{2N},\qquad c_j=\cos\theta_j\quad(1\le j\le N).
\]
The \(N\) numbers \(c_j\) are distinct and symmetric under negation, with a single zero exactly when \(N\) is odd. For each of the positive \(c_j\), take one \(2\times2\) block in each of \(A,B\), respectively
\[
     A_j=c_j\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
     B_j=c_j\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\]
In odd order add one simultaneous \(1\times1\) zero block. Thus \(A,B\) have order \(N\), are real symmetric, and fail to commute on every positive block, of which there is at least one. The matrices \(I_N,A,B\) are linearly independent on the first positive block alone. Let \(V_N\) be their real span. The eigenvalues of \(xA+yB\) are exactly \(r c_j\) for \(r=(x^2+y^2)^{1/2}\), since each Pauli block has eigenvalues \(\pm c_j r\); the odd zero block contributes the remaining eigenvalue. In particular \(A\) has all \(N\) distinct eigenvalues.

For a real polynomial \(P\) of degree \(<2N\), \(P(\cos\theta)\) is an even trigonometric polynomial with frequencies of absolute value \(<2N\). Extend the angles by \(\theta_j=(2j-1)\pi/(2N)\) for \(1\le j\le 2N\). The latter angles are a rotate of the complete equally spaced \(2N\)-point circle; by the geometric series their normalized average agrees with circular Haar average on all frequencies \(|m|<2N\). The second \(N\) angles give the same cosine multiset as the first \(N\) by reflection. Thus the usual equal-weight Gauss–Chebyshev formula in this setting is
\[
  \frac1N\sum_{j=1}^N P(c_j)
   =\frac1{2\pi}\int_0^{2\pi}P(\cos\theta)\,d\theta.
\]
At \(P(t)=(u+rt)^{2k}\) this proves, for normalized trace \(\tau=\operatorname{tr}/N\),
\[
 \tau|uI_N+xA+yB|^{2k}
   =\frac1{2\pi}\int_0^{2\pi}|u+x\cos\theta+y\sin\theta|^{2k}\,d\theta.
\]
The identity uses evenness of \(2k\) and rotation invariance of the circular integral, and also holds when \(r=0\). The integrand is a trigonometric polynomial with frequencies \(|m|\le2k<2N\), so the integral can again be replaced by the average at all \(2N\) angles \(\theta_j\). Therefore the fixed linear map
\[
 uI_N+xA+yB\longmapsto
 (u+x\cos\theta_j+y\sin\theta_j)_{j=1}^{2N}
\]
is an isometry to the uniformly weighted real \(\ell_{2k}^{2N}\) for every \(1\le k<N\). Injectivity follows from the equal positive-definite norms, or from the distinct constant, cosine and sine modes on this grid.

**Rigidity direction, for reference.** In any \(L_{2k}\) representation of a unital real subspace, turn the image \(g_0\) of \(I_N\) into the density \(|g_0|^{2k}\) of one probability space and take ratios \(Y_D=g_D/g_0\) on its support. Expanding the norm polynomial along \(tI_N+D\) gives the mixed homogeneous moments \(\int g_0^{2k-j}g_D^j=\tau(D^j)\) for \(0\le j\le2k\). If the distinct eigenvalues of \(D\) are \(\lambda_1,\ldots,\lambda_s\) with \(s\le k\), the nonnegative test \(g_0^{2k-2s}\prod_\ell(g_D-\lambda_\ell g_0)^2\) has integral zero by those moments. Its prefactor at \(k=s\) is the constant \(1\), including on \(g_0=0\). On the probability space of the ratio, the support therefore consists of eigenvalues; the lower moments fix its weights by Vandermonde. The joint law of ratios for a basis has finite support, and a separating direction shows each weight is an integer multiple of \(1/N\). Repeating these atoms yields a fixed list of affine eigenvalue branches for every pencil \(D+tE\). Hermitian property L forces commutation: a top spectral line on an open interval exposes a single common eigenvector by equality in the Rayleigh bound at an interior time; remove that branch and induct on the invariant orthogonal complement. See the main note's full proof and its Wigner-positivity and property-L references.

The quadrature used here is classical. Heinävaara's two-dimensional (nonunital) spectral-measure theorem, [arXiv:2310.03227](https://arxiv.org/abs/2310.03227), addresses a different dimension assumption; adjoining the identity is the distinction. The specific Pauli-block realization of the sharp unital finite-order cutoff did not turn up in a targeted literature check; priority remains provisional.
