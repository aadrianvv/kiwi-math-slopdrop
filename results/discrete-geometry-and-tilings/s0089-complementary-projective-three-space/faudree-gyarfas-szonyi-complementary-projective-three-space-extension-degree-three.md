# Complementary projective three-space in every extension degree at least three

Companion to [the affirmative answer to the 1991 Faudree–Gyárfás–Szőnyi existence question](faudree-gyarfas-szonyi-complementary-projective-three-space.md). The same completion now works for every sufficiently large \(q=p^m\) with \(m\ge3\), uniformly in \(p,m\). It does not cover prime fields or extension degree two. This is the same BCC 13.12 project, not the general all-dimensions classification.

## A semilinear construction of the direction lists

It is enough to consider \(p^2+p+1\nmid m\). In the complementary case the original theorem applies once \(m\ge m_0\); if \(m<m_0\) and \(p^2+p+1\mid m\), there are only finitely many fields.

Set \(K=\mathbb F_{p^m}\). Let \(C\) be the \(3\times3\) matrix over \(\mathbb F_p\) of multiplication by a primitive element \(g\) of \(\mathbb F_{p^3}\), and view \(C\) over \(K\). Put \(\sigma(y)=C y^{[p]}\), where \([p]\) takes coordinatewise Frobenius. This invertible semilinear map has no proper nonzero invariant \(K\)-subspace. Indeed, \(\sigma^m=C^m\). The three eigenvalues of \(C^m\) are the distinct \(\mathbb F_p\)-conjugates of \(g^m\), because \(g^m\) lies outside \(\mathbb F_p\) precisely when \(p^2+p+1\nmid m\). If \(3\nmid m\), they still form a single irreducible cubic over \(K\), so \(C^m\) has no proper nonzero invariant \(K\)-subspace. If \(3\mid m\), the eigenvalues lie in \(K\); every \(C^m\)-invariant \(K\)-subspace is a sum of the three distinct eigenspaces, by spectral projections. Coordinatewise Frobenius cycles those eigenspaces, while \(C\) preserves each, so no proper nonempty sum is \(\sigma\)-invariant.

Consequently \(y,\sigma y,\sigma^2y\) form a \(K\)-basis for every \(y\ne0\). If \(y,\sigma y\) are dependent, their span is an invariant line. Otherwise dependence of the three vectors would make their first two span an invariant plane, because \(\sigma\) sends both generators back into the plane and is semilinear and invertible. Thus the \(\mathbb F_p\)-linear map \(I+\sigma+\sigma^2\) is invertible, and we take it as \(T^{-*}\) in the original construction.

The candidate vectors at source normal \(y\) are
\[
 w(r)=r y+r^p\sigma y+r^{p^2}\sigma^2y,\qquad 0\ne r\in K.
\]
We now count *distinct projective directions*: there are exactly \(D=(q-1)/(p-1)\) of them. In the displayed basis two nonzero vectors are scalar multiples precisely when their \(r\)-parameters differ by a factor in \(\mathbb F_p^*\), as comparison of the first and second coordinates shows. For any point \(z\) at infinity, the equation \(w(r)\cdot z=0\) is a nonzero polynomial in \(r\) of degree at most \(p^2\), including the root zero. Hence the number of candidate directions through a given infinity point is at most \(B=(p^2-1)/(p-1)=p+1\).

## The variance-sensitive permutation estimate

Use the conic \(R\), target vacancy line \(L_*\) and uniform bijection \(\phi:\mathcal I\setminus R\to\mathcal I\setminus L_*\) from the original proof. At a fixed \(y\), count the \(D\) candidate lines avoided by the uniform sample of \(\le q+1\) nonexceptional infinity images. The mean is at least \(cD\) exactly as before. Let \(d(z)\) be the number of candidate lines containing \(z\). Replacing a sampled point \(z\) by \(z'\) changes the count by at most \(d(z)+d(z')\), with \(d\le B\), so the Doob increments for ordered sampling have absolute value at most \(2B\).

For the conditional variance, keep the prefix fixed and write \(g(z)\) for the conditional expected final count if \(z\) is exposed next. Coupling completions by transposition gives \(|g(z)-g(z')|\le d(z)+d(z')\). With \(Z,Z'\) conditionally independent uniform choices from the remaining population, the variance is \(\frac12 E[(g(Z)-g(Z'))^2]\le 2E[d(Z)^2]\). In the full projective plane
\[
 \sum_{z\in\mathcal I}d(z)^2=D(q+1)+D(D-1),
\]
since every pair of distinct lines meets in exactly one point. The remaining set has size at least \(q^2-q-1\). Summing the variance bounds across at most \(q+1\) draws gives predictable quadratic variation \(\le C D\), using \(D\le q\). Freedman's martingale inequality bounds the lower-tail probability at \(cD/2\) by \(\exp(-c' D/B)\), for a positive absolute \(c'\). Here \(D/B=(q-1)/(p^2-1)\ge c'' q^{1/3}\) for \(m\ge3\). A union bound over all source directions produces one \(\phi\) with \(\Omega(D)\) candidates for each.

Finally use the same affine reservoir \(A\), hitting every affine plane at most \(s=\lceil10\log q\rceil\) times. Those vacancy points exclude at most \(sB=o(D)\) candidates uniformly, by the same \(D/B\) bound. All affine offset choices follow from the original trace identity, and there are at most two further offsets to avoid from the conic. The proof at the plane at infinity is unchanged.