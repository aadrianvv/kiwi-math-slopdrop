# Weak minimax with no gradient regularity imposed on competitors

December 18, 2026. Appendix to the [smooth angular additive eigenvalue theorem](mazya-anisotropic-large-p-laplace.md) and its [singular-range companion](mazya-anisotropic-large-p-laplace-singular-range.md). It applies for every \(1<p<\infty\). This makes the weak minimax conclusion precise: the competitors may be arbitrary \(W^{1,p}_{\rm loc}\cap L^\infty_{\rm loc}\) distributional subsolutions with boundary blow-up, not assumed locally Lipschitz or continuous. It does not identify a supremum over only classical \(C^2\) competitors.

Let \(F(f)=-\operatorname{div}A(Df)+H(x,Df)\), \(A(P)=|P|^{p-2}P\), with the Hamiltonian from those notes. Write \(c\) for the positive additive eigenvalue and \(v\) for its large solution. We prove
\[
 c=\sup\{b\in\mathbb R:\ w\in W^{1,p}_{\rm loc}(\Omega)\cap L^\infty_{\rm loc}(\Omega),
 \quad F(w)+b\le0,\quad w\to+\infty \text{ at }\partial\Omega\}.
\]
For competitors without a continuous representative, blow-up can be read as uniform essential blow-up in boundary collars. The upper-bound proof in fact does not use their blow-up.

**Strict weak comparison on compact regions.** Suppose on a bounded region \(D\Subset\Omega\), \(U,V\in W^{1,p}(D)\cap L^\infty(D)\), \(DV\) is essentially bounded, and \(F(U)\le F(V)-\delta\) distributionally for some \(\delta>0\). Assume the boundary order \(U\le V\) in a neighborhood of \(\partial D\) inside \(D\), in the almost-everywhere sense. Then \(U\le V\) in \(D\). Thus only the upper comparison function must have bounded gradient.

Indeed if \(L=\mathop{\rm ess\,sup}_D(U-V)>0\), use the nonnegative test \(\varphi=(U-V-k)^+\), \(0<k<L\). The boundary order makes this a compactly supported \(W^{1,p}\cap L^\infty\) test in \(D\); bounded nonnegative mollification and passage by \(W^{1,p}\) convergence and dominated convergence in the Hamiltonian terms are legitimate. Put \(P=DU,Q=DV,R=|P|+|Q|\). The standard monotonicity bound for the \(p\)-flux, obtained by its derivative on the line segment, is
\[
 (A(P)-A(Q))\cdot(P-Q)\ge c_p R^{p-2}|P-Q|^2,
\]
with zero contribution if \(R=0\). As \(D\varphi=P-Q\) almost everywhere on its positivity set, strictness yields
\[
 \delta\int\varphi+c_p\int R^{p-2}|D\varphi|^2
 \le \int [H(x,Q)-H(x,P)]\,\varphi.
\]
On \(|P|\) above a fixed threshold depending on \(\|Q\|_\infty\), the right integrand is nonpositive by the two-sided power growth of \(H\), so discard it. On the remaining region \(R\) is bounded. The derivative growth of \(H\) gives
\[
 |H(x,Q)-H(x,P)|\varphi
 \le C [R^{(p-2)/2}|D\varphi|]\,[R^{p/2}\varphi]
 \le (c_p/2)R^{p-2}|D\varphi|^2+C'R^p\varphi^2 .
\]
Again there is no singular term at \(R=0\): the factors are interpreted as zero there and the quadratic energy is bounded above pointwise by \(R^p\) on the gradient support. Consequently \(\delta\int\varphi\le C''(L-k)\int\varphi\), impossible for \(k\) sufficiently close to \(L\) because \(\int\varphi>0\). This proof uses a strict residual, not a general comparison assertion for arbitrary nonsmooth weak competitors.

**Application.** For any competitor with \(F(w)+b\le0\), use the upper displaced logarithmic barrier \(G_{\sigma,-1}\) of §2 of the main note, plus a constant independent of \(0<\sigma<d_0/4\). Its positive residual dominates the fixed \(b\) uniformly on a sufficiently small collar, by the nonzero-gradient expansion there, valid for all \(p>1\). On compact strips \(\sigma+\eta<d<d_0\), the barrier has bounded gradient; for suitably small \(\eta>0\) its blow-up as \(d\downarrow\sigma\) gives the boundary order in a neighborhood of the inner wall by local essential boundedness of \(w\). A fixed additive constant gives the order near the outer wall for all such \(\sigma\), again by local essential boundedness. Strict comparison, then \(\eta\downarrow0\) and \(\sigma\downarrow0\) along countable sequences, gives
\[
 w(x)\le a(\pi(x))\log(1/d(x))+O(1)
\]
almost everywhere on the collar with one uniform additive bound. This is all the boundary information needed from the competitor.

If \(b>c\), fix \(\varepsilon>0\) small enough that \(\delta=(1-\varepsilon)^{p-1}b-c>0\). Positive homogeneity and nonnegativity of \(H\) give \(F((1-\varepsilon)w)+c\le-\delta\) in distributions; the extra term is \(-\varepsilon(1-\varepsilon)^{p-1}H(x,Dw)\). The upper bound just proved and the asymptotic for \(v\) imply \((1-\varepsilon)w-v\to-\infty\) in essential upper bound at the boundary, since \(a\) has a positive minimum. For any finite \(K\), compare \((1-\varepsilon)w\) with \(v-K\) on \(\{d>h\}\) for sufficiently small \(h>0\). The boundary order holds on an interior strip near \(d=h\), the shift solves the same equation and is locally Lipschitz, and the strict residual is uniform. Letting \(h\downarrow0\) gives \((1-\varepsilon)w\le v-K\) almost everywhere. Taking the countable shifts \(K=1,2,\ldots\) contradicts local finiteness. Thus \(b\le c\); the actual solution \(v\) is an admissible competitor at \(b=c\).
