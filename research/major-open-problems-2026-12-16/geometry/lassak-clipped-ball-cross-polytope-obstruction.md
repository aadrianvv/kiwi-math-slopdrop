# Lassak's specified clipped ball is not a better Banach–Mazur center

Research proof, December 2026. [Lassak, *Approximation of convex bodies by parallelotopes*, Bull. Polish Acad. Sci. Math. 39 (1991), 219–223, p. 222](https://www.researchgate.net/profile/Marek-Lassak/publication/265370726_Approximation_of_convex_bodies_by_parallelotopes/links/5fa0259392851c14bcfca0b6/Approximation-of-convex-bodies-by-parallelotopes.pdf#page=4) proposes the specific candidate \(W'_n=\sqrt{1+1/n}B_2^n\cap[-1,1]^n\) for a center whose maximal Banach–Mazur distance is less than \(\sqrt n\). [The Lassak–Szarek survey, §7.2 p. 42](https://arxiv.org/pdf/2611.21947#page=42) restates precisely this conjecture. We refute it in every dimension \(n\ge26\): the standard cross-polytope is at distance exactly \(\sqrt n\). This is compatible with, and distinct from, [the affirmative existential answer to their Problem 7(i)](lassak-symmetric-banach-mazur-radius-strict-improvement.md) using other centers.

**Theorem.** For \(n\ge26\), \(d_{\rm BM}(W'_n,B_1^n)=\sqrt n\), where \(B_1^n=\{x:\sum_i|x_i|\le1\}\). More generally, fix \(C>0\) and \(0<\eta<1\). For all sufficiently large \(n\), any origin-symmetric body \(W\) satisfying
\[
 rB_2^n\subset W\subset B_2^n,\qquad r^2=\frac{n}{n+C},
\]
and containing all sphere points outside at most \(2^{(1-\eta)n}\) antipodal pairs of open caps of the form \(\{|u\cdot x|>r\}\), also satisfies \(d_{\rm BM}(W,B_1^n)=\sqrt n\). The caps can have arbitrary axes.

## 1. A constant fraction of the sign witnesses must lie in cut caps

For origin-symmetric bodies the distance can use centered linear sandwiches: if \(a+T B_1^n\subset W\subset b+\lambda T B_1^n\), the two translations can be averaged with their negatives by symmetry and convexity, preserving both inclusions. Thus suppose that \(T B_1^n\subset W\subset \lambda T B_1^n\), where \(T\) is invertible and \(\lambda<\sqrt n\). Put \(G=T^{\mathsf T}T\); for each sign vector \(s\in\{-1,1\}^n\) set \(y_s=T^{-\mathsf T}s\). The inner inclusion gives \(\operatorname{tr}G\le n\), since the columns of \(T\) lie in \(W\subset B_2^n\). The outer inclusion gives
\[
             r|y_s|\le h_W(y_s)\le\lambda<\sqrt n
              \quad\Longrightarrow\quad |y_s|^2<n+C.                    \tag{1}
\]
For uniform signs, \(\mathbb E|y_s|^2=\operatorname{tr}(G^{-1})\ge n\) by Cauchy–Schwarz and \(\operatorname{tr}G\le n\).

In fact at least \(2^n/324\) signs have \(|y_s|^2\ge n\). To verify this, set \(X=|y_s|^2-\mathbb E|y_s|^2\). If \(\|X\|_2=0\), all signs qualify. Otherwise the degree-two [Bonami inequality](https://doi.org/10.5802/aif.357) gives \(\|X\|_4\le 3\|X\|_2\), and interpolation gives \(\|X\|_2\le\|X\|_1^{1/3}\|X\|_4^{2/3}\), so \(\mathbb E X_+=\|X\|_1/2\ge\|X\|_2/18\). By Cauchy–Schwarz \(\mathbb P(X>0)\ge1/324\). If a qualifying \(s\) has \(y_s/|y_s|\in W\), then \(h_W(y_s)=|y_s|\ge\sqrt n\), contradicting (1). Hence all these sign directions \(y_s/|y_s|\) lie in the open cut caps.

## 2. Each cap captures only polynomially many signs

Let \(\gamma_i\) be the eigenvalues of \(G\). By (1) and the trace bound,
\[
                     \sum_i(\gamma_i+\gamma_i^{-1}-2)\le C .
\]
If the least and greatest eigenvalues differ, their two contributions satisfy, by averaging the cosines hyperbolic of their logarithms with opposite signs,
\[
 4\cosh(\log\kappa)-4\ \le\ C,\qquad
              \kappa=\sqrt{\gamma_{\max}/\gamma_{\min}} .
\]
If they agree then \(\kappa=1\). In particular \(C=1\) gives \(\kappa\le2\), and \(\kappa\) is bounded by a constant depending only on \(C\) in general. The normalized map \(\Phi(x)=T^{\mathsf T}x/|T^{\mathsf T}x|\) on the unit sphere is \(\kappa\)-Lipschitz in Euclidean distance, since for nonzero \(a,b\)
\[
   \left|\frac a{|a|}-\frac b{|b|}\right|^2
 =\frac{|a-b|^2-(|a|-|b|)^2}{|a||b|},
\]
and \(\Phi(y_s/|y_s|)=s/\sqrt n\). A single cap about one signed axis with cutoff \(r\) has Euclidean diameter at most \(2\sqrt{1-r^2}\). Thus any two signs mapped into this cap in the \(y_s\) directions have Hamming distance at most
\[
                      \kappa^2 n(1-r^2)\ <\ \kappa^2 C.                 \tag{2}
\]
The equality between squared sign-vector distance divided by \(4\) and Hamming distance gives (2) after rescaling. Consequently each cap captures at most \(\sum_{j=0}^{J_C}\binom nj=O_C(n^{J_C})\) sign vectors, for an integer \(J_C\) depending only on \(C\): choose one captured sign and use its Hamming ball. At most \(2^{(1-\eta)n}\) cap pairs then cannot capture \(2^n/324\) signs for large enough \(n\). This proves the general lower bound.

For Lassak's body, scale by \((1+1/n)^{-1/2}\) to get \(W=B_2^n\cap r[-1,1]^n\) with \(C=1\). There are exactly \(2n\) caps, and (2) gives Hamming distance at most three. At \(n=26\),
\[
 324\cdot 2n\sum_{j=0}^3\binom nj=49{,}735{,}296< 2^{26}.
\]
The inequality persists for all larger \(n\): the factor \(n\sum_{j=0}^3\binom nj\) increases by a ratio at most \((n+1)^2/[n(n-2)]<2\) at each next step. This proves the explicit lower threshold.

## 3. An orthogonal cross-polytope gives the upper bound

For the coordinate caps take an orthogonal matrix with entries bounded by \(\sqrt{2/n}\): for instance column \(0\) is constant \(1/\sqrt n\) and entries in columns \(j=1,\ldots,n-1\) are \(\sqrt{2/n}\cos(\pi(i+1/2)j/n)\), \(0\le i<n\). Orthogonality follows from the finite cosine product identity and \(\sum_{i=0}^{n-1}\cos(\pi(i+1/2)l/n)=0\) for integers \(0<l<2n\) (the corresponding geometric series is zero or purely imaginary). For \(n\ge3\), \(\sqrt{2/n}\le r\), so each signed column belongs to the clipped ball \(W\). For the general caps, a Haar uniform orthogonal frame avoids all cuts in its \(n\) signed column pairs with positive probability for large \(n\): the normalized area of a single one-sided cap of threshold \(r\) is at most \(O(\sqrt n)(1-r^2)^{(n-1)/2}\), by integrating the density proportional to \((1-t^2)^{(n-3)/2}\) on \(r<t<1\) and using \(1-r\le1-r^2\). The union bound over at most \(2n\cdot2^{(1-\eta)n}\) frame-column/cap tests therefore tends to zero. In either case the resulting orthogonal matrix \(O\) has \(O B_1^n\subset W\subset B_2^n\subset\sqrt n O B_1^n\). This proves the upper bound and the theorem. \(\square\)

No smaller dimension is claimed for the 1991 candidate. A search by the exact candidate, the cited primary article, and the cross-polytope comparison did not locate an earlier proof; the November 2026 survey still reports the candidate conjecture as open.