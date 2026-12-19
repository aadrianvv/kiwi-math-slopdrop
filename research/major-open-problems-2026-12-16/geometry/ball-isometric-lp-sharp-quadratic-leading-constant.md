# Sharp quadratic leading constant for exact \(\ell_p\) embedding dimension above two

For \(1\le p<\infty\), let \(m_p(n)\) be the least \(d\) such that every \(n\)-point subset of a real \(L_p\) space embeds isometrically into real \(\ell_p^d\), with no linearity requirement on the embedding. For every \(2<p<\infty\) and \(n\ge7\), we construct an \(n\)-point subset of \(\ell_p^{\,\binom{n-2}{2}}\) that does not embed isometrically into any smaller \(\ell_p^d\). Since Ball's universal upper bound is \(\binom n2\), this gives
\[
  \binom{n-2}{2}\le m_p(n)\le\binom n2,\qquad
  \lim_{n\to\infty}\frac{m_p(n)}{n^2}=\frac12 .
\]
The two-sided finite lower/upper bounds are uniform over \(2<p<\infty\). Ball's own bounds give the same leading limit for \(1\le p<2\), whereas \(m_2(n)=n-1\).

**Scope and priority.** [Ball, *Isometric embedding in \(\ell_p\)-spaces* (1990), p.306](https://www.sciencedirect.com/science/article/pii/S019566981380131X), explicitly left the order for \(2<p<\infty\) unresolved and suggested it might be linear. The order \(\Theta(n^2)\), and hence the negative answer to that suggestion, was already established in the September 23, 2026 manuscript [*Subpolynomial dimension reduction in \(L_p\)*, (1.3) and §8.3](https://github.com/openai/math/blob/main/preprints/Subpolynomial-dimension-reduction-in-Lp-September-23-2026/paper.pdf), namely the lower bound \(\lfloor(n-1)/4\rfloor^2\) by an antipodal row-and-column example. What is proved here is the sharp leading constant \(1/2\) and a lower bound within \(2n-3\) of Ball's upper bound. The exposed-cone strategy follows Ball's framework, but for \(p>2\) its equality rays now come from balanced sign patterns. No approximate embedding or exact finite formula for the universal maximum is claimed.

## 1. Sharp complete-difference inequality and its equality cases

Write \(T:\mathbb C^M\to\mathbb C^{\binom M2}\) for \(Tx=(x_i-x_j)_{i<j}\). For every even \(M\ge2\) and \(2<p<\infty\),
\[
 \sum_{i<j}|x_i-x_j|^p\ \le\ 2^{p-2}M\sum_i|x_i|^p
 \qquad(x\in\mathbb R^M).                                             \tag{1}
\]
The nonzero equality vectors are exactly those with half the entries \(a\), half \(-a\), for one \(a>0\). To show this, the endpoint norms are bounded by \(\sqrt M\) at exponent 2 (use \(\sum_{i<j}|x_i-x_j|^2=M\sum_i|x_i|^2-|\sum_i x_i|^2\)) and 2 at exponent \(\infty\). Riesz–Thorin gives (1).

Here is the equality step explicitly. Normalize a nonzero equality vector \(x\) by \(\|x\|_p=1\), and take the real dual norming vector \(y\) for \(Tx\), with \(\|y\|_{p'}=1\), \(p'=p/(p-1)\), and \(y_e\ne0\) exactly on the edges \(e\) for which \((Tx)_e\ne0\). In the strip \(0\le \Re z\le1\) set
\[
 x_i(z)=\operatorname{sgn}(x_i)|x_i|^{p(1-z)/2},\qquad
 y_e(z)=\operatorname{sgn}(y_e)|y_e|^{p'(1+z)/2},
\]
each identically zero at a zero entry. The analytic function
\[
 F(z)=M^{-(1-z)/2}2^{-z}\sum_e(Tx(z))_e\,y_e(z)
\]
is bounded on the closed strip and has modulus at most 1 on its boundary by the endpoint estimates and Hölder. Equality at \(z=1-2/p\) gives \(F=1\) identically by three-lines and the maximum modulus principle. At \(z=1\) the terms have weights \(|y_e|^{p'}\) summing to one, and their other factors have modulus at most one. Therefore \(|\operatorname{sgn}(x_i)-\operatorname{sgn}(x_j)|=2\) whenever \(x_i\ne x_j\). As \(Tx\ne0\), this forces exactly two values \(a,-b\) with \(a,b>0\). If their multiplicities are \(r,s\), then
\[
 \frac{rs(a+b)^p}{ra^p+sb^p}
 \ \le\ \big(r^{1/(p-1)}+s^{1/(p-1)}\big)^{p-1}
 \ \le\ 2^{p-2}M.
\]
The first step is the two-term weighted Hölder inequality. Strict concavity in the second gives \(r=s\), and equality in the first now gives \(a=b\). Conversely equal opposite multiplicities and magnitudes give equality by substitution.

## 2. A finite face and its exact rank

Use vertices \(o,1,\ldots,m\), where \(m=n-1\), and regard the \(p\)-th powers of pair distances as a vector. Set \(w_i=1\) for \(i<m\); let \(w_m=1\) if \(m\) is even and \(w_m=2\) if \(m\) is odd. Then \(W=\sum_i w_i\) is even. For any one scalar coordinate, translate its value at \(o\) to zero. Applying (1) with \(x_i\) repeated \(w_i\) times proves the linear inequality for its distance-power vector \(b\):
\[
 \sum_{i<j}w_iw_j b_{ij}\ \le\ 2^{p-2}W\sum_i w_i b_{oi}.             \tag{2}
\]
It follows by summing that (2) holds for every finite-coordinate \(L_p\) distance-power vector as well. If a realization achieves equality, every coordinate itself achieves equality in (2). The possible nonzero coordinate distance-power vectors are therefore positive multiples of
\[
 R_S=(b_{oi}=1 \text{ for each }i;\ b_{ij}=2^p\mathbf1_{\{|S\cap\{i,j\}|=1\}}),
 \qquad \sum_{i\in S}w_i=W/2.
\]
Complementary sets give the same ray. Thus choose \(m\in S\). Write \(s=m-1=n-2\), \(x_i=\mathbf1_{i\in S}\) for \(1\le i\le s\), and \(k=W/2-w_m\). Since \(n\ge7\), \(2\le k\le s-2\), and the representatives are precisely the full Boolean slice \(\sum_i x_i=k\).

Remove the fixed \(2^p\) factors in the non-anchor coordinates by one invertible diagonal linear map. The coordinate functions of the resulting rays \(Q_S\) yield \(1\) from an anchor coordinate, \(x_i\) from \(1-(Q_S)_{im}\), and \(x_ix_j\) from \((x_i+x_j-(Q_S)_{ij})/2\). Conversely every coordinate is a polynomial of degree at most two on the slice. The constants and linear functions are in the span of the pair monomials, since \(\sum_{i<j}x_ix_j=\binom k2\) and \(\sum_{j\ne i}x_ix_j=(k-1)x_i\). Moreover the pair monomials are independent there: if \(\sum_{i<j} a_{ij}x_ix_j=0\) identically, compare a \((k-1)\)-set \(U\) avoiding \(i,j\) enlarged by either \(i\) or \(j\). This gives \(\sum_{\ell\in U}(a_{i\ell}-a_{j\ell})=0\) for every such \(U\). Because \(1\le k-1<s-2\), these entries are all equal by swapping one element of \(U\), hence all are zero. Varying \(i,j\) shows all \(a_{ij}\) equal, and evaluating on a \(k\)-set shows they vanish. Consequently the span of the \(R_S\) has exact dimension \(R=\binom{s}{2}\).

## 3. An explicit configuration with no smaller embedding

Take the lexicographically greedy basis \(Q_{S_1},\ldots,Q_{S_R}\) of the integer ray vectors just obtained, and set \(B=N!+2\) for \(N=\binom n2\). For \(1\le i\le m\), define \(v_i\in\mathbb R^R\) by
\[
 (v_i)_t=
 \begin{cases}
 B^{t/p}, & i\in S_t,\\
 -B^{t/p},& i\notin S_t ,
 \end{cases}
 \quad 1\le t\le R,\qquad v_o=0 .
\]
These are distinct: the reference distances are positive; for any \(i\ne j\) some allowed ray separates them, so some basis ray does, since the basis spans all rays. Here a regular pair is separated by a suitable \(k\)-subset, and a regular vertex is separated from \(m\) by omitting it. This configuration has distance-power vector \(\sum_{t=1}^R B^t R_{S_t}\), on the equality face (2).

The scaled vector \(\sum_t B^t Q_{S_t}\) lies in no span of fewer than \(R\) rays. Indeed, given such a span, of dimension \(a<R\), choose independent generators for it and a basis ray outside it. Choose \(a+1\) coordinate rows whose determinant on these \(a+1\) columns is nonzero. Expanding in the last column gives an integer linear functional vanishing on the given span and nonzero on the chosen outside ray, with each coefficient at most \(a!\) in absolute value. Since all coordinates of every \(Q_S\) are 0 or 1, each ray evaluation has absolute value at most \((a+1)!\le N!\). In its evaluation on \(\sum_t B^tQ_{S_t}\), the highest nonzero digit has magnitude at least one, and \(B>N!+1\) ensures it dominates the sum of all earlier digits. This contradicts membership in the span. In any isometric embedding into real \(\ell_p^d\), all coordinates are multiples of face rays by (2). If \(d<R\), their span cannot contain the prescribed distance-power vector. The displayed \(\ell_p^R\) configuration attains \(R\) exactly.