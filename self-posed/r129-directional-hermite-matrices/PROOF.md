# SOS-hyperbolicity of derivatives of definite symmetric pencils

**Companion research draft.** The ordinary Hermite construction uses one fixed Gram matrix. We credit [the 27 November public proof](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md) for the ordinary result. Here we retain a second direction throughout. This extends the Wronskian identity of [Kummer, Section 6](https://arxiv.org/abs/2008.13452v2) to a full Bézoutian, with the same positive pencil supplying the Gram matrix. The extension requires an additional identity away from the diagonal. [Saunderson, Proposition 4.7](https://arxiv.org/abs/1904.00491v2) covers the undifferentiated determinant and more generally forms with a power admitting a definite determinantal representation.

Let $B(x)=\sum_i x_i B_i$ be a real symmetric $n\times n$ pencil with $B(e)\succ0$. Take $1\le r\le n$, and set $p=D_e^{n-r}\det B$. For $u$ in the closed hyperbolicity cone of $p$ at $e$, write $f(t)=p(x+te)$ and $g(t)=(D_u p)(x+te)$.

**Theorem.** The coefficient matrix in the two monomial bases $1,t,\ldots,t^{r-1}$ and $1,s,\ldots,s^{r-1}$ of
$$
\mathcal B(t,s)=\frac{f(t)g(s)-g(t)f(s)}{t-s}
$$
is a polynomial matrix sum of squares in $x$. Equivalently $p$ is SOS-hyperbolic with respect to $e$ in [Saunderson's Definition 4.2](https://arxiv.org/abs/1904.00491v2). The derivative direction and the base direction are the same. The second direction $u$ ranges over the entire closed cone, which can include points with indefinite $B(u)$.

For an interior $u$ the conclusion still holds after replacing $\mathcal B$ by
$$
\mathcal B(t,s)-\frac{p(u)}{D_e p(u)}f'(t)f'(s). \tag{1}
$$

## Diagonal pencils

Put $c=n-r+1$.

Index rows by the $(r-1)$-subsets $S$ of $[n]$. Let $m_S(y)=\prod_{i\in S}y_i$, let $m$ be the column of these monomials, and let $w$ be the all-ones vector of the same size. We use the pencil in Kummer, Remark 5.7,
$$
L(y)_{S,T}=\frac{\sum_{i\notin S\cup T} y_i}{r-|S\cap T|}.
$$
It satisfies $L(y)m(y)=w e_r(y)$. Indeed, in row $S$ the monomial indexed by an $r$-set $A$ occurs once for each $i\in A\setminus S$ with $T=A\setminus\{i\}$, each time with weight $1/|A\setminus S|$.

For $y_t=x+t\mathbf1$, $f(t)=e_r(y_t)$ and $g(t)=D_u e_r(y_t)$ the identity is
$$
\mathcal B(t,s)=c\, m(y_t)^\top L(u)m(y_s). \tag{2}
$$
By linearity in $u$ it suffices to take the $i$th coordinate direction. With entry $i$ deleted write $a(t)=e_{r-1}(y_{t,\hat i})$, $b(t)=e_r(y_{t,\hat i})$. Then $f(t)=(x_i+t)a(t)+b(t)$, $g(t)=a(t)$, and
$$
\mathcal B(t,s)=a(t)a(s)+\frac{b(t)a(s)-a(t)b(s)}{t-s}.
$$
The deletion pencil $L_-$ uses the same $r$ on the $n-1$ remaining variables. Its action on the column $m_-$ of $(r-1)$-fold products gives $w_- b(t)$ by the subset counting proof. This includes $r=n$, when $b=0$ and $L_-=0$. Applying the two-point subtraction from Section 1 of the main proof, the second term is
$m_-(y_{t,\hat i})^\top L_-(\mathbf1)m_-(y_{s,\hat i})$.
The first term contributes the all-ones matrix. For subsets avoiding $i$ the sum of the two matrices has entry
$$
1+\frac{n-1-|S\cup T|}{r-|S\cap T|}
=\frac{c}{r-|S\cap T|},
$$
and other rows and columns vanish on extension by zero. This is precisely $c L(u)$, proving (2). Kummer, Theorem 5.5 and Remark 5.7, shows $L(u)\succeq0$ throughout the cone of $e_r$.

## Symmetric matrices

Let $h(X)=e_r(\lambda(X))$ for a real symmetric matrix $X$. We recall the ingredients from Kummer, Theorem 2.2, Corollary 5.10 and Lemma 6.1 and its proof, with his minor degree $d=r-1$. There is an orthogonally equivariant linear pencil $\Phi(U)$ on the space of $(r-1)$-minors, and a column $M(X)$ of evaluations in an orthonormal basis starting with the principal minors. In these coordinates
* $\Phi(U)\succeq0$ when $U$ is in the closed hyperbolicity cone of $h$ at $I$.
* For diagonal arguments, $M(\operatorname{diag} x)=(m(x),0)^\top$ in block notation and the principal block of $\Phi(\operatorname{diag} u)$ is $L(u)$.
* With $W$ equal to one on the principal coordinates and zero elsewhere, $\Phi(X)M(X)=W h(X)$ and $W^\top M(X)=e_{r-1}(\lambda(X))=D_I h(X)/c$.

For $r=1$ the same statements follow directly with $M=W=1$ and $\Phi(U)=\operatorname{tr} U$. Now take $f(t)=h(X+tI)$ and $g(t)=D_U h(X+tI)$. We claim
$$
\mathcal B(t,s)=c M(X+tI)^\top\Phi(U)M(X+sI). \tag{3}
$$
Both sides are invariant under simultaneous orthogonal conjugation of $X,U$ by equivariance and orthogonality. Diagonalize $X$. Both expressions are linear in $U$, and averaging over conjugations by diagonal sign matrices fixes $X$ and replaces $U$ by its diagonal part. For diagonal $X,U$, (3) is exactly (2). In particular no simultaneous diagonalizability hypothesis is needed.

For $U$ in the interior, $D_I h(U)>0$ and Cauchy–Schwarz for the positive form $\Phi(U)$, applied with $M(U)$ as the second vector, gives
$$
\Phi(U)\succeq \frac{h(U)}{W^\top M(U)}WW^\top.
$$
Since $f'(t)=cW^\top M(X+tI)$, using this difference as the Gram matrix in (3) proves (1) for $h$. For either expression, take the matrix of coefficients of $M(X+tI)$ and multiply it on the left by a constant square root of the corresponding Gram matrix. The result is a polynomial factor of the Bézoutian coefficient matrix.

Finally put $X=B(e)^{-1/2}B(x)B(e)^{-1/2}$ and use the same linear map for $u\mapsto U$. Then $p(x)=(n-r)!\det B(e)\,h(X)$. Cone membership is preserved since the univariate polynomials along the base directions differ by a positive constant, so their roots agree. The map also takes interior points to interior points by the strict root criterion. This proves both results.

Dividing (3) by $f(t)f(s)$ and taking Laurent coefficients at infinity also gives the directional Hermite matrix. Indeed, if $g(t)/f(t)=\sum_{j\ge0} h_j t^{-j-1}$ then the coefficient of $t^{-a-1}s^{-b-1}$ on the left after division is $h_{a+b}$. On the right each factor $M(X+tI)/f(t)$ has polynomial Laurent coefficients because the leading coefficient of $f$ is constant. Thus the same Gram matrix works for every truncation.
