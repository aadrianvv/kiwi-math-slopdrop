# Coefficient test and exact SOS length on Reznick's exceptional planar triangles

Companion to the [planar mediated-set dichotomy](reznick-planar-mediated-set-dichotomy.md) and the [polygon extension](reznick-planar-mediated-all-polygons.md). This addresses sum of squares, not general bivariate nonnegativity.

Normalize the half-Newton triangle to \(T=\operatorname{conv}((1,-1),(-1,0),(0,k))\), \(k\ge1\). Its only other half-lattice exponents are \((0,j)\), \(0\le j\le k\). A real Laurent polynomial supported on \(2T\) is uniquely of the form
\[
 f=a v_1^2+b v_2^2+2d/y+2v_1p(y)+2v_2q(y)+r(y),
 \quad v_1=x/y,\quad v_2=1/x,
 \quad\deg p,\deg q\le k,\quad\deg r\le2k .
\]
This follows from the five integer \(x\)-exponent slices. In the median slice \(v_1v_2=1/y\) is its only negative \(y\)-exponent. Define
\[
 H=\begin{pmatrix}a&d\\d&b\end{pmatrix},\qquad \ell=(p,q)^{\mathsf T},\qquad
 g=r-\ell^{\mathsf T}H^+\ell,
\]
where \(H^+\) denotes the Moore–Penrose inverse.

**Theorem.** An SOS representation exists precisely when \(H\succeq0\), every coefficient vector of \(\ell\) lies in \(\operatorname{range}H\), and \(g\ge0\) on \(\mathbb R\). The shortest representation uses \(\operatorname{rank}H+\nu(g)\) squares, where \(\nu(g)\) is zero for \(g=0\), one for a nonzero polynomial square, and two for any other nonnegative polynomial.

**Proof.** Every square summand has support in \(T\), since a separating linear functional would otherwise yield a leading nonzero sum of squares that cannot cancel. This argument applies to Laurent polynomials as well. Write any vector of summands as \(u v_1+w v_2+C(y)\), with constant vectors \(u,w\) and a vector polynomial \(C\) of degree at most \(k\). The off-axis squares and unique \(1/y\) term force \(H\) to be the Gram matrix of \(u,w\). The remaining off-axis terms force their two inner products against \(C\) to equal \(\ell\). This is possible exactly under the range condition. The projection of \(C\) onto the span of \(u,w\) has squared norm \(\ell^{\mathsf T}H^+\ell\); its orthogonal component must have squared norm \(g\). Thus the two orthogonal spaces need at least \(\operatorname{rank}H\) and \(\nu(g)\) dimensions respectively.

Conversely, take a Gram realization in dimension \(\operatorname{rank}H\), form its projected component from \(H^+\ell\), and append a shortest representation of \(g\) in an orthogonal space. A nonnegative univariate real polynomial is a sum of two squares: take the real and imaginary parts of a complex polynomial selecting one root from each conjugate pair and half the multiplicity of each real root, with suitable leading coefficient. The polynomials so obtained have degree at most \(k\). This proves the claim, including singular \(H\).

The integral-affine half-exponent change \(a\mapsto La+b\) acts on full exponents by \(a\mapsto La+2b\). This is an invertible Laurent monomial substitution followed by multiplication by a monomial square, so preserves length in both directions. Half-Newton containment shows that inverse-transferred summands have nonnegative exponents when the original half-triangle lies in the nonnegative orthant.

**Sharpness and credit.** For \(H=I,\ell=0,r=1+y^{2k}\), the residual is nonnegative but not a square (its complex roots are simple). Exactly four squares are needed for every \(k\). Multiplying by \(x^2y^2\) gives the ordinary polynomial \(x^4+y^2+x^2y^2+x^2y^{2k+2}\). The four-square upper bound here is already a consequence of [Blekherman–Sinn–Smith–Velasco, Corollary 2.15](https://arxiv.org/pdf/1902.02754#page=11); see [Iliman–de Wolff](https://link.springer.com/article/10.1186/s40687-016-0052-2) for the related circuit criterion. The new addition is the explicit test and exact minimum length.
