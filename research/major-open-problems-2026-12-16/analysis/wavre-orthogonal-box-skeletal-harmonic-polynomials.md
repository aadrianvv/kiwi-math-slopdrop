# Harmonic polynomials on box skeleta and the equal-coordinate arrangement

Let \(B=\prod_{i=1}^{d}[-a_i,a_i]\), \(a_i>0\), in orthonormal coordinates, and let \(S_k(B)\) be the union of its \(k\)-faces. The orthogonal box can be translated and rotated without changing any conclusion. For \(0\le k\le d-2\), put \(r=d-k\) and \(h=r-1\). There is a filtered linear classification of **all harmonic polynomials vanishing on \(S_k(B)\)**, by the ordinary \(r\)-equal arrangement (the union of subspaces where some \(r\) coordinates are equal). In particular their sharp minimum nonzero degree is
\[
  2D_{d,r},\qquad D_{d,r}=\sum_{i=0}^{d-1}\left\lfloor\frac i{r-1}\right\rfloor .       \tag{1}
\]
The entire filtered dimension sequence is independent of every side length. We give an explicit finite Hilbert-series formula below, and a convergent classification for an additional class of entire functions of small exponential type. If \(k=d-1\), the maximum principle followed by unique continuation shows that only the zero harmonic function on a connected neighborhood of \(B\) vanishes there.

**Priority and scope.** [Wavre's Scottish Book Problem 151, 6 November 1936, p. 250 of the second edition](https://studylib.net/doc/27512896/mauldin--r.-daniel--eds----the-scottish-book---mathematic...) asks for existence on the edges of a three-dimensional cube. [Vasilyev (2025), Theorem 1](https://arxiv.org/html/2506.24116v1#Thmtheorem1) already answers that affirmatively and obtains existence on cube ridges in every dimension via the squared-coordinate Vandermonde. The remark immediately after that example asks for a description of all harmonic functions. Our result gives a complete polynomial classification, a sharp degree theorem, and the specified small-type entire extension, not a new solution to the original existence question, the separate contour-integral addendum, or a classification of arbitrary harmonic functions. [Iwasaki's cube-skeleton theorem (2012)](https://eprints.lib.hokudai.ac.jp/repo/huscap/all/49687/JCTA119-6_1216-1234.pdf#page=2) concerns the mean value over every translated, dilated skeleton, not vanishing on a fixed skeleton.

## 1. The transfer

Fix a parity vector \(\epsilon\in\{0,1\}^d\), where sign change in coordinate \(i\) multiplies the polynomial by \((-1)^{\epsilon_i}\). Reflections preserve \(B,S_k(B)\), and \(\Delta\), so projection by the \(2^d\) parity characters is a direct-sum decomposition of the solution space.

For each coordinate \(i\), start with \(p_{i,0}(x)=x^{\epsilon_i}\). For \(j\ge1\), let \(p_{i,j}\) be the unique polynomial with
\[
           p_{i,j}''=p_{i,j-1},\qquad p_{i,j}(\pm a_i)=0 .
\]
This is two integrations and a uniquely determined affine correction. It has parity \(\epsilon_i\), degree \(2j+\epsilon_i\), and nonzero leading coefficient. These are parity combinations of the classical two-point Lidstone polynomials [Lidstone (1930), reviewed by Waldschmidt, §2](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/MultivariateLidstoneInterpolation.pdf#page=4). The point here is their simultaneous behavior under the Laplacian and the box-face restrictions.

Define a linear map \(\mathcal T_\epsilon\) by sending the divided monomial \(y^\alpha/\alpha!\) to \(\prod_i p_{i,\alpha_i}(x_i)\). The different leading monomials give a linear isomorphism onto the parity sector, with degree relation \(\deg_x\mathcal T_\epsilon Q=2\deg_y Q+|\epsilon|\) for \(Q\ne0\). Moreover
\[
          \Delta\mathcal T_\epsilon Q
             =\mathcal T_\epsilon\Big(\sum_i\partial_{y_i}Q\Big).             \tag{2}
\]
Thus harmonicity is exactly invariance of \(Q\) under \(y\mapsto y+t(1,\ldots,1)\). For a face obtained by fixing \(r\) coordinates indexed by \(I\) at endpoints, restricting \(\mathcal T_\epsilon Q\) kills all terms with some \(\alpha_i>0\) for \(i\in I\). The other factors in these coordinates are the nonzero constants \((\pm a_i)^{\epsilon_i}\). By the same triangular basis in the free coordinates, vanishing on the face is equivalent to \(Q|_{y_i=0,\ i\in I}=0\). For translation-invariant \(Q\), this is exactly vanishing whenever the \(y_i,\ i\in I\), are equal. (This step also works for an arbitrary reflection-invariant selection of box faces, using its corresponding collection of equal-coordinate subspaces.)

Let \(J_{d,r}\subset\mathbb R[y_1,\ldots,y_d]\) be the vanishing ideal of the \(r\)-equal arrangement, and let \(J^0_{d,r}=J_{d,r}\cap\mathbb R[y_1-y_d,\ldots,y_{d-1}-y_d]\). The complete classification is
\[
                  H=\sum_{\epsilon\in\{0,1\}^d}\mathcal T_\epsilon Q_\epsilon,
                  \qquad Q_\epsilon\in J^0_{d,r},                           \tag{3}
\]
with each \(Q_\epsilon\) unique. To spell out the inputs explicitly: for a partition \(P\) of \([d]\) into at most \(h\) nonempty groups, write \(V_P(y)=\prod_{G\in P}\prod_{i<j\in G}(y_i-y_j)\). The \(V_P\) generate the arrangement ideal by the Li–Li vanishing theorem and the [Haiman–Woo theorem as stated and proved by Murai–Ohsugi–Yanagawa, Theorem 1.1 and Remark 1.2](https://arxiv.org/pdf/2111.05525#page=2). Indeed the lower filter of Young diagrams is exactly those whose first row has length at most \(h\); the complementary orbit types have a multiplicity at least \(r\). The \(V_P\) are the column Vandermondes of those diagrams. Changing coordinates to \(z_i=y_i-y_d,t=y_d\), each generator is independent of \(t\), and setting \(t=0\) in any ideal presentation proves
\[
                      J^0_{d,r}=\sum_P\mathbb R[z_1,\ldots,z_{d-1}]V_P .
\]
In particular (3) is a construction using arbitrary ordinary polynomial multipliers in the difference coordinates, not just a system of linear tests.

## 2. Sharp degree, first piece, and all filtered dimensions

The least degree of a nonzero \(V_P\) is obtained by using \(h\) groups whose sizes differ by at most one: moving one entry from a group of size \(b\) to one of size \(a\le b-2\) decreases \(\binom b2+\binom a2\), and splitting a group when an empty slot is available also decreases it. The resulting sum of the binomials is \(D_{d,r}\). All generators are homogeneous of degree at least this, so none of their polynomial combinations can have a nonzero term of lesser degree. These familiar arrangement degrees, transported by the exact degree relation in §1, prove (1). Independently, the arrangement lower bound follows from coefficient interpolation: for a nonzero top-degree monomial \(y^\alpha\), use the nested grids \(\{1,\ldots,\alpha_i+1\}\). If the exponents in increasing order violate \(\alpha_{(i)}\ge\lfloor(i-1)/h\rfloor\) at any \(i\), the first \(i\) coordinates take at most \(\alpha_{(i)}+1\) different values, and \(i>h(\alpha_{(i)}+1)\) forces \(r=h+1\) equal values at every grid point. A polynomial of degree \(\sum\alpha_i\) vanishing on the grid then has zero coefficient of \(y^\alpha\), by the tensor product of the univariate leading-coefficient interpolation functionals. This contradiction proves the lower bound without the ideal theorem.

At the least degree, only even parity \(\epsilon=0\) occurs, and only the balanced Young diagram contributes. If \(d=hq+b\), \(0\le b<h\), it has rows \(\lambda=(\underbrace{h,\ldots,h}_{q},b)\), omitting \(b=0\). The first harmonic piece is the image of its Specht module, with a basis obtained by applying \(\mathcal T_0\) to the column Vandermondes of standard tableaux and dimension given by their hook-length count.

For the whole sequence, let \(F_j\) be the solution space of degree at most \(j\), with \(F_{-1}=0\). If \(H_J(u)\) is the homogeneous Hilbert series of the ideal \(J=J_{d,r}\), equations (2)–(3) give
\[
             \sum_{j\ge0}(\dim F_j-\dim F_{j-1})t^j
                       =(1+t)^d(1-t^2)H_J(t^2).                           \tag{4}
\]
Here \(J=J^0[t]\) in the difference/translation coordinates; the factor \(1-t^2\) removes the translation coordinate. For a finite formula involving only partitions of \([d]\), take the variable order \(y_1<\cdots<y_d\) in lexicographic order and define \(M_P=\prod_{G\in P}\prod_{i\in G}y_i^{|\{j\in G:j<i\}|}\). This is the leading monomial of \(V_P\). By the same Haiman–Woo theorem these generate the initial ideal. If \(\mathcal M\) is their set, inclusion–exclusion over multiples of its monomials gives
\[
 H_J(u)=\frac{\displaystyle
 \sum_{\emptyset\ne A\subseteq\mathcal M}(-1)^{|A|+1}
        u^{\deg\operatorname{lcm}(A)}}{(1-u)^d}.
\]
Thus (4) requires no uncomputed geometric invariant. For the ridges (\(r=2\)), the arrangement ideal is principal, with the full Vandermonde as generator; the series is \(t^{d(d-1)}(1+t)/(1-t)^{d-1}\). In Wavre's three-dimensional case the minimum degree is six and \(\dim F_N=(N-5)^2\) for every \(N\ge6\).

## 3. A convergent classification for small exponential type

Fix a parity vector. Suppose the function is entire on \(\mathbb C^d\), with anisotropic type at most \(\tau_i\ge0\), by which we mean that for every \(\delta>0\) it is bounded by \(C_\delta\exp(\sum_i(\tau_i+\delta)|x_i|)\). Assume \(\tau_i<\pi/(2a_i)\) in every even coordinate and \(\tau_i<\pi/a_i\) in every odd coordinate. The real restriction may be taken by requiring real coefficients. The exact harmonic functions of this type vanishing on the skeleton are the normally convergent series
\[
             \sum_{\alpha\in\mathbb N^d}c_\alpha
                       \prod_i p_{i,\alpha_i}(x_i)                         \tag{5}
\]
whose arrays satisfy both:
* For every \(\delta>0\), \(|c_\alpha|\le C_\delta\prod_i(\tau_i+\delta)^{2\alpha_i}\).
* For every \(m\), \(\sum_{|\alpha|=m} c_\alpha y^\alpha/\alpha!\) belongs to \(J^0_{d,r}\).

For verification, the generating functions \(\sum_j p_{i,j}(x)w^{2j}\) are \(\cosh(wx)/\cosh(wa_i)\) or \(a_i\sinh(wx)/\sinh(wa_i)\) according to parity. This follows from the second derivative recurrence and the endpoint values. On \(|w|=R_i\) below the respective cutoff, Cauchy's bound gives \(|p_{i,j}(x)|\le C_{R_i}e^{R_i|x|}R_i^{-2j}\). Taking \(\tau_i<R_i\) proves normal convergence of (5), and then taking each \(R_i\) arbitrarily close to \(\tau_i\) gives the asserted type. Termwise differentiation and restriction, together with the homogeneous arrangement conditions, give harmonicity and vanishing exactly as in §1.

Conversely, for a function \(H\) of this type and parity, take \(c_\alpha=(\prod_i a_i^{-\epsilon_i})\partial^{2\alpha}H(a_1,\ldots,a_d)\). Cauchy's derivative bound with radius \(2\alpha_i/(\tau_i+\delta/2)\) in each differentiated variable and Stirling's bound (use any fixed radius when \(\alpha_i=0\)) give the stated array estimate, absorbing each polynomial prefactor into the increase from \(\delta/2\) to \(\delta\). The array derived this way from (5) is precisely the original one, since \(p_{i,j}^{(2l)}(a_i)=a_i^{\epsilon_i}{\bf1}_{j=l}\). To see uniqueness, in one coordinate all even derivatives at the positive endpoint equal to zero imply oddness about that endpoint, and the fixed parity about zero gives a real period \(4a_i\) (even parity) or \(2a_i\) (odd parity). A periodic entire function of type below its first nonzero Fourier frequency is constant by shifting the coefficient integral to large positive or negative imaginary height. Oddness about the endpoint then makes it zero. Apply this one-coordinate argument inductively to a function with all mixed even derivatives zero at the positive corner: first fix the others at their endpoints and apply their even derivatives arbitrarily; then free the coordinates one at a time. Derivatives in the fixed other variables preserve the type bound in the free coordinate by Cauchy's formula. It follows that \(H\) is equal to the series recovered from its array.

If \(H\) is harmonic, evaluating the even derivatives of \(\Delta H\) at the corner gives \(\sum_i c_{\alpha+e_i}=0\) for all \(\alpha\). If \(H\) vanishes on the skeleton, evaluating its derivatives along the free coordinates of each \(k\)-face gives \(c_\alpha=0\) whenever the \(r\) fixed positions can all have exponent zero. These are precisely the two homogeneous conditions of §1, hence the arrangement condition in (5). This does not claim that unrestricted higher-growth harmonic functions have such an expansion; at the cutoffs additional Dirichlet sine modes may have all the sampled even endpoint derivatives zero.