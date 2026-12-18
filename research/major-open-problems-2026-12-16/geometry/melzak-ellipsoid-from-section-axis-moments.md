# Two means and one variance determine an ellipsoid from central sections

[Melzak, *More Problems Connected with Convexity*, CMB 11 (1968), Problem 11, p. 492](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ABE7BF78E2169F29B11ADF3B225DD157/S0008439500056733a.pdf/div-class-title-more-problems-connected-with-convexity-div.pdf#page=4) asks what the means, and the means and variances, of the two semiaxes of a uniformly random central plane section tell us about the three semiaxes of a fixed ellipsoid. The section orientation is not observed.

**Theorem.** Write \(\alpha\ge\beta\) for the section's two semiaxes, and \(f=\mathbb E\alpha,\ g=\mathbb E\beta\).
- If \(f=g\), the ellipsoid is a sphere of radius \(f\).
- If \(f>g\), the ellipsoids with these two means form a single continuous one-parameter family. The middle eigenvalue \(b\) of the ellipsoid's precision matrix (the inverse square of its middle semiaxis) parametrizes this family bijectively by \([f^{-2},g^{-2}]\), with one spheroid at each endpoint and triaxial ellipsoids in between.
- Along this family \(\mathbb E\alpha^2\) is strictly increasing in \(b\). Thus the two means and just the variance of the major section semiaxis uniquely recover the full axes, with an explicit nested one-dimensional monotone inversion. The statement includes repeated axes; the variance of the minor axis is not needed.

The old [Wicksell ellipsoidal corpuscle problem](https://doi.org/10.1093/biomet/18.1-2.151) and [Cruz-Orive's general spheroid problem](https://doi.org/10.1111/j.1365-2818.1976.tb02446.x) concern populations of particles with random size/shape and typically noncentral, size-biased sections, not this low-moment identifiability for one fixed ellipsoid and central sections. [Cruz-Orive's recent fixed-ellipsoid paper](https://doi.org/10.5566/ias.3794) studies precision of a *surface-area* estimator for sections through a prescribed point. The joint interlacing density below is classical (real Dixon–Anderson; see [Faraut, Theorem 1.3(b)](https://webusers.imj-prg.fr/~jacques.faraut/APAM-Jacques.Faraut-2014.pdf#page=7)). The volume identity in §4 is also classical, the ellipsoid equality case of [Busemann's 1953 intersection inequality](https://msp.org/pjm/1953/3-1/pjm-v3-n1-p01-s.pdf). The asserted new part is the global identification and exact two-mean fiber for the *actual* semiaxis moments. Targeted exact-title, stereology and matrix-compression searches found no matching prior.

## 1. Derivatives of the actual moments

Let \(0<a\le b\le c\) be the eigenvalues of the positive precision matrix \(A\), so the body semiaxes are \(a^{-1/2},b^{-1/2},c^{-1/2}\). The compression of \(A\) to a Haar plane has ordered eigenvalues \(x\le y\), with \(a\le x\le b\le y\le c\), and \((\alpha,\beta)=(x^{-1/2},y^{-1/2})\). Set
\[
 F=\mathbb E x^{-1/2},\qquad G=\mathbb E y^{-1/2},\qquad J=\mathbb E x^{-1}.
\]
All are continuous on positive ordered triples. For strict triples, write \(\lambda=(a,b,c)\), \(P(z)=\prod_i(\lambda_i-z)\) and \(P_i(z)=\prod_{j\ne i}(\lambda_j-z)\). If \(u\) is uniform on \(S^2\), set \(w_i=u_i^2\); the compressed eigenvalues are the roots of
\[
 \sum_i \frac{w_i}{\lambda_i-z}=\frac{(x-z)(y-z)}{P(z)}.
\]
For example, \(\det(A-zI)\,u^T(A-zI)^{-1}u\) is exactly the two-dimensional compression determinant by the cofactor identity in a frame with last vector \(u\). The \(w_i\) are Dirichlet \((1/2,1/2,1/2)\), hence are positive a.s. Evaluating the polynomial identity at each pole gives \(w_i=(\lambda_i-x)(\lambda_i-y)/P_i(\lambda_i)\). The inverse map has absolute Jacobian \((y-x)/[(b-a)(c-a)(c-b)]\) in \((w_1,w_2)\); the factor \([(b-a)(c-a)(c-b)]^{-1}\) cancels against the denominator factors from \((w_1w_2w_3)^{-1/2}\). Therefore the joint density on \((a,b)\times(b,c)\) is
\[
 \frac{y-x}{2\pi\sqrt{|P(x)P(y)|}}. \tag{1}
\]
For a fixed \(w\) implicit differentiation gives
\[
 \partial_i x
 =\frac{w_i/(\lambda_i-x)^2}{\sum_\ell w_\ell/(\lambda_\ell-x)^2}
 =\frac{|\lambda_i-y|\,|P(x)|}{|P_i(\lambda_i)|\,|\lambda_i-x|(y-x)}, \tag{2}
\]
and the corresponding formula with \(x,y\) interchanged. All these derivatives are positive and at most \(1\). On any compact positive parameter neighborhood, compression eigenvalues are uniformly Lipschitz in parameters and bounded away from zero. Thus dominated convergence differentiates \(F,G,J\) using (2); these derivatives are continuous on the strict region, by almost-sure simple roots and the same domination.

For the two intervals define \(m_x,m_y\) as the means of the \(|P(z)|^{-1/2}\,dz\) weight normalized separately on \((a,b)\) and \((b,c)\). Let
\[
 I_x(i)=\int_a^b \frac{x^{-3/2}\sqrt{|P(x)|}}{|\lambda_i-x|}\,dx,
 \qquad I_y(i)=\int_b^c \frac{y^{-3/2}\sqrt{|P(y)|}}{|\lambda_i-y|}\,dy.
\]
Write \(A_i=-\partial_i F>0,\ B_i=-\partial_i G>0\), and \(R_i=A_i/B_i\). Equations (1)–(2) cancel the Vandermonde factor and separate the two integrals. Each \(\lambda_i-z\) has one sign on each interlacing interval. Consequently, with a positive common factor \(D\) independent of \(i\),
\[
 R_i=D\,\frac{|\lambda_i-m_y|}{|\lambda_i-m_x|}\frac{I_x(i)}{I_y(i)},\qquad
 D=\frac{\int_b^c|P(y)|^{-1/2}dy}{\int_a^b|P(x)|^{-1/2}dx}. \tag{3}
\]

## 2. The two strict ratio orders

We have \(R_1>R_2>R_3\). Here are explicit comparisons not requiring any numerical elliptic integrals. An arcsine weight on an interval \((p,q)\) means \(dz/\sqrt{(z-p)(q-z)}\); under it the integrals of \(z-p\) and \(q-z\) agree. Tilting a scalar law by an increasing positive weight increases its mean (apply the covariance identity with two independent copies); decreasing weights work in reverse. Tilting by a weight with infimum \(l>0\) and supremum \(L\) bounds either of the ratios of those two integrals below by \(l/L\).

For \(R_1/R_2\), put \(D_y=(c-a)/(c-b)>1\). Both the \(m_y\) ratio in (3) and the ratio \(I_y(2)/I_y(1)\) are at least \(D_y\), since \((y-a)/(y-b)\ge D_y\) on \((b,c)\). The ratio \((b-m_x)/(m_x-a)\) is at least \(D_y^{-1/2}\), by tilting the arcsine weight on \((a,b)\) by \((c-x)^{-1/2}\). Lastly \(I_x(1)/I_x(2)\ge1\): it is the ratio of the integrals of \(b-x\) and \(x-a\) under the arcsine weight tilted by the decreasing factor \(x^{-3/2}\sqrt{c-x}\). This gives \(R_1/R_2\ge D_y^{3/2}>1\).

For \(R_2/R_3\), put \(D_x=(c-a)/(b-a)>1\). Both the \(m_x\) ratio and the ratio \(I_x(2)/I_x(3)\) are at least \(D_x\), using \((c-x)/(b-x)\ge D_x\) on \((a,b)\). The ratio \((m_y-b)/(c-m_y)\) is at least \(D_x^{-1/2}\), since the arcsine weight on \((b,c)\) is tilted by \((y-a)^{-1/2}\). Finally \(I_y(3)/I_y(2)\) is the ratio of the integrals of \(y-b\) and \(c-y\) with tilt \(y^{-3/2}\sqrt{y-a}\). The decreasing factor alone gives a ratio at least \((b/c)^{3/2}\), and the increasing factor can only raise it. Hence
\[
 R_2/R_3\ge (D_x b/c)^{3/2}>1,
 \qquad D_x b/c=b(c-a)/(c(b-a))>1.
\]

The other order needed is
\[
 \frac{-\partial_2J}{A_2}
 <\min\left\{\frac{-\partial_1J}{A_1},\frac{-\partial_3J}{A_3}\right\}. \tag{4}
\]
From (1)–(2), the ratio \((-\partial_i J)/A_i\) is twice the expectation of \(x^{-1/2}\) under the normalized positive weight defining \(I_x(i)\). Relative to the \(i=2\) weight, the likelihood ratios for \(i=1\) and \(i=3\) are \((b-x)/(x-a)\) and \((b-x)/(c-x)\), respectively, both strictly decreasing on \((a,b)\). Thus either tilt strictly increases the mean of the strictly decreasing function \(x^{-1/2}\), proving (4).

## 3. Global inversion, including endpoints

If \(F=G\), the nonnegative \(\alpha-\beta\) has zero expectation, so all plane compressions have equal eigenvalues by continuity and full support on the Grassmannian. The plane spanned by extreme eigenvectors then gives \(a=c\), proving the spherical claim.

Fix \(f>g>0\). Interlacing implies \(F\ge b^{-1/2}\ge G\); hence any solution has \(f^{-2}\le b\le g^{-2}\). Conversely fix \(b\) in this interval. At each \(c\ge b\), \(F(a,b,c)\) is continuous and strictly decreasing in \(0<a\le b\), with value \(b^{-1/2}\) at \(a=b\). For \(c>b\) strictness on \(a<b\) follows from (2); for \(c=b\) the smaller compressed eigenvalue is \(b+(a-b)\|\pi_L e_1\|^2\), where \(L\) is the random plane. As \(a\downarrow0\), \(F\to\infty\): testing the smaller Rayleigh quotient on the normalized projection of \(e_1\) into \(L=u^\perp\) gives \(x\le a+c u_1^2\); the expectation of \((a+c u_1^2)^{-1/2}\) diverges since \(u_1\) is uniform on \([-1,1]\). Thus there is a unique \(a=a(b,c)\) with \(F=f\), equal to \(b\) exactly at the lower endpoint \(b=f^{-2}\).

On this \(F\)-level curve, \(G\) starts at \(b^{-1/2}\) at \(c=b\), since then the compression's larger eigenvalue is \(b\). It strictly decreases to zero as \(c\) increases. In the strict region its derivative along the curve is
\[
 -B_3+B_1 A_3/A_1=B_3(R_3/R_1-1)<0.
\]
For the special case \(a=b\) the larger eigenvalue is \(b+(c-b)\|\pi_L e_3\|^2\), giving strictness directly. And \(y\ge c\|\pi_L e_3\|^2\) by the larger Rayleigh quotient, so \(G\to0\) by domination by \(b^{-1/2}\). There is therefore a unique \(c=c(b)\ge b\) solving \(G=g\), equal to \(b\) exactly at the upper endpoint \(b=g^{-2}\). These solutions are continuous on the closed interval. In fact \(c\) stays bounded by the preceding Rayleigh bound and \(g>0\), and then \(a\) stays bounded away from zero by the lower bound for \(F\); compactness and uniqueness identify every limit even at the endpoints. This proves the exact fiber claim.

On the open \(b\)-interval the solution has \(a<b<c\). The two means give smooth \(a(b),c(b)\) by (3) and the implicit function theorem. Writing \(u=-B_1 a'(b)\) and \(v=-B_3 c'(b)\), differentiation gives
\[
 u+v=B_2,\qquad R_1u+R_3v=R_2 B_2.
\]
The strict order makes \(u,v>0\); both outside precision eigenvalues decrease as \(b\) increases. Also \(A_1(-a')+A_3(-c')=A_2\). By (4), if \(J_i=-\partial_i J\),
\[
 \frac{dJ}{db}
   = \frac{J_1}{A_1}A_1(-a')+\frac{J_3}{A_3}A_3(-c')
                     -\frac{J_2}{A_2}A_2>0.
\]
Continuity extends strict increase to comparisons with either endpoint. Given a valid third datum \(J=f^2+\operatorname{Var}(\alpha)\), monotone inversion on the stated closed \(b\)-interval gives \(b\), then the two inner monotone solves give \(a,c\). The proof yields a numerical procedure by one-dimensional bisection and the integrals in (1) or direct spherical averaging; it does not claim elementary closed-form expressions.

## 4. Full law, sampling, and volume

The full law determines \(a,b,c\) even from the essential range endpoints: \(a=\operatorname{essinf} x\), \(b=\operatorname{esssup} x=\operatorname{essinf} y\), \(c=\operatorname{esssup} y\), since the extremal eigenvector planes are in the support of Haar measure. Sample extrema of \(x=\alpha^{-2}\) and \(y=\beta^{-2}\) consistently estimate the endpoints for iid orientations. On the other hand, no estimator of the axes from any fixed finite sample can be exact almost surely simultaneously for all triaxial ellipsoids: choose distinct strictly ordered spectra with overlapping open interlacing rectangles. By (1) their observation laws, and any fixed finite powers of the laws, have common positive densities on that open overlap, contradicting almost-sure exact discrimination.

Let \(v=(abc)^{-1/2}\), the product of the body semiaxes. The compression determinant, via the same cofactor identity at \(z=0\), is \((abc)u^T A^{-1}u\), so \(\alpha\beta=v(u^T A^{-1}u)^{-1/2}\). The spherical integration formula for the volume of the ellipsoid of matrix \(A^{-1}\) gives \(\mathbb E (u^T A^{-1}u)^{-3/2}=(\det A^{-1})^{-1/2}=1/v\). Thus
\[
 V=\frac{4\pi}{3}\sqrt{\mathbb E(\alpha\beta)^3},\qquad
 \widehat V=\frac{4\pi}{3}
       \sqrt{\frac1N\sum_{\ell=1}^N(\alpha_\ell\beta_\ell)^3}.
\]
This is the preceding classical Busemann identity in estimator form: \(\widehat V^2\) is unbiased for \(V^2\) and \(\widehat V\) is strongly consistent. Only independent uniformly oriented *central* planes of the same fixed ellipsoid are asserted here.
