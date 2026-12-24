# One girth determines sphericity for polynomial supports

Research draft, not externally refereed. A polynomial support means a restriction of a real polynomial to the unit sphere (equivalently, a finite spherical-harmonic expansion), not a polynomial parametrization of the boundary.

**Theorem.** Let \(n\ge3\), \(2\le j\le n-1\), and write \(G_j(K)(u)=V_j(K|u^\perp)\), the intrinsic \(j\)-volume of the hyperplane projection of a convex body \(K\subset\mathbb R^n\). Then:

1. A convex body with polynomial support and constant \(G_j\) is a ball, up to translation. Neither constant width nor central symmetry is assumed.
2. Two convex bodies with polynomial supports, the same width function, and the same \(G_j\) agree up to translation and point reflection. Neither comparator is assumed symmetric. For \(j=2\), only the **odd parts** of the two supports need be polynomials; their common even part need not be smooth.

For \(j=n-1\), \(G_j\) is ordinary brightness. For \(j<n-1\), equality of the \(j\)-dimensional projection volumes implies equality of \(G_j\) by Kubota, but the reverse can fail.

## 1. The highest harmonic of a polarized area density

Set \(d=n-1\) and \(Q_h=\nabla^2_{S^d}h+hI\). For a smooth support \(h\), the Cauchy projection formula and the Steiner coefficient of \(t^{d-j}\) give
\[
 \kappa_{d-j}G_j(K)(u)=\tfrac12\int_{S^d}|x\cdot u|\sigma_j(Q_h(x))\,d\omega(x). \tag{1}
\]
Indeed the area density of \(K+tB_n\) is \(\det(Q_h+tI)\) for \(t>0\), since \(Q_h\ge0\); its projection is \(K|u^\perp+tB_{u^\perp}\). Thus (1) does not require strictly positive curvature for \(K\). The cosine transform annihilates odd functions and is injective on even functions: applying \(\Delta_{S^d}+d\) in \(u\) to its kernel gives twice the equatorial Funk kernel, whose eigenvalues on even harmonics are nonzero by Funk–Hecke (the Gegenbauer polynomial at zero is nonzero in even degree). Consequently (1) detects exactly the even part of the density.

Let \(\mathcal B_j(f_1,\ldots,f_j)\) be the symmetric polarization of \(\sigma_j(Q_f)\), with \(\mathcal B_j(f,\ldots,f)=\sigma_j(Q_f)\). If \(f_i=P_i|_{S^d}\) for homogeneous harmonic polynomials \(P_i\) of degrees \(s_i\) and \(D=\sum_i s_i\), then \(\mathcal B_j(f_1,\ldots,f_j)\) has parity \((-1)^D\) and a polynomial representative of degree at most \(D\). Its homogeneous part of degree \(D\) in the representative below is
\[
 \left(\binom d j+\binom{d-1}{j-1}\frac{D}{j}\right)
                 \prod_{i=1}^{j}(1-s_i)P_i. \tag{2}
\]
For the calculation use \(f=\sum_i z_i f_i\), \(M=\sum_i z_i D^2P_i\), \(\alpha=\sum_i z_i(1-s_i)P_i\). The spherical Hessian formula for homogeneous polynomials gives \(Q_f=\alpha I+M_T\), where \(M_T\) is the compression to \(x^\perp\) at a unit \(x\). Expand
\[
 \sigma_j(\alpha I+M_T)
   =\sum_{r=0}^{j}\binom{d-r}{j-r}\alpha^{j-r}\sigma_r(M_T).
\]
The coefficient \([w^{d-r}]\det(wI+M_T)\) equals \([w^{d-r}]x^{\mathsf T}\operatorname{adj}(wI+M)x\); for \(r\ge2\) this is homogeneous of degree \(r\) in the entries of \(M\) with two outer coordinates of \(x\). Thus its contribution to the multilinear coefficient \([z_1\cdots z_j]\) has ambient degree at most \(D-2r+2<D\). The \(r=0\) term uses \(x\cdot x=1\); the \(r=1\) term uses \(\operatorname{tr}M_T=-x^{\mathsf T}Mx=\sum_i z_i s_i(1-s_i)P_i\), by harmonicity and Euler's identity. Dividing the resulting coefficient by \(j!\) gives (2). The terms for all \(r\) have the stated parity, and any degree-one input gives \(Q_{f_i}=0\).

We use the standard Fischer decomposition: a nonzero homogeneous term of degree \(D\) contributes a nonzero degree-\(D\) spherical harmonic if and only if it is not divisible by \(q(x)=\sum_{\ell=1}^n x_\ell^2\). Lower-degree polynomials cannot change that harmonic. Since \(n\ge3\), the quadratic \(q\) is irreducible over \(\mathbb C\) (a product of linear forms has rank at most two), hence prime. No nonzero harmonic homogeneous polynomial is divisible by \(q\). In particular a product of nonzero harmonic factors in (2), none of degree one, always gives a nonzero top harmonic.

## 2. A single constant girth

Translate to remove the degree-one component. Suppose that the largest nonzero harmonic degree \(k\) of \(h_K\) is at least \(2\). Its even degree-zero component is positive: the width is everywhere positive, so the mean support is positive.

In the even part of \(\mathcal B_j(h_K,\ldots,h_K)\), consider the surviving multisets of \(j\) harmonic degrees with largest total degree. If \(jk\) is even there is a unique maximal multiset, namely \(j\) copies of \(k\). If \(j,k\) are both odd, the multiset must contain an odd number of even degrees. With \(e\) the largest even degree present (possibly \(0\)), the unique maximum uses one copy of \(e\) and \(j-1\) copies of \(k>e\). In either case the maximum degree is even and positive, since \(j\ge2\). Its multinomial factor is positive and (2) has a nonzero harmonic there. By (1) the girth cannot be constant. So only the constant component remains after translation, which is the ball case.

## 3. Reconstruction at a prescribed width

Remove the linear parts of both supports, and write \(h_i=E+O_i\) with their common even part \(E\), and \(O_i\) odd. We can suppose the largest odd degree appearing in either \(O_i\) is \(k\ge3\); otherwise the result is immediate. Let \(e\) be the largest even harmonic degree of \(E\), so \(e\ge0\), and let \(P_e\) denote its harmonic. Let \(U_i\) be the degree-\(k\) harmonics of \(O_i\) (zero if absent). After subtracting the two even densities, the terms with zero odd factors cancel and only even numbers \(r\in\{2,4,\ldots,2\lfloor j/2\rfloor\}\) of odd factors remain. The largest attainable degree \((j-r)e+rk\) has a unique maximizing \(r\), since \(e\) and \(k\) have different parity.

Its top homogeneous term, by (2) and the binomial factor for choosing odd slots, is a nonzero scalar multiple of \(P_e^{j-r}(U_1^r-U_2^r)\). Equality of the even densities forces this term to be divisible by \(q\). Primality gives \(q\mid U_1^r-U_2^r\); factor over \(\mathbb C\) to conclude \(q\mid U_1-\zeta U_2\) for an \(r\)-th root of unity \(\zeta\). That difference is harmonic, so is identically zero. At least one \(U_i\ne0\) and both are real, hence \(\zeta=\pm1\). Reflect the second body if needed to make the two degree-\(k\) terms agree.

If \(\delta=O_1-O_2\ne0\), let \(\ell<k\) be its largest degree and \(Z_\ell\ne0\) its top homogeneous harmonic. In the expanded density difference each term has at least one \(\delta\)-slot. At a fixed even \(r\) the largest degree \((j-r)e+(r-1)k+\ell\) uses exactly one \(Z_\ell\) and the remaining \(r-1\) odd slots from the common top harmonic \(U_2\); using more \(\delta\)-slots strictly lowers the degree. Among \(r\) this total is again uniquely maximized. By (2), including the positive slot count, the corresponding top term is a nonzero multiple of \(P_e^{j-r}U_2^{r-1}Z_\ell\), not divisible by \(q\). This contradicts equality of even densities. Thus the two odd parts now agree, proving the claimed reconstruction.

For the last assertion when \(j=2\), fix a hyperplane \(H\). The functional \(V_2(\cdot|H)\) is a quadratic form on support functions via its mixed-volume polarization, and extends bilinearly to differences of support functions. In particular, since \(E+O_i\) and \(E-O_i\) are supports of opposite bodies with equal \(V_2(\cdot|H)\), averaging their quadratic evaluations cancels the cross term. The result is the evaluation at \(E\) plus the evaluation at \(O_i\). Each \(O_i\) is a smooth virtual support: \(R+O_i\) and \(R-O_i\) are actual polynomial supports for \(R\) sufficiently large. Replacing \(E\) by this same constant \(R\) in both bodies preserves equality of \(G_2\), by applying the same averaging identity to \(R\pm O_i\). The just-proved polynomial comparison then identifies their odd parts up to sign and a linear function, as desired.

## Scope and provenance

The cofactor leading-degree method is the one used in the companion *Nakajima rigidity for rational support functions*, Theorem B, for a polynomial centrally symmetric comparator under proportional width and proportional projection volumes. Here the two results are respectively **no width hypothesis** and **two arbitrary polynomial comparators**, and take only a single hyperplane intrinsic-volume order. The proof does not apply to unrestricted analytic or algebraic support functions. In particular it is not a solution of the full higher-dimensional Nakajima question (see [Ryabogin–Yaskin–Zvavitch, Question 11](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=7)), and it does not replace the wider rational/regular-algebraic results under their constant-width hypotheses.

Nonspherical bodies of constant \(j\)-brightness were constructed by [Firey (1970)](https://doi.org/10.1112/S0025579300002667). [Gardner’s September 2026 update, Problem 3.7](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=9) reports an earlier tentative all-\(j\) counterexample to the implication from constant girth to constant brightness, attributed to an August 2026 ChatGPT Plus draft. The single-girth result above shows that all nonspherical constant-girth examples must have an infinite support expansion. It does not assert rigidity for pairs with different widths and neither member a ball. For ordinary brightness and width, [Goodey–Schneider–Weil (1997)](https://doi.org/10.1112/S0024609396001968) prove the generic uniqueness result and provide counterexamples without polynomial support; the universal polynomial-class result here is separate. A targeted search for finite harmonic or polynomial support with constant girth, and for equal width and brightness on the polynomial class, yielded no exact external priority.
