# Infinite Fourier-translate rank for all complex affine quadrics of leading rank at least three

Research draft, December 18, 2026. This is a companion to the coprime-leading theorem and the curved real common-component theorem for Ramm's Fourier-rank problem.

**Theorem.** Let \(n\ge3\), let \(0\ne f\in L^1(\mathbb R^n)\) have compact support, and put \(F(z)=\int f(x)e^{iz\cdot x}\,dx\). Let \(P_1,P_2\in\mathbb C[z_1,\ldots,z_n]\) be affine quadratics whose homogeneous quadratic parts \(q_1,q_2\) have complex rank at least three. Then
\[
(u,w)\longmapsto F(u+w),\qquad (u,w)\in Z(P_1)\times Z(P_2),
\]
has infinite evaluation rank. In particular this holds for **every pair with nondegenerate complex quadratic leading forms**, with arbitrary complex affine terms, including translated quadrics, isotropic cones, and proportional definite or genuinely complex leading forms. Rank at least three allows degenerate leading forms and arbitrary linear terms even on their radicals. No claim is made for pairs with a quadratic part of rank at most two.

If \(q_1,q_2\) are not proportional, each is irreducible (a product of two linear forms has rank at most two), so the result follows from the coprime-leading theorem of the preceding note. That theorem also supplies the implication for the integral formulation and original tangent-space interpretation. The new work below treats proportional top forms, when rescaling one polynomial lets us write \(P_i(z)=q(z)+\ell_i(z)+c_i\) with common \(q\). The affine quadrics themselves are reduced and irreducible by the same leading-form observation; their regular loci are dense. All evaluation minors can therefore be tested on the regular loci. In the explicit line tests below regularity holds except possibly at finitely many line parameters: the gradient changes along every line we use by a nonzero multiple of \(B(v,\cdot)\) or \(B(\bar v,\cdot)\), where \(B\) is the symmetric bilinear form of \(q\).

**Priority and scope.** [Ramm 2006, Problems 3.1–3.2](https://arxiv.org/pdf/math/0603631#page=2) and the [2009 publication, §3](https://ajmaa.org/searchroot/files/pdf/v6n1/v6i1p15.pdf#page=3) ask the much broader Fourier-rank question for algebraic hypersurfaces. The same real Euclidean Helmholtz sphere is already covered by [Rozenblum 2009, Theorems 6.4–6.5](https://arxiv.org/pdf/0904.0171#page=24) and [Rozenblum–Vasilevski 2016, Theorem 6.3](https://arxiv.org/pdf/1605.06681#page=14); their harmonic-polynomial reduction is directly relevant for real spherical cases. The complex planar moment test below is Luecking's theorem [Proc. AMS 136 (2008), 1717–1723](https://luecking.hosted.uark.edu/preprints/FinRank.pdf), here recalled in the absolutely continuous case. The distinct extension is that a single real or conjugate complex null-direction test, combined with transverse Taylor coefficients, proves the theorem for arbitrary complex quadratic leading forms of rank at least three. This does not settle the full hypersurface question.

## 1. Rank calculus and two tests on affine lines

Suppose every evaluation minor of order \(R+1\) vanishes. Then any finite matrix whose rows are obtained by independently taking derivatives along analytic curves in the first hypersurface, and with columns at points of the second, still has rank at most \(R\). For each finite matrix, approximate the row derivatives by finite differences; each row is a linear combination of original evaluation rows, and the rank bound is closed. Both sides can likewise be differentiated. The statement applies on any open parameter sets where the curves are defined, with the vanishing-minor identity extended by holomorphic continuation when the resulting entries themselves extend. We use also that finite sums of finite-rank kernels have finite rank, that multiplication by a scalar function of one parameter preserves finite rank, and that separate shifts of the two parameters preserve finite rank.

For compactly supported \(g\in L^1(\mathbb R^n)\) write \(F_g(z)=\int g(x)e^{iz\cdot x}\,dx\). For any fixed complex \(z\), the following tests hold:
1. If \(v\ne0\) is real and \((s,t)\mapsto F_g(z+(s+t)v)\) has finite rank, then \(F_g\) is zero on \(z+\mathbb Cv\).
2. If \(v,\bar v\) are linearly independent and \((s,t)\mapsto F_g(z+s v+t\bar v)\) has finite rank, then \(F_g\) is zero on \(z+\mathbb Cv+\mathbb C\bar v\).

For the first test, the scalar entire function \(H(s)=F_g(z+sv)\) has a finite-dimensional span of translates. The span is closed for locally uniform convergence, hence stable under differentiation by difference quotients, and some nonzero constant-coefficient differential polynomial annihilates \(H\). On the real line \(H\) is the Fourier transform of the pushforward of \(e^{iz\cdot x}g(x)\,dx\) by \(x\mapsto v\cdot x\). This pushforward is a compactly supported \(L^1\) density by Fubini in linear coordinates, even for complex \(z\). The differential equation forces that density to be supported on the finite real zero set of a nonzero polynomial in the frequency variable, so the density and \(H\) vanish.

For the second test the real-linear map \(x\mapsto \xi=v\cdot x\in\mathbb C\) is surjective, since the real and imaginary parts of \(v\) are independent. The pushforward of \(e^{iz\cdot x}g(x)\,dx\) is again a compactly supported \(L^1\) density, now a complex measure \(d\mu(\xi)\) absolutely continuous for planar area; \(\bar v\cdot x=\bar\xi\). Differentiating both parameters at zero gives a finite-rank moment matrix \((\int \xi^a\bar\xi^b\,d\mu)_{a,b\ge0}\), the factors \(i^{a+b}\) being irrelevant. Here is Luecking's argument in this special case. Let \(N\) be one more than the moment rank bound. Expanding determinants and using Fubini shows that the integral of any holomorphic alternant times the conjugate of any holomorphic alternant, in \(N\) variables against \(\mu^{\otimes N}\), is zero. Indeed for determinants of monomials the integral is \(N!\) times the corresponding moment determinant, and such determinants span alternating polynomials. Every product of the Vandermonde \(V\) and a symmetric polynomial is alternating. Thus \(|V|^2\mu^{\otimes N}\) integrates to zero against all \(P\bar Q\) with \(P,Q\) symmetric polynomials. Push this finite complex measure by the elementary symmetric functions onto their compact image. The pushforward is zero by Stone–Weierstrass (the image coordinates and conjugates separate points). The original weighted measure is symmetric, and every symmetric continuous function on the compact support product descends continuously to this quotient, as the elementary symmetric functions determine the unordered multiset of inputs. Symmetrizing any continuous test now shows the original weighted measure is zero. The diagonals are planar-product-null, so \(\mu^{\otimes N}=0\), and \(\mu=0\). This proves the second test.

## 2. Finding null directions and lines

Write \(\bar q\) for coefficientwise conjugation. The two projective hypersurfaces of \(q,\bar q\) in \(\mathbb P^{n-1}(\mathbb C)\) have common points and their intersection has dimension at least \(n-3\) (the projective dimension theorem, also if the hypersurfaces coincide). Both projectivized radicals have dimension at most \(n-4\), or are empty. Choose a common point outside both radicals and represent it by \(v\ne0\). Thus \(v,\bar v\) are null and neither is in the radical of \(B\).

If \(B(v,\cdot)\) and \(B(\bar v,\cdot)\) are dependent, then \(B(v,\bar v)=0\), so \(q\) vanishes on the whole span of \(v,\bar v\). At least one of \(\Re v,\Im v\) is nonradical, because otherwise \(v\) would be radical. Take that vector as a real nonradical null direction and go to §4. This includes the case where \(v,\bar v\) are proportional. Otherwise use the independent conjugate directions in §3.

For any nonradical null direction \(d\), the affine hyperplane \(D_dP_i(u)=2B(u,d)+\ell_i(d)=0\) is nonempty. Its linear direction \(d^\perp\) has quadratic restriction of rank \(\operatorname{rank}q-2\ge1\). To see this, choose a null \(d'\) with \(B(d,d')=1\) (subtract a multiple of \(d\) from any partner) and split off their nondegenerate plane. Thus \(P_i\) restricted to the affine hyperplane is a nonconstant complex quadratic and has a zero \(a_i\). Its whole affine line \(a_i+\mathbb C d\) lies on \(P_i=0\).

## 3. Conjugate directions: all jets transverse to one plane

Assume \(B(v,\cdot),B(\bar v,\cdot)\) are independent. Choose \(u_0,w_0\) so that \(u_0+\mathbb C v\subset Z(P_1)\), \(w_0+\mathbb C\bar v\subset Z(P_2)\), as in §2. We may ensure \(D_{\bar v}P_1(u_0+sv)\ne0\) for generic \(s\). If \(B(v,\bar v)\ne0\) this derivative is affine and nonconstant in \(s\), so any allowed \(u_0\) works. Otherwise the independence lets us choose a point \(u_*\) with \(D_vP_1(u_*)=0\) and \(D_{\bar v}P_1(u_*)\ne0\). Translation along \(\bar v\) preserves the first condition, and \(P_1\) varies linearly with nonzero slope on that line, so translate to a zero \(u_0\) without changing the second derivative condition.

Let \(z_0=u_0+w_0\), \(V=\mathbb Cv+\mathbb C\bar v\), and choose a fixed linear complement \(E\) of \(V\). The zeroth-order test in §1 gives \(F|_{z_0+V}=0\). Induct on total transverse Taylor order \(m\ge1\), assuming all lower transverse derivatives vanish everywhere on \(z_0+V\). Fix \(e\in E\). For each generic \(s\) we can vary the row through the analytic curve
\[
u_0+sv+\epsilon e+a(s,\epsilon)\bar v\in Z(P_1),\quad a(s,0)=0,
\]
by the implicit function theorem using \(D_{\bar v}P_1\ne0\). The other column remains \(w_0+t\bar v\). In the Taylor expansion of \(F\), the \(a\)-correction stays in \(V\); the order-\(m\) row derivative is exactly \(\partial_e^m F(z_0+s v+t\bar v)\), since all lower transverse derivatives vanish identically as functions of the base point in the plane. This derivative kernel has rank at most \(R\) by §1 and continuation to the missing \(s\)'s. It is the line kernel of \(F_g\) for \(g(x)=(i e\cdot x)^m f(x)\), still a compactly supported \(L^1\) function. The second test in §1 gives \(\partial_e^m F=0\) throughout the affine plane. Polarizing over \(e\in E\) gives all mixed derivatives of this order. By induction, the full transverse Taylor expansion is zero, forcing \(F\equiv0\).

## 4. Real direction: a shift separates all normal coefficients

Now take a real nonradical null \(v\). Choose a complex null partner \(w\) with \(B(v,w)=1\) and put \(E=(\mathbb Cv+\mathbb Cw)^\perp\); \(q|_E\) has positive rank. Define \(y_i=-\ell_i(v)/2\). Since \(q|_E\) is nonconstant, there exist \(\alpha,\beta\in E\) satisfying
\[
q(\alpha)+\ell_1(\alpha)+y_1\ell_1(w)+c_1=0,\qquad
q(\beta)+\ell_2(\beta)+y_2\ell_2(w)+c_2=0.
\]
Take row and column base points \(u_0=\alpha+y_1 w-\ell_1(w)v/2\) and \(w_0=\beta+y_2 w\). The lines \(u_0+s v\), \(w_0+t v\) lie on the two quadrics. The row has \(D_wP_1(u_0+s v)=2s\).

Fix \(e\in E\), let \(A_e=B(\alpha,e)+\ell_1(e)/2\), let \(B_e=q(e)/2\), and set \(z_0=u_0+w_0\). For \(s\ne0\) the row can be varied **exactly** as
\[
u(s,\epsilon)=u_0+s v+\epsilon e-\frac{A_e\epsilon+B_e\epsilon^2}{s}\,w\in Z(P_1).
\tag{1}
\]
Indeed \(q(w)=0\), \(B(w,e)=0\), and the \(w\)-correction changes the polynomial by \(2s\) times that correction. With fixed column \(w_0+t v\), the coefficient of \(\epsilon^m\) as a kernel in \(s,t\) has rank at most \(R\). Its explicit expansion is
\[
\sum_{b=0}^m s^{-b} H_{m,b}(s+t),\qquad
H_{m,b}(\sigma)=
\frac{(-1)^b}{b!}
\sum_{\substack{0\le j\le b\\ j\le m-b}}
\binom{b}{j}
\frac{A_e^{\,b-j}B_e^{\,j}}{(m-b-j)!}
\,\partial_e^{m-b-j}\partial_w^b F(z_0+\sigma v).
\tag{2}
\]
Each \(H_{m,b}\) is a compactly supported \(L^1\) Fourier transform along that real line, because differentiation only multiplies \(f\) by a polynomial on its support.

To see that each kernel \(H_{m,b}(s+t)\) has finite rank separately, multiply (2) by \(s^m\) and extend across \(s=0\) using the polynomial expression. Evaluate the resulting finite-rank kernel at \((s+c_j,t-c_j)\) for \(m+1\) fixed distinct constants \(c_j\). The sum argument is unchanged, and the evaluations at \(s+c_j\) determine the coefficients of the polynomial in the first argument by a Vandermonde matrix whose determinant is the nonzero constant \(\prod_{j<k}(c_k-c_j)\), up to column order. Its inverse entries are polynomials in \(s\), so every isolated coefficient kernel has finite rank. The first test in §1 now implies \(H_{m,b}\equiv0\).

If the linear functional \(A_e\) is not identically zero, choose \(e\) with \(A_e\ne0\), fix \(b\), and induct on \(a\ge0\). Take \(m=a+b\). In \(H_{m,b}\) the \(j=0\) term is a nonzero multiple of \(\partial_e^a\partial_w^b F\); all terms \(j>0\) have strictly smaller \(e\)-order at the same \(w\)-order. Thus every such derivative vanishes on the line. If \(A_e\equiv0\), choose instead \(q(e)\ne0\) and take \(m=a+2b\); the single surviving term \(j=b\) gives the same conclusion directly. Each choice excludes only a proper algebraic subset of \(E\), since \(q|_E\) has positive rank. Continuity and polarization thus give all mixed transverse Taylor coefficients in \(E\oplus\mathbb C w\), including the zeroth. They all vanish on \(z_0+\mathbb C v\), so \(F\equiv0\). In either direction case Fourier injectivity now contradicts \(f\ne0\).
