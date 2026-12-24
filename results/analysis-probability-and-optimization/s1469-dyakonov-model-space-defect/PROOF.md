# The defect factor of an extreme point in a Hardy model space

17 December 2026. Research draft for independent audit. [Dyakonov's 2010 problem, published as Problem 1 in *Two Problems on Coinvariant Subspaces* (2014)](https://arxiv.org/pdf/1401.8031#page=2) asks to characterize the extreme points of the unit ball in \(K_\theta^\infty\), and [his *Questions About Extreme Points* (2023), Question 7](https://link.springer.com/article/10.1007/s00020-023-02733-8) poses the broader Toeplitz-kernel question and invites study of strong extremality there. The polynomial model \(\theta=z^n\) has a prior jet-rank solution, and classical \(H^\infty\) has only inner strongly extreme points. We give a linear Hardy-space reduction with an exact rank test whenever the defect has finite inner factor, an explicit contact-rank classification for every finite Blaschke \(\theta\), and non-inner strongly extreme points in infinite-dimensional models over any prescribed nonempty finite boundary spectrum. The reduction in the infinite-defect case does not claim a previously unknown closed-form classification.

## 1. Linearizing the exact face

Write \(K_\theta^\infty=H^\infty\cap\theta\bar z\overline{H^\infty}\) on the circle, and \(C_\theta h=\theta\bar z\bar h\) for its conjugation. Let \(f\in K_\theta^\infty\) have \(\|f\|_\infty\le1\), and first suppose \(f\) is not inner. Put \(a=1-|f|^2\). The boundary identity
\[
 \theta a=\theta-zfC_\theta f
\]
is a nonzero \(H^\infty\) function. Consequently \(\log a\) is integrable, \(a>0\) almost everywhere, and its canonical factorization is
\[
    \theta a=I A^2,\qquad |A|^2=a,\quad I=\theta\bar A/A
\]
for \(A\) outer and \(I\) inner. Either choose \(A(0)>0\), or choose any phase of \(A\) and adjust \(I\) correspondingly. Let \(F=f/A\), and \(F^\#=I\bar F=zC_\theta f/A\). Both are analytic in the Smirnov class. For \(q\in K_I^\infty\) put \(q^\#=I\bar q=zC_Iq\).

**Exact face theorem.** The real linear space of directions of the minimal face of the unit ball containing \(f\) is
\[
 \left\{Aq:\ q\in K_I^\infty,\quad
       F^\#q+Fq^\#\in K_{zI^2}^\infty\right\}.                 \tag{1}
\]
The output on the right, when it is bounded, is automatically fixed by \(C_{zI^2}\). In particular \(f\) is extreme precisely when the displayed space is zero. Inner \(f\) is automatically strongly extreme.

Indeed the midpoint constraints \(\|f\pm h\|_\infty\le1\) are equivalent to
\[
 |h|^2+2|\operatorname{Re}(h\bar f)|\le a\quad\hbox{a.e.}       \tag{2}
\]
Thus a real direction \(h\in K_\theta^\infty\) works after some nonzero scalar reduction if and only if \(|h|/|A|\) and \(|\operatorname{Re}(h\bar f)|/a\) are essentially bounded: necessity follows from (2), and sufficiency follows by making the sum of the rescaled square and linear bounds at most 1. The first bound is equivalent to \(h=Aq\) with \(q\in K_I^\infty\). In one direction, \(q=h/A\) is in the Smirnov class with bounded trace and is therefore in \(H^\infty\); also \(C_Iq=C_\theta h/A\) has bounded trace since \(|C_\theta h|=|h|\), so it is in \(H^\infty\) as well. Conversely \(C_\theta(Aq)=A C_Iq\) ensures \(Aq\in K_\theta^\infty\). The second bound is equivalent to bounded boundary trace of \(R=F^\#q+Fq^\#\), since \(R/I=2\operatorname{Re}(q\bar F)\). Products here are Smirnov, so \(R\) is bounded analytic when its trace is bounded; then \(I^2\bar R=R\) implies \(R\in K_{zI^2}^\infty\). All these are real-linear directions. For any convex set, the smallest face about a point consists of points through which a segment in the set extends past that point; thus such symmetric directions span, and indeed constitute, its affine direction space. Explicitly the set of those points is itself a face by convexity (if the point lies in an open segment from \(y\) and \(y\) is an open combination of \(u,v\), then the point is also an open convex combination of \(u\) and a point of the set, and likewise for \(v\)). Every face containing \(f\) must contain all these \(y\). For inner \(f\), averaging \(|f\pm h|^2\) shows \(\|h\|_\infty^2\le(1+\delta)^2-1\) under approximate midpoint constraints, giving the strong assertion.

There is the same linear reduction for an arbitrary bounded Toeplitz symbol \(\varphi\), with \(K(\varphi)=\{h\in H^\infty:\overline{z\varphi h}\in H^\infty\}\). To see this, assume \(\varphi\ne0\) and \(K(\varphi)\ne0\). For some nonzero \(h\in K(\varphi)\), \(\overline{z\varphi h}\) is nonzero (a nonzero bounded analytic boundary trace vanishes only on a null set). Its log modulus minus that of \(h\) is \(\log|\varphi|\), integrable. If \(W\) is outer with \(|W|=|\varphi|\), replacing \(\varphi\) by the unimodular \(\varphi/\overline W\) leaves \(K(\varphi)\) unchanged: the conjugated trace is divided by \(W\), and a Smirnov function of bounded trace \(|h|\) is bounded analytic. The converse just multiplies by \(W\in H^\infty\). Now take \(\varphi\) to be unimodular. If \(\log(1-|f|^2)\) is not integrable, the classical extreme criterion in \(H^\infty\) already gives extremality in the subspace. Otherwise form \(A\) as above and put \(\psi=\varphi A/\bar A\). The replacement for \(K_I^\infty\) in (1) is \(K(\psi)\); \(F^\#=\bar\psi\bar F=\overline{\varphi}\bar f/A,\ q^\#=\bar\psi\bar q\), and the output belongs to \(K(\bar z\psi^2)\), fixed by its conjugation. The same proof applies verbatim with \(R/\bar\psi\) real. The zero symbol means \(H^\infty\) itself and has the classical answer. This is a reduction to a real-linear analytic defect space, not an explicit evaluation of that space for general infinite-dimensional symbols.

## 2. Finite defect and all rational model spaces

If the \(I\) in (1) is a finite Blaschke product of degree \(m\), let \(q_1,\ldots,q_{2m}\) be any real basis of \(K_I^\infty\). Let \(p_1,\ldots,p_{2m+1}\) be a real basis of the fixed space of \(C_{zI^2}\) in \(K_{zI^2}^\infty\), which has that real dimension since the ambient complex dimension is \(2m+1\) and this is a conjugation. Then \(f\) is extreme if and only if the following specified analytic functions are linearly independent **over the reals**:
\[
   F^\#q_j+Fq_j^\#\quad(1\le j\le2m),\qquad
   p_j\quad(1\le j\le2m+1).                                    \tag{3}
\]
In particular, extremality is equivalent to full real column rank of some finite initial Taylor-jet matrix of these analytic functions (take both real and imaginary coefficients). This does not assert an a priori bound on how many Taylor coefficients are needed for an arbitrary \(f\). Indeed the kernels of the truncated coefficient maps are descending subspaces of a fixed finite-dimensional real vector space, so their intersection is achieved at some finite index. No polynomial condition on \(f\) or finiteness of the original \(\theta\) is required for (3). If \(I\) is constant then \(K_I^\infty=0\) and extremality follows immediately.

For example, whenever \(0<|\theta(0)|=r<1\), the normalized kernel
\[
      f(z)=\frac{1-\overline{\theta(0)}\theta(z)}{1+r}
\]
is a non-inner extreme point, even if \(\theta\) is infinite. Indeed \(C_\theta f=(\theta-\theta(0))/((1+r)z)\) is bounded analytic. The essential range of any nonconstant inner function on the circle is the full circle: its pushforward of Haar has the moments of harmonic measure at the value of the function at zero. Hence \(f\) has norm one and is non-inner. Put \(\eta=e^{-i\arg\theta(0)}\theta\). Its defect satisfies
\[
       \theta(1-|f|^2)= \frac{r e^{i\arg\theta(0)}}{(1+r)^2}(1+\eta)^2 .
\]
For nonconstant inner \(\eta\), \(1+\eta\) and \(1-\eta\) are outer. A quick verification is that their analytic logarithms have bounded imaginary part; after subtracting the constant term, the real and imaginary parts have equal \(L^2\) means at every radius, so the logarithm is in \(H^2\). The mean of its real boundary part therefore equals its value at zero, which excludes any singular inner factor (and there are no zeros). Thus the defect inner factor is constant.

A separate finite contact evaluation of (1) gives an explicit rank formula when \(\theta\) itself is any finite Blaschke product of degree \(n\ge1\). If its zeros, with multiplicities, are \(b_1,\ldots,b_n\), write \(D(z)=\prod_{j=1}^n(1-\overline b_j z)\). The standard rational model representation is \(K_\theta^\infty=\{P/D:\deg P\le n-1\}\); it follows, for example, by repeatedly using \(K_{\theta_1\theta_2}^2=K_{\theta_1}^2\oplus\theta_1K_{\theta_2}^2\) and the one-zero kernel. For a non-inner \(f=P/D\) of norm at most one, let the distinct zeros of \(\mathcal A=|D|^2-|P|^2\) on the unit circle be \(\zeta_j=e^{it_j}\) of angular orders \(2\mu_j\), and set \(M=\sum_j\mu_j\), \(H(z)=\prod_j(z-\zeta_j)^{\mu_j}\). Orders are even since \(\mathcal A\ge0\) and is a nonzero real-analytic trigonometric polynomial. With \(h=Q/D\), (2) up to scaling requires \(|Q|^2=O(\mathcal A)\), equivalent to \(Q=HU\) for a polynomial \(U\) of degree at most \(n-1-M\); the other requirement is \(\operatorname{Re}(HU\bar P)=O(\mathcal A)\). The latter is equivalent to precisely the real homogeneous jet conditions
\[
 \frac{d^\ell}{dt^\ell}\operatorname{Re}
 \big(H(e^{it})U(e^{it})\overline{P(e^{it})}\big)\Big|_{t=t_j}=0,
       \qquad \mu_j\le\ell<2\mu_j.                            \tag{4}
\]
Lower derivatives already vanish by the factor \(H\), and away from the listed contacts the positive \(\mathcal A\) is bounded below on compact subarcs. Thus \(M\ge n\) gives extremality; for \(M<n\), extremality is exactly real rank \(2(n-M)\) of the \(M\times2(n-M)\) matrix (4) on monomials and imaginary monomials, and the minimal face dimension is \(2(n-M)-\operatorname{rank}_{\mathbb R}(4)\). This recovers Dyakonov's finite-polynomial type of criterion and extends it to arbitrary denominators of finite model spaces.

In contrast, in an infinite-dimensional \(K_\theta^\infty\), no non-inner \(f\) holomorphic on a neighborhood of the closed disk can be extreme. Here \(a\) has finitely many contacts of orders \(2\mu_j\); if there are no contacts the same argument has no constraints. The linear span of reproducing kernels \(k_\lambda=(1-\overline{\theta(\lambda)}\theta)/(1-\bar\lambda z)\), \(\lambda\in\mathbb D\), is infinite-dimensional, since it is dense in the infinite-dimensional Hilbert model space \(K_\theta^2\). Choose an arbitrarily large finite independent family. Each linear combination has the form \(R+\theta S\), for rational \(R,S\) analytic near the closed disk. Impose that both \(R\) and \(S\) vanish to order at least \(2\mu_j\) at every \(\zeta_j\). These are at most \(4M\) complex homogeneous linear conditions on the coefficients; with more independent kernels there is a nonzero resulting \(h\). Since \(|\theta|=1\) almost everywhere, \(|h|=O(a)\) around all contacts and off them, and (2) holds after rescaling. The non-inner normalized kernel example above is therefore truly nonrational whenever \(\theta\) is infinite.

## 3. Non-inner strongly extreme points with finite boundary spectrum

Let \(\eta\) be any infinite inner function with finite nonempty boundary spectrum \(E\subset\mathbb T\) (outside \(E\) it extends across the circle with unimodular values). Choose a nonconstant finite Blaschke product \(B\) so that \(B=1\) on \(E\), set \(\theta=zB^2\eta\), and put
\[
       f=\frac{(1+B)^2-\eta(1-B)^2}{4}.                       \tag{5}
\]
Such a \(B\) can be constructed without a boundary interpolation theorem: if \(G(z)=\sum_{\zeta\in E}w_\zeta(\zeta+z)/(\zeta-z)\) with each \(w_\zeta>0\), then \(B=(G-1)/(G+1)\), rational inner and equal to 1 at the poles in \(E\). Multiplying \(\eta\) by the finite factors does not change its boundary spectrum: all these factors are analytic and nonzero on the circle. In particular this gives examples with every prescribed finite nonempty spectrum, since the singular inner function of an atomic positive measure supported on \(E\) is one possible \(\eta\).

To check (5), denote \(R=(1+B)^2/4,\ S=-(1-B)^2/4\), and \(r=|1+B|^2/4,\ s=|1-B|^2/4\) on the circle. There \(R=Br,\ S=Bs,\ r+s=1\), so \(f=B(r+s\eta)\) has modulus at most one; \(C_\theta f=\eta R+S\) is bounded analytic. As \(B\to1\) near \(E\), \(|f|\to1\) essentially uniformly there, so its norm is one. The defect is \(a=rs|1-\eta|^2\) and is nonzero. Its analytic factorization is
\[
       \theta a=z A^2,\qquad A=\frac{(1-B^2)(1-\eta)}4 .
\]
Indeed \(rs=|1-B^2|^2/16\) and \(B^2rs=-(1-B^2)^2/16\); also \(\eta|1-\eta|^2=-(1-\eta)^2\). Both factors of \(A\) are outer as above, so \(I=z\) and the only possible \(q\) in (1) are constants. With this choice of phase for \(A\),
\[
       F=f/A=\frac{1+B^2}{1-B^2}
               +\frac{2B}{1-B^2}\frac{1+\eta}{1-\eta}.
\]
Writing \(B=e^{i\beta}\) and \(H_\eta=(1+\eta)/(1-\eta)\) on the circle, the boundary value of \(H_\eta\) is purely imaginary where finite, and
\[
       \operatorname{Im}F=\cot\beta,\qquad
       \operatorname{Re}F=-\frac{\operatorname{Im}H_\eta}{\sin\beta}
       \quad\hbox{away from the exceptional points.}            \tag{6}
\]
There are infinitely many points of \(\mathbb T\setminus E\) where \(\eta=1\). Otherwise \(H_\eta\), which has positive real part in the disk, would be rational: its representing positive Herglotz measure is supported on \(E\) together with those finitely many phase-one points, since on the other open arcs it is analytic across the circle with real part zero. This support assertion follows weakly from the Poisson approximation to the representing measure, since the real parts converge uniformly to zero on compact subarcs there. The finite atomic Herglotz formula would make \(\eta\) rational, impossible. Choose one of those points where \(B\ne \pm1\), which is possible because \(B\) is finite. At it the meromorphic \(H_\eta\) has a genuine pole, and its boundary imaginary part is unbounded, whereas \(\cot\beta\) stays bounded. Consequently a constant \(q=x+iy\) for which \(2\operatorname{Re}(q\bar F)\) is bounded must have \(x=0\). Equation (6) near any point \(B=1\) gives \(y=0\) as well, since the cotangent is essentially unbounded there independently of \(\eta\). This proves extremality.

We finish with a general sufficient condition converting this into **strong extremality** (not an equivalence asserted for all model spaces). If \(f\) is extreme and \(|f|\) tends essentially uniformly to 1 near the closed boundary spectrum \(E\) of \(\theta\), then it is strongly extreme. Suppose \(\|f\pm h_j\|_\infty\le1+\delta_j\) with \(\delta_j\downarrow0,\ h_j\in K_\theta^\infty\). The \(h_j\) and \(C_\theta h_j\) are bounded in norm. Any locally uniform subsequential limit of the \(h_j\) lies in \(K_\theta^\infty\), because on bounded analytic families locally uniform convergence implies weak-* boundary convergence (test trigonometric polynomials then approximate \(L^1\)), and \(K_\theta^\infty\) is weak-* closed by its Fourier conditions. The limit satisfies the exact midpoint conditions and hence equals zero. Thus \(h_j\to0\) locally uniformly inside.

On any compact arc away from \(E\), the \(h_j\) extend analytically across it as a uniformly locally bounded family: their exterior expression is
\[
       \theta(z)z^{-1}\overline{(C_\theta h_j)(1/\bar z)}.
\]
It agrees with interior boundary values almost everywhere and is uniformly locally bounded on a fixed outer collar where \(\theta\) extends. To justify gluing, one can take distributional \(\bar\partial\) of the bounded function defined by the two expressions on the two sides in a smaller sector: radial integration on each side and dominated convergence give opposite boundary trace terms, which cancel, so the glued function is holomorphic by the holomorphic Weyl lemma. Normal-family compactness on these extended sectors and uniqueness from the interior then give uniform convergence of \(h_j\) to zero on each such compact arc. On a small neighborhood of \(E\), averaging the two approximate midpoint inequalities instead gives the pointwise bound
\[
       |h_j|^2\le (1+\delta_j)^2-|f|^2 .
\]
Given any \(\epsilon>0\), shrink that neighborhood so that \(1-|f|^2\le\epsilon\) essentially uniformly, use uniform convergence on the compact complement, and then let \(\epsilon\) go to zero. This proves \(\|h_j\|_\infty\to0\). For (5) the required boundary behavior is already verified (indeed \(1-|f|^2\le4s\)), proving the asserted strongly extreme family.

## Prior and scope

The exact original questions above are stated in the 2010 report and in 2014; see also Dyakonov's [*Inner Functions as Strongly Extreme Points*, Theorem 1.1 (2023)](https://arxiv.org/pdf/2301.11162#page=3), which extends the classical only-inner strong-extreme result to finite-codimensional subspaces of \(H^\infty\). An infinite-dimensional model space is not that setting. The weighted contact test (4) is modeled on Dyakonov's known \(\theta=z^n\) jet rank proof (2003, [*Extreme Points in Spaces of Polynomials*](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2003/0010/0005/MRL-2003-0010-0005-a014.pdf)); the broader outer-defect reduction and infinite-dimensional examples are separate. Targeted searches for extremality and strong extremality in \(K_\theta^\infty\), finite Blaschke contact tests, and the 2014/2023 problem did not locate these exact results. Results about \(K_\theta^1\), the convex set of measures giving isometric embeddings, or strong extreme points of quotient spaces are not statements about this unit ball. We make no full evaluation of (1) for infinite defect \(I\), and no general classification of strong extremality in arbitrary infinite model spaces.
