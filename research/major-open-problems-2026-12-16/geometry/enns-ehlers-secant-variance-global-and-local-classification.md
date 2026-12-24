# Enns–Ehlers secant variance: the global counterexample and the transition at dimension ten

*Research draft. Internally checked; no external peer review.*

Choose \(X\) uniformly from a convex body \(K\subset\mathbb R^d\), independently choose \(U\) uniformly from the sphere, and let \(L_K\) be the length of \(K\cap(X+\mathbb R U)\). This is the interior-point, or \(\nu\), model, not invariant line measure conditioned to hit \(K\). At any prescribed positive volume:

* In the plane the disk uniquely minimizes \(\operatorname{Var}L_K\), as proved by Davy.
* In every \(d\ge3\), the infimum is zero, is not attained, and is approached by smooth, strictly convex ellipsoids. Thus the ball-minimality conjecture is false in every higher dimension.
* For \(3\le d\le9\), the ball nevertheless is a strict local minimum up to translation in the Hausdorff topology of **all** convex bodies of the prescribed volume. For \(d\ge10\), it is a saddle, already with a decreasing volume-preserving ellipsoidal perturbation. The second-variation eigenvalues below give the complete sign test by harmonic degree.

**Original question and distinction.** [Enns–Ehlers, *Random paths through a convex region*, J. Appl. Probab. 15 (1978), 144–152](https://doi.org/10.2307/3213244) is the original attribution in [Davy, *Inequalities for moments of secant length* (1984), pp. 243 and 245, especially (8)](https://link.springer.com/content/pdf/10.1007/BF00531779.pdf#page=3). Davy records the literal equal-volume variance-minimization conjecture, proves the disk case, and leaves \(d\ge3\) open. Her separate question at p. 246 concerns normalized invariant-line moment ratios. The [Luo–Wei solution to Heinrich's planar chord-ratio conjecture](https://arxiv.org/abs/2612.13277) is therefore not a solution of this variance question. The local proof uses the individual Riesz radial identity and sphere spectra in [Figalli–Fusco–Maggi–Millot–Morini, (5.19)–(5.20), (7.5)–(7.6), (7.12)](https://arxiv.org/pdf/1403.0516#page=28); the comparison of the two orders and the dimension transition are for the different variance functional here.

## 1. Global infimum

Scale to \(|K|=|B|=\kappa_d\), where \(B\) is the unit ball. Write \(m_p=\mathbb E L_B^p\). For any invertible linear map \(A\), conditional on \(U=u\), the chord in \(AB\) has length \(|A^{-1}u|^{-1}\) times the unit-ball chord through the uniform point \(A^{-1}X\) in direction \(A^{-1}u/|A^{-1}u|\). By rotational invariance this ball chord has the same law for every \(u\). In particular
\[
 L_{AB}\stackrel{\mathrm{law}}=L_B Z,\qquad
 Z=|A^{-1}U|^{-1},\qquad L_B\ \text{independent of }Z.                 \tag{1}
\]
For \(R>1\), use \(A=\operatorname{diag}(R,\ldots,R,r)\) with \(r=R^{-(d-1)}\); its determinant is one. Put \(c_d=\Gamma(d/2)/[\sqrt\pi\,\Gamma((d-1)/2)]\). For \(d\ge3\), \(U_d\) has bounded density \(c_d(1-t^2)^{(d-3)/2}\) on \((-1,1)\). Then
\[
 Z^2=\frac{R^2}{1+((R/r)^2-1)U_d^2},\qquad
 \mathbb E Z^2\sim \pi c_d Rr,\qquad
 \mathbb E Z=O_d\big(r\,\log(R/r)\big).
\]
Indeed, with \(b=\sqrt{(R/r)^2-1}\), substitute \(t=s/b\) in the two integrals. The second-moment integrand, divided by \(R^2/b\), converges to \(c_d/(1+s^2)\) with that same integrable majorant. The first is bounded by \(2c_d(R/b)\operatorname{arsinh}b\). Thus (1) gives even the equivalent
\[
 \operatorname{Var} L_{AB}\sim m_2\pi c_d R^{2-d}\ \longrightarrow\ 0.      \tag{2}
\]
No convex body with interior has constant \(L_K\). A ball in its interior gives a positive probability of long chords. For small chords, choose an exposed point \(z\) with exposing normal \(n\), and choose \(u\perp n\). The parallel lines through interior points approaching \(z\) have chord length tending to zero: otherwise compactness would give two distinct points on the exposed line \(z+\mathbb R u\), which meets \(K\) only at \(z\). The length is continuous jointly at \((x,u)\) when \(x\) is interior (equivalently, both one-sided radial lengths of \(K-x\) are continuous there, by the inner-ball bound). Hence short chords also have positive probability. This proves nonattainment.

We will use the polar pair-integration formula
\[
 M_p(K):=\mathbb E L_K^p=C_p J_p(K),\qquad
 C_p=\frac{p(p+1)}{d\kappa_d^2},\qquad
 J_p(K)=\int_K\int_K |x-y|^{p-d}\,dx\,dy \quad (p>0).                  \tag{3}
\]
Indeed, in polar coordinates \(y=x+tu\), the kernel times the radial Jacobian is \(t^{p-1}\). For a parallel interval of length \(l\), the integral over the first point and positive \(t\) is \(l^{p+1}/[p(p+1)]\). The interior-point model contributes \(\int l^{p+1}\) divided by \(\kappa_d |S^{d-1}|\). In \(d=2\), \(J_2(K)=\kappa_2^2\) is constant and \(J_1\) is uniquely maximized by the disk by strict Riesz rearrangement (also Davy's theorem). This recovers the known planar result.

## 2. A uniform quadratic expansion, including the singular order

Let \(K\) be centered at its centroid, with radial function \(1+f\) and \(\delta=\|f\|_\infty+\operatorname{Lip}(f)\) small (use chordal sphere distance). Define
\[
 {\cal E}_p(f)=\int_{S^{d-1}}\int_{S^{d-1}}
       \frac{(f(u)-f(v))^2}{|u-v|^{d-p}}\,d\sigma(u)d\sigma(v),\qquad
 D_p=J_p(B)-J_p(K).
\]
For \(p=1,2\), uniformly at such \(f\),
\[
 D_p=\frac12\left({\cal E}_p(f)
        -\frac{p(d+p)J_p(B)}{|S^{d-1}|}\|f\|_2^2\right)
       +O_d\big(\delta({\cal E}_p(f)+\|f\|_2^2)\big).                    \tag{4}
\]
For completeness, write the double polar integrand as
\[
 F_{u,v}(s,t)=\frac{s^{d-1}t^{d-1}}{((s-t)^2+st|u-v|^2)^{(d-p)/2}} .
\]
For symmetric \(F\), twice its integral over \([0,a]\times[0,b]\) is the sum of its integrals over \([0,a]^2,[0,b]^2\) minus the integral over \([\min(a,b),\max(a,b)]^2\). Take \(a=1+f(u)\), \(b=1+f(v)\). By rotation and homogeneity the first two terms contribute \(J_p(B)|S^{d-1}|^{-1}\int (1+f)^{d+p}d\sigma\). In the last integral \(s,t=1+O(\delta)\) and \(|s-t|\le \delta |u-v|\), so its contribution before the factor \(1/2\) is \({\cal E}_p(f)(1+O_d(\delta))\), even for \(p=1\). Finally \(\int(1+f)^d=|S^{d-1}|\) implies
\[
  \int\big((1+f)^{d+p}-1\big)
       =\tfrac12 p(d+p)\int f^2+O_d(\delta\|f\|_2^2).
\]
This proves (4) without individual nonintegrable boundary terms.

The eigenvalues \(\mu_{p,\ell}\) of the form \({\cal E}_p\) on degree \(\ell\) satisfy
\(\mu_{p,1}=p(d+p)J_p(B)/|S^{d-1}|\): insert a small translation of the ball in (4), whose first radial derivative is a coordinate function and for which \(D_p=0\). The expansion (4) did not require centering; centering is used only below. Writing \(f_\ell\) for the spherical harmonic components, put \(q_{p,\ell}=(\mu_{p,\ell}-\mu_{p,1})/2\). Thus the main term in (4) is \(\sum_{\ell\ge0}q_{p,\ell}\|f_\ell\|_2^2\). The form diagonalization is valid for Lipschitz \(f\) by [the cited sphere form formula (7.12)](https://arxiv.org/pdf/1403.0516#page=39) and smooth approximation: a uniformly Lipschitz angular mollification converges uniformly and in the two forms by dominated convergence (difference quotients are bounded by a fixed constant times \(|u-v|\)).

## 3. Comparing the two harmonic spectra

Suppose \(d\ge3\), put \(a=(d-2)/2\), and write \(s_{d-2}=|S^{d-2}|\). For \(1<p<d\), the convolution with kernel \(|u-v|^{p-d}\) on the sphere has eigenvalues \(\lambda_{p,\ell}\) satisfying
\[
 \frac{\lambda_{p,\ell}}{\lambda_{p,0}}
  =\frac{((d-p)/2)_\ell}{((d+p-2)/2)_\ell},
 \qquad q_{p,\ell}=\lambda_{p,1}-\lambda_{p,\ell}.                       \tag{5}
\]
Here \((b)_\ell=b(b+1)\cdots(b+\ell-1)\) with \((b)_0=1\); (5) is the Riesz sphere formula (7.13) of the cited reference with order \(p-1\). It also gives
\[
 q_{1,\ell}=s_{d-2}\sum_{j=1}^{\ell-1}\frac{1}{j+a+1/2},\qquad
 q_{2,\ell}=\lambda_{2,0}\,a\sum_{j=1}^{\ell-1}
                           \frac{1}{(j+a)(j+a+1)}\quad(\ell\ge2).       \tag{6}
\]
For the first identity, telescope \(\lambda_{p,j}-\lambda_{p,j+1}=\lambda_{p,j}(p-1)/(j+(d+p-2)/2)\) and take \(p\downarrow1\). Integrating the pole in angular coordinates gives \((p-1)\lambda_{p,0}\to s_{d-2}\), and \(\lambda_{p,j}/\lambda_{p,0}\to1\) for fixed \(j\). Convergence of the energy on each harmonic follows directly from the integrable difference square. For the second identity \(\lambda_{2,j}/\lambda_{2,0}=a/(a+j)\).

The ratio \(q_{2,\ell}/q_{1,\ell}\) is strictly decreasing in \(\ell\ge2\) and tends to zero: it is a positive weighted average, up to a constant, of
\[
 \frac{j+a+1/2}{(j+a)(j+a+1)}
   =\frac12\left(\frac1{j+a}+\frac1{j+a+1}\right),
\]
and the numerator sum in (6) stays bounded while the denominator sum diverges. From (3) and \(\operatorname{Var}L_K=M_2(K)-M_1(K)^2\),
\[
 \operatorname{Var}L_K-\operatorname{Var}L_B
   =2m_1 C_1D_1-C_2D_2-C_1^2 D_1^2.
\]
Thus the quadratic sign test is
\[
 w_\ell=2m_1 C_1 q_{1,\ell}-C_2q_{2,\ell},\qquad \ell\ge2.              \tag{7}
\]
In particular, \(w_\ell/q_{1,\ell}\) increases strictly, eventually is positive, and is positive for every \(\ell\ge2\) precisely if \(w_2>0\).

## 4. Dimension cutoff and Hausdorff-local conclusion

It is convenient to determine \(w_2\) without the absolute constants in (6). Take a nonzero symmetric trace-zero matrix \(Q\) and \(A=\exp(tQ)\) in (1). Its first radial derivative is \(u^\top Q u\), a nonzero degree-two harmonic. Using
\(\mathbb E(U^\top Q^2U)=\operatorname{tr}Q^2/d\) and
\(\mathbb E(U^\top QU)^2=2\operatorname{tr}Q^2/[d(d+2)]\), expansion gives
\[
 \mathbb E |A^{-1}U|^{-p}
   =1+\frac{p(p-d)}{d(d+2)}\operatorname{tr}Q^2\,t^2+O_Q(t^3).
\]
Hence the sign of \(w_2\) is the sign of \((d-1)m_1^2-(d-2)m_2\). The unit-ball chord is \(2\sqrt{1-Y}\), where \(Y\) is the squared projection radius of a uniform ball point onto \(u^\perp\); \(Y\) has beta parameters \(((d-1)/2,3/2)\). Thus
\[
 m_1=\frac{4}{\sqrt\pi}\frac{\Gamma((d+2)/2)}{\Gamma((d+3)/2)},\qquad
 m_2=\frac{12}{d+2},\qquad
 R_{d+2}=R_d\left(1-\frac1{(d+3)^2}\right),\quad R_d=\frac{m_1^2}{m_2}.
\]
Compare \(R_d\) with the increasing \((d-2)/(d-1)\). On each parity it suffices to check \(d=8,10\) and \(d=9,11\), respectively. The corresponding \(m_1\) are \(1024/(315\pi)\), \(2048/(693\pi)\), \(63/64\), \(231/256\). Direct squaring gives \(R_8>6/7,\ R_9>7/8,\ R_{10}<8/9,\ R_{11}<9/10\) (for the even comparisons \(3.14<\pi<22/7\) suffices). This gives \(w_2>0\) up to \(d=9\) and \(w_2<0\) from \(d=10\) on.

For the positive range, verify uniformity of the local minimum. The volume and centroid equations give \(\|f_0\|_2+\|f_1\|_2=O_d(\|f\|_2^2)\) by Taylor expansion of \((1+f)^d\), \((1+f)^{d+1}\), respectively. In (4) and (7), the resulting degree-zero and degree-one contributions can be put in the remainder. By (6), \(q_{1,\ell}\ge q_{1,2}>0\) for \(\ell\ge2\), so
\({\cal E}_1(f)+\|f\|_2^2\le C_d\sum_{\ell\ge2}q_{1,\ell}\|f_\ell\|_2^2\)
for sufficiently small \(\delta\). Here \(\mu_{1,\ell}=2q_{1,\ell}+\mu_{1,1}\), and the controlled lower degrees can be absorbed. Also \({\cal E}_2(f)\le2{\cal E}_1(f)\) and \({\cal E}_1(f)+\|f\|_2^2=O_d(\delta^2)\); consequently \(D_1^2\) is of lower order in the same quadratic norm. Equation (7) now gives
\[
 \operatorname{Var}L_K-\operatorname{Var}L_B
   \ \ge\ c_d'\sum_{\ell\ge2}q_{1,\ell}\|f_\ell\|_2^2>0
\]
unless \(f=0\). This only requires small Lipschitz radial norm. Moreover, a centroid-centered convex body satisfying \((1-\varepsilon)B\subset K\subset(1+\varepsilon)B\) has \(\operatorname{Lip}(f)=O(\sqrt\varepsilon)\): each support normal \(n\) at \((1+f(u))u\) has \(n\cdot u\ge(1-\varepsilon)/(1+\varepsilon)\). The gauge \(1/(1+f(u))\) is convex as a positively homogeneous function; its subgradients at \(u\) are the corresponding support normals divided by the support heights (bounded below by \(1-\varepsilon\)). Their tangential components are \(O(\sqrt\varepsilon)\). Integrating the tangential derivative along sphere arcs proves the bound, including nonsmooth bodies. Translating a Hausdorff-near body to its centroid preserves convergence to \(B\), because the centroids converge by convergence of the bounded-domain volume integrals. This proves the claimed all-convex Hausdorff-local minimum.

For \(d\ge10\), the ellipsoids already give strictly lower variance arbitrarily near the ball, while any sufficiently high harmonic with \(w_\ell>0\) gives strictly higher variance under a sufficiently small smooth volume-corrected radial perturbation (strict convexity persists by \(C^2\) closeness). Therefore the ball is a saddle in exactly those dimensions, completing the local classification.
