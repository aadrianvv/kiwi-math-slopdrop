# Quantitative weighted Bergman zeros from the Bessel limit

Research manuscript, 17 December 2026. The proof passed an independent adversarial audit; literature priority remains provisional. This concerns Problem 4 of Boas's 2000 survey, not his Problem 5 about the unweighted kernel of a convex domain.

Let \(G\subset\mathbb C^d\) be a bounded domain containing the Euclidean ball \(B(0,r)\), \(r>0\). Denote by \(K_{G,t}\) the Bergman reproducing kernel with respect to \(\exp(-t|z|)\,dV(z)\), where \(dV\) is Lebesgue measure. Let \(R=tr\) and \(\nu=d-1/2\). Denote the positive zeros of \(J_\nu\) in order by \(j_{\nu,k}\).

**Theorem.** Fix \(d\) and \(0<b<1/4\). For all sufficiently large \(R\) depending only on \(d,b\), for every complex unit vector \(v\), the holomorphic slice
\[
  \zeta\longmapsto K_{G,t}(\zeta v,-b r v)
\]
has exactly \(bR/\pi+O_d(1)\) zeros, all simple, in a disk \(|\zeta|<\rho_t\) with \(\rho_t=br+O_{d,b}(1/t)\), \(\rho_t\le br\). More precisely, let \(\sigma_R\le bR\) be the largest midpoint between two consecutive \(j_{\nu,k}\)'s and put \(\rho_t=\sigma_R^2/(bRt)\). There is one zero for each \(j_{\nu,k}<\sigma_R\); its distance from \(j_{\nu,k}^2/(bRt)\) is at most \(3t^{-1}e^{-c_b R}\), with \(c_b>0\) independent of \(G,r,v\). In particular this counts a linear number of distinct simple zeros in each such slice, whether or not \(G\) itself is radial.

**Explicit planar bound.** For \(d=1\) and \(tr\ge100\), \(K_{G,t}(z,-\pi/t)\) has exactly one zero in \(|tz-\pi|<1/10\). The bound is uniform over all \(G\supset B(0,r)\), with no convexity or boundary regularity. Neither the number \(100\) nor the fraction \(1/4\) is claimed optimal.

## 1. The domain sandwich and radial moments

For a fixed positive weight with locally positive lower bound, evaluation in the weighted Bergman Hilbert space is a continuous functional by the holomorphic mean-value inequality on small balls. The space is complete by the same local control on Cauchy sequences. If \(U'\subset U\), restriction of holomorphic functions in the Hilbert space on \(U\) to \(U'\) is a contraction. Apply this to any finite linear combination of evaluations in \(U'\): its dual norm squared is the corresponding quadratic form of the kernel Gram matrix, and its supremum on the smaller-domain unit ball is at least its supremum on the larger-domain unit ball. Consequently \(K_U\preceq K_{U'}\) in positive-semidefinite kernel order on \(U'\). These statements also hold for the whole-space weighted holomorphic Hilbert space used below, which contains all polynomials.

Scaling gives \(K_{G,t}(z,w)=t^{2d}K_{tG,1}(tz,tw)\), by the norm transformation or the reproducing identity. Put \(D=tG\supset B_R=B(0,R)\), and let \(K_\infty\) denote the whole-space kernel for \(e^{-|z|}\,dV(z)\). On \(B_R\) we have
\[
             K_\infty\preceq K_{D,1}\preceq K_{B_R,1}.
\]
Applying the two-by-two positive-semidefinite determinant bound to \(K_{D,1}-K_\infty\) yields
\[
\begin{split}
 |K_{D,1}(z,w)-K_\infty(z,w)|^2
  &\le [K_{B_R,1}(z,z)-K_\infty(z,z)]\\
  &\hspace{1.4cm}\times[K_{B_R,1}(w,w)-K_\infty(w,w)].
\end{split}                                                     \tag{1}
\]
This cross-term bound does not require either kernel value off the diagonal to be positive.

For \(a>0\) write \(\gamma(a,R)=\int_0^R s^{a-1}e^{-s}\,ds\). Coordinate rotation invariance makes monomials orthogonal in the radial spaces. They are complete by the Taylor series and angular Parseval at each radius, followed by monotone convergence of the squared norm sums. For a multi-index \(\alpha\) of total degree \(k\), its squared monomial norm on \(B_R\) is \(2\pi^d\alpha!\,\gamma(2k+2d,R)/(k+d-1)!\); the sphere integral also follows by comparing radial integration of the complex Gaussian with the product of its one-dimensional integrals. Summing the degree-\(k\) monomials by the multinomial identity gives
\[
  2\pi^d K_{B_R,1}(z,w)=F_{d,R}(\langle z,w\rangle),
  \qquad
  F_{d,R}(u)=\sum_{k\ge0}\frac{(k+d-1)!}{k!\,\gamma(2k+2d,R)}u^k. \tag{2}
\]
The inner product here is linear in \(z\) and conjugate linear in \(w\). The same formula with \(\Gamma\) in place of \(\gamma\) gives the entire function \(F_d\) for \(K_\infty\). Write \(E_{d,R}=F_{d,R}-F_d\). Its coefficients are nonnegative, so \(E_{d,R}\) increases on \([0,R^2)\); by (1) the absolute difference \(2\pi^d|K_{D,1}-K_\infty|\) for \(|z|,|w|\le x<R\) is at most \(E_{d,R}(x^2)\).

## 2. Exponential uniform approximation over a macroscopic ball

For integer \(a=2k+2d\) write
\[
      q=e^{-R}\sum_{l=0}^{a-1}R^l/l!,
      \qquad \gamma(a,R)=\Gamma(a)(1-q).
\]
For \(a\le0.9R\), \(q\le e^{-R/200}\) by the lower-tail Chernoff bound for a Poisson variable of mean \(R\), so \(q/(1-q)\le2q\) for sufficiently large absolute \(R\). Also \(q\le10 e^{-R} R^{a-1}/(a-1)!\) by summing backward from the last term with ratios at most \(0.9\). The low-degree part of \(E_{d,R}(x^2)\) is thus at most
\[
 20 R^{2d-1} e^{-R}
 \sum_{k\ge0}
   \frac{(k+d-1)!}{k!}\frac{(Rx)^{2k}}{[(2k+2d-1)!]^2}
 \ \le\ 20 R^{2d-1}\exp(-R+2\sqrt{Rx}).
\]
For the last bound, \((k+d-1)!/k!\le(2k+2d-1)!/(2k)!\). Bound the remaining sum by \(\sum_{m\ge0}(Rx)^m/(m!)^2\le e^{2\sqrt{Rx}}\); these are the diagonal terms of \(e^{\sqrt{Rx}}e^{\sqrt{Rx}}\).

For \(a>0.9R\), the direct integral lower bound \(\gamma(a,R)\ge e^{-R}R^a/a\) gives, with \(x\le bR\), a total at most
\[
  \frac{2e^R}{R^{2d}}\sum_{2k+2d>0.9R}(k+d)^d b^{2k}
    \le C_{d,b} R^{-d}\exp\!\big((1+0.9\log b)R\big).
\]
Here the smallest \(k\) in the sum is \(0.45R-d+O(1)\) for \(R\) large with \(d\) fixed; the remaining polynomial times geometric series is bounded by a constant times \(R^d\) times the first geometric power. Both \(-1+2\sqrt b\) and \(1+0.9\log b\) are negative for \(b<1/4\). Choosing \(0<\kappa_b<\min(1-2\sqrt b,-1-0.9\log b)\) and absorbing polynomial factors shows that for all large \(R\) depending only on \(d,b\),
\[
 \sup_{|z|,|w|\le bR} 2\pi^d|K_{D,1}(z,w)-K_\infty(z,w)|
 \le C_{d,b} e^{-\kappa_b R}.                                  \tag{3}
\]

## 3. Bessel zeros and no additional zeros inside the count disk

Gamma duplication in the coefficients of \(F_d\) gives
\[
   \varphi_d(x):=F_d(-x^2)
      =\sqrt{\pi}\,2^{-\nu}\,x^{-\nu}J_\nu(x).
\]
The right side denotes its even entire series. Its zeros are precisely the simple \(\pm j_{\nu,k}\) (for example, use the standard [Bessel product, DLMF 10.21.15](https://dlmf.nist.gov/10.21.E15)). One can also verify absence of nonreal zeros directly: the rescaled radial solution \(u(s)=\varphi_d(xs)\) satisfies \(-(s^{2\nu+1}u')'=x^2s^{2\nu+1}u\), regular at \(s=0\). If \(u(1)=0\), integration against \(\overline u\) gives \(x^2>0\); ordinary differential equation uniqueness at \(x\ne0\) implies simplicity of the real Bessel zero. The orders here are half-integral; their finite sine/cosine expansion (or the standard three-term Bessel recursion from \(J_{\pm1/2}\)) gives, on \(\operatorname{Re}x\ge0\), \(|x|\) large,
\[
 \varphi_d(x)=2^{1-d}x^{-d}
   \big(\cos(x-d\pi/2)+O_d(e^{|\Im x|}/|x|)\big).                 \tag{4}
\]
Thus the positive zeros have spacing tending to \(\pi\), \(j_{\nu,k}=\pi k+O_d(1)\), and near each zero \(j\) there is a fixed-radius neighborhood on which
\[
  |\varphi'_d(j)|\ge c_d(1+j)^{-d},\qquad
  |\varphi''_d(x)|\le C_d(1+j)^{-d}.
\]
For large \(j\) this follows by differentiating the finite trigonometric expansion, whose leading derivative at a zero is bounded away from zero after multiplication by \(j^d\); the finitely many remaining zeros are simple.

Put \(W=bR\) and in scaled coordinates consider the even holomorphic function
\[
              \Psi_R(x)=2\pi^d K_{D,1}((x^2/W)v,-Wv)
                       \qquad (|x|\le bR).
\]
Both arguments lie within radius \(bR\), so (3) bounds \(|\Psi_R-\varphi_d|\) there. On the circle \(|x|=\sigma_R\), (4) and evenness give \(|\varphi_d(x)|\ge c_d\sigma_R^{-d}\). In fact if \(|\Im x|\ge1\) the cosine's modulus dominates \(e^{|\Im x|}\) by a positive constant, and if \(|\Im x|<1\) the real part is within \(O(1/\sigma_R)\) of one of \(\pm\sigma_R\), a positive distance from the cosine zeros by the Bessel midpoint, (4), and eventual spacing. Consequently Rouché's theorem on this circle gives exactly as many roots with multiplicity as \(\varphi_d\). There is also exactly one root in each disk \(|x-j|<\delta_R=e^{-\kappa_b R/2}\) with \(j=\pm j_{\nu,k}\), \(|j|<\sigma_R\): the derivative and Taylor bounds above give a lower modulus \(c_d(1+|j|)^{-d}\delta_R/2\) on each circle, larger than (3). These disjoint disks account for all roots in the count circle. All resulting roots are simple.

The map \(x\mapsto x^2/(Wt)\) is two-to-one between the counted domain disks away from zero, and paired roots \(x,-x\) give the same zero of the requested original slice. No root is at zero by the preceding count. Thus the original count equals the number of positive \(j<\sigma_R=bR+O_d(1)\). A root associated to \(j>0\) lies within \((2j+\delta_R)\delta_R/(Wt)\le3\delta_R/t\) of \(j^2/(Wt)\). This proves the claimed exact count and localization. For a non-reflection-invariant domain the perturbed roots need not themselves be real, and the theorem does not require this.

## 4. An explicit uniform threshold in one complex dimension

Let \(d=1,\ R\ge100,\ x\le4\). Use \(a\le R/2\) for the low terms instead. Then \(q\le e^{-R/8}<1/2\), and the backward geometric factor is at most 2 rather than 10. The argument in §2 bounds the low error by \(4R e^{-R+4\sqrt R}\le4R e^{-3R/5}\). In the high range \(k\ge\lfloor R/4\rfloor\) and with \(y=(4/R)^2\) one has
\[
 \sum_{k\ge\lfloor R/4\rfloor}(2k+2)y^k
     =2y^{\lfloor R/4\rfloor}
         \left(\frac{\lfloor R/4\rfloor+1}{1-y}
                       +\frac{y}{(1-y)^2}\right)
     \le R\,y^{R/4-1}.
\]
Hence the high error is at most \(R^{-1}e^R(4/R)^{R/2-2}\le R^{-1}e^{-R/2+6}\), since \(4/R\le0.04< e^{-3}\). Both bounds decrease for \(R\ge100\) and their sum is less than \(10^{-12}\).

Fix \(w=-\pi\) in scaled coordinates and let \(|z-\pi|=1/10\). The whole-space model \(2\pi K_\infty(z,-\pi)\) is \(\sin(\sqrt{\pi z})/\sqrt{\pi z}\). On the principal square-root branch, \(s=\sqrt{\pi z}\) has positive real part, \(|s|<4\), and
\[
   3/80\le |s-\pi|= \frac{\pi/10}{|s+\pi|}\le1/10.
\]
Use \(3<\pi<4\) and \(|s+\pi|<8\) for the lower bound. Taylor's inequality \(|\sin u|\ge |u|/2\) for \(|u|\le1/10\) then bounds the model below by \(3/640>10^{-12}\) on the circle. It has exactly one simple zero inside, at \(z=\pi\), since the zeros of \(\sin(\sqrt{\pi z})/\sqrt{\pi z}\) are at \(k^2\pi\), \(k\ge1\). Inequality (1) and Rouché give one simple zero of the actual kernel. Scaling back establishes the explicit assertion.

## Literature boundary

[Boas, *Lu Qi-Keng's Problem*, §6, Problem 4](https://arxiv.org/pdf/math/0001036#page=10) gives exactly the weight \(e^{-t|z|}\) on a bounded domain containing 0 and asks for quantitative choices of \(t\) in concrete examples. The qualitative sufficiently-large-\(t\) existence near the origin was already a consequence of [Engliš, *Asymptotic behaviour of reproducing kernels of weighted Bergman spaces*, Trans. AMS (1997)](https://doi.org/10.1090/S0002-9947-97-01843-6), as cited in Boas, and is not new here. The whole-space generalized Fock coefficient formulas are standard, e.g. [Bommier-Hato–Engliš–Youssfi, §2](https://users.math.cas.cz/~englis/77.pdf) and the [later hypergeometric presentation](https://doi.org/10.1155/2021/1365674). The distinct claims are an elementary effective threshold uniform in the planar inscribed ball, and the exponential positions and exact central-slice count of linearly many zeros for arbitrary domains in fixed dimension. Targeted searches for the same radial exponential weight, quantitative Problem 4 and Bessel-zero transfer did not find these exact estimates. Nothing here concerns the optimal onset parameter or the recently reported solution of the separate convex-domain Problem 5.
