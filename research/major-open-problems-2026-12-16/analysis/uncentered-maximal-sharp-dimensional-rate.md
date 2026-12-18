# Exact dimensional growth rate of uncentered Euclidean-ball maximal norms

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending. The new assertion is the matching upper exponential rate, and more generally the aperture formula with the same restricted weak and strong exponential rates.

For \(a\ge0\) let
\[
 M_{d,a} f(x)=\sup_{\substack{r>0\\|z-x|\le ar}}\frac{1}{|B(z,r)|}
                 \int_{B(z,r)} |f(y)|\,dy,\qquad x\in\mathbb R^d .
\]
Thus \(a=0\) is centered and \(a=1\) is the ordinary uncentered Euclidean-ball maximal operator. Open versus closed balls make no difference for Lebesgue integration or the supremum (slightly enlarge a ball if a strict aperture inequality is used). Write \(N_{d,a,p}\) for the \(L^p\)-operator norm, \(W_{d,a,p}\) for the \(L^p\to L^{p,\infty}\) norm, and \(Q_{d,a,p}\) for the latter restricted to indicators of single nontrivial finite-measure Euclidean balls. The weak norm is \(\|g\|_{p,\infty}=\sup_{\lambda>0}\lambda|\{|g|>\lambda\}|^{1/p}\).

**Theorem.** For every fixed \(1<p<\infty\) and \(0\le a<\infty\), let \(v=v(a,p)\in[0,1)\) be the unique solution
\[
 a(1-v^2)=(p-1)v(1+a^2+2av),\qquad c=1+a^2+2av.
 \tag{1}
\]
Then
\[
 \boxed{\ \lim_{d\to\infty}N_{d,a,p}^{1/d}
       =\lim_{d\to\infty}W_{d,a,p}^{1/d}
       =\lim_{d\to\infty}Q_{d,a,p}^{1/d}
       =\bigl[c(1-v^2)^{p-1}\bigr]^{1/(2p)}.\ }
 \tag{2}
\]
For \(a=1\), \(v=1/(2p-1)\), so with \(b=1-1/p\) the answer is
\[
 \lim_{d\to\infty}\|M_{d,1}\|_{p\to p}^{1/d}
      =\left[\frac{4b^b}{(1+b)^{1+b}}\right]^{1/2}.
 \tag{3}
\]
The theorem does not assert equality of the three finite-dimensional norms, a multiplicative \(1+o(1)\) asymptotic, or a weak-\((1,1)\) bound.

**Prior.** [Grafakos–Montgomery-Smith, Best constants for uncentred maximal functions, Bull. London Math. Soc. 29 (1997), 60–64](https://doi.org/10.1112/S0024609396002081), [arXiv:math/9412218, (14) and its following Stirling calculation](https://arxiv.org/pdf/math/9412218), already found exactly the lower rate in (3), from annular truncations of the critical radial power. They prove exponential growth, not that their lower base is optimal. Our contribution for the usual uncentered operator is the matching upper bound and the matching lower rate even for the weak norm restricted to single ball indicators. The proof also determines the rate at every fixed aperture. The centered strong dimension-free bound used below is classical, stated as Theorem A in [Stein–Strömberg, Behavior of maximal functions in Rⁿ for large n, Ark. Mat. 21 (1983), 259–269](https://projecteuclid.org/journals/arkiv-for-matematik/volume-21/issue-1-2/Behavior-of-maximal-functios-in-Rn-for-large-n/10.1007/BF02384314.pdf).

## 1. Upper bound by optimal Gaussian testing

Fix \(1<q<p\) and a variance parameter \(c_0>0\). Write \(G_{\sigma}\) for the Gaussian density with coordinate variance \(\sigma^2\). For a test ball \(B(z,r)\) in the supremum, use \(\sigma^2=c_0r^2/d\). Hölder with exponents \(q,q/(q-1)\) gives
\[
 \frac1{|B(z,r)|}\int_{B(z,r)} |f(y)|\,dy
 \le \bigl(G_\sigma*|f|^q(x)\bigr)^{1/q}\,
 \frac{\bigl(\int_{B(z,r)}G_\sigma(x-y)^{-1/(q-1)}\,dy\bigr)^{(q-1)/q}}
 {|B(z,r)|}. \tag{4}
\]
Let \(V\) be uniform on the unit \(d\)-ball of volume \(\omega_d\). After rescaling by \(r\), aligning \(z-x\) with the first axis and using \(u_0=|z-x|/r\le a\), the factor on the right is
\[
 \left(\frac{(2\pi c_0/d)^{d/2}}{\omega_d}\right)^{1/q}
 \left(\mathbb E e^{d|u_0e_1+V|^2/(2c_0(q-1))}\right)^{(q-1)/q}.
\]
Write \(V=\rho\Theta\) with uniform angular \(\Theta\in S^{d-1}\) independent of \(0\le\rho\le1\). After pairing \(\Theta_1\) with its negative, the expectation has the nonnegative integrand
\[
 e^{d(u_0^2+\rho^2)/(2c_0(q-1))}
 \cosh\!\bigl(d u_0\rho\Theta_1/(c_0(q-1))\bigr).
\]
It is nondecreasing separately in \(u_0,\rho\) on their positive ranges. Thus the second factor is at most the same with \(u_0=a,\rho=1\). Call the resulting deterministic bound \(C_d\). A probability Gaussian kernel is a mixture of normalized centered ball kernels by radial layer cake, so \(G_\sigma*|f|^q(x)\le M_{d,0}(|f|^q)(x)\) at all scales. Taking the supremum in (4) and using the dimension-free centered strong bound at exponent \(p/q>1\) proves
\[
 N_{d,a,p}\le C_d\,A_{p/q}^{1/q}. \tag{5}
\]

Stirling gives \(\omega_d^{1/d}\sim(2\pi e/d)^{1/2}\). The density of \(\Theta_1=u\) is \(k_d(1-u^2)^{(d-3)/2}\) on \((-1,1)\), with \(k_d^{1/d}\to1\). Consequently (5) implies
\[
 \limsup_{d\to\infty}\frac{1}{d}\log N_{d,a,p}
 \le \frac{\log(c_0/e)}{2q}
   +\sup_{-1<u<1}
     \left[\frac{1+a^2+2a u}{2q c_0}+\frac{q-1}{2q}\log(1-u^2)\right]. \tag{6}
\]
For the angular upper bound just factor the integrand as \(\exp((d-3)(H(u)+\tfrac12\log(1-u^2)))\exp(3H(u))\), with \(H(u)=(1+a^2+2a u)/(2c_0(q-1))\) bounded on \([-1,1]\). This avoids an endpoint uniformity assumption.

Choose \(v_q=v(a,q)\) from (1) and \(c_0=1+a^2+2av_q\). Existence and uniqueness follow since for \(a>0\) the left side of (1) decreases to zero as \(v\uparrow1\), and the right side increases strictly from zero; at \(a=0\) use \(v_q=0\). The strictly concave function of \(u\) in (6) has zero derivative at \(v_q\) by (1), so its maximum is there. Then the term \(1/(2q)\) from its first summand cancels the \(-1/(2q)\) in the Gaussian normalization. The upper bound becomes
\[
 \frac{1}{2q}\log\bigl[(1+a^2+2av_q)(1-v_q^2)^{q-1}\bigr].
\]
First take the dimensional limit with \(q<p\) fixed, then let \(q\uparrow p\); the unique root in (1) is continuous in the exponent. In particular there is no need for a bound on \(A_{p/q}\) uniform as \(q\uparrow p\).

## 2. Test one ball for the matching lower bound

For \(a>0\) let \(v=v(a,p)\), \(c\) as in (1), and choose
\[
 R_0=(a+v)/c,\qquad Z_0=1-aR_0=(1+av)/c,\qquad s_*=\sqrt{(1-v^2)/c}.
\]
The ball centered at \(Z_0 x\) of radius \(R_0 |x|\) is admissible at every \(x\ne0\). For \(x\) a unit vector, write a uniform point in that ball as \(Z_0x+R_0\rho\Theta\). At \(\rho=1,\Theta\cdot x=-v\), its squared radius is
\[
 Z_0^2+R_0^2-2vZ_0R_0
 =1-2(a+v)R_0+(1+a^2+2av)R_0^2
 =s_*^2. \tag{7}
\]
For any \(\varepsilon>0\), continuity gives a \(\delta>0\) such that
\(\rho>1-\delta,\ |\Theta\cdot x+v|<\delta\) implies the point lies in \(B(0,s_*+\varepsilon)\). The same is true for all \(|x|\le1\) by homogeneity, using the unit direction \(x/|x|\). Let
\[
 \lambda_d=\mathbb P(\rho>1-\delta,\ |\Theta_1+v|<\delta)>0.
\]
It follows that \(M_{d,a}\mathbf1_{B(0,s_*+\varepsilon)}\ge\lambda_d\) throughout the unit ball except possibly at its center (irrelevant). In the strict-level definition of weak norm, use levels increasing to \(\lambda_d\) from below. Thus
\[
 Q_{d,a,p}\ge \lambda_d (s_*+\varepsilon)^{-d/p}.
\]
The radial probability is \(1-(1-\delta)^d\) and independent of the angle. The angular probability has \(d\)-th-root liminf at least \(\sqrt{1-v^2}\): any fixed open interval about \(-v\) contains arbitrarily small subintervals with \(\inf(1-u^2)\) arbitrarily close to \(1-v^2\); use the sphere coordinate density on those subintervals. Taking the liminf, then \(\varepsilon\downarrow0\), yields
\[
 \liminf Q_{d,a,p}^{1/d}\ge
 \sqrt{1-v^2}\,s_*^{-1/p}
 =\bigl[c(1-v^2)^{p-1}\bigr]^{1/(2p)}. \tag{8}
\]
If \(a=0\), the lower bound 1 follows from centered small balls on the interior of the test ball. Finally \(Q_{d,a,p}\le W_{d,a,p}\le N_{d,a,p}\), so the two bounds give all of (2). When \(a=1\), (1) reduces to \(1-v=2(p-1)v\), giving (3); the upper calculation in particular shows exactly why the 1997 lower rate is sharp.