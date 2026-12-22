# A logarithmic gain in the random-point volume lower bound

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed. This is a companion to the [square-root-exponent random-point-oracle proof](eldan-random-point-volume-square-root-exponent.md), using the same Poisson mixture transfer. The oracle, source attribution and centrally symmetric scope are unchanged. There are absolute constants \(c_*,c_0,c_2>0\) such that for all large \(n\) and all \(1\le A\le c_*\sqrt n\), put
\[
 J=\log(e+\sqrt n/A),\qquad S=\sqrt{nJ}.
\]
With at most \(\lfloor e^{c_0 S}\rfloor\) exact iid uniform samples from an unknown convex body, every estimator fails on some origin-symmetric body to estimate its volume within multiplicative factor \(e^{A/4}\) with success greater than \(1/2+e^{-c_2 S}\). Equivalently its worst-case success at this accuracy is at most that quantity. In particular the factor-two lower bound is \(\exp(\Omega(\sqrt{n\log n}))\); the same sample exponent still works at a factor \(\exp(n^{1/4}/4)\). At an approximation factor \(\exp(c\sqrt n)\) this recovers the preceding bound. No matching upper bound or optimality is asserted. The gain comes from making the offset small relative to the *profile*, not the requested difference of the Poisson void exponents.

## 1. A multiplicative shell calibration supports a small additive offset

Use normalized spherical cap mass \(\Psi(t)=\sigma\{u:u_1>t\}\) as in the previous manuscript. Set
\[
 \delta=\sqrt{S/n},\qquad w=\gamma S/n,\qquad g_*=\Psi(\delta),
 \qquad B_0=\alpha S ,
\tag{1}
\]
where \(\gamma>0\) is an absolute small constant and \(0<\alpha<\gamma/16\) is fixed. Thus \(n\delta^2=S\), \(nw=\gamma S\) and \(n\delta^2w=\gamma J\). At shell parameter \(U=(1-r)/w\in[0,1]\), prescribe base threshold and a family of one-sided cap profiles
\[
 s_0(U)=\delta+\delta w(12U-2U^2),\qquad
 g_a(U)=\Psi(s_0(U))+\frac{a g_*}{B_0}, \quad 0\le a\le A .
\tag{2}
\]
We show that the exact inverses \(s_a(U)=\Psi^{-1}(g_a(U))\) still give convex deletion meridians.

Write \(f(t)=-\Psi'(t)>0\) and \(L(t)=(\log f)'(t)=-(n-3)t/(1-t^2)\). Uniformly for \(t\in[\delta/2,2\delta]\), one has
\[
 c\,f(t)/(n\delta)\le\Psi(t)\le C\,f(t)/(n\delta),\qquad
 |L(t)|\le Cn\delta,\quad |L'(t)|\le Cn .
\tag{3}
\]
For the upper tail bound integrate the decreasing density using \((\log f)'(v)\le-c n\delta\) for \(v\ge t\); for the lower integrate just from \(t\) to \(t+1/(n\delta)\), where its log derivative changes that density by at most an absolute factor. It follows that
\[
 \inf_U\frac{\Psi(s_0(U))}{g_*}\ge c e^{-C\gamma J}.
\tag{4}
\]
Indeed \(s_0-\delta\le10\delta w\), so \(\log f(s_0)-\log f(\delta)\ge-C n\delta^2 w\), and (3) compares both tails to their densities.

To quantify the perturbation put
\[
 \varepsilon=\sup_{a,U}\frac{a g_*}{B_0\Psi(s_0(U))}
 \le \frac{C}{\alpha}\frac{(e+k)^{C\gamma}}{k\sqrt{\log(e+k)}},
 \qquad k=\sqrt n/A .
\tag{5}
\]
Choose \(\gamma\) such that \(C\gamma<1/4\), then choose \(c_*\le\alpha\) sufficiently small that the right side and its product by \(\gamma J\) are as small as desired for all \(k\ge1/c_*\). This is uniform: \(k^{-3/4}\sqrt{\log(e+k)}\to0\). Unlike the preceding square-root construction, \(\gamma J\) need not be bounded.

For the inverse in (2), the required shift satisfies
\[
 0\le s_0-s_a\le\frac{a g_*}{B_0 f(s_0)}
                 \le C\varepsilon/(n\delta).
\tag{6}
\]
To see existence as well as the inequality, the candidate shift on the right is much smaller than \(\delta/2\) since \(n\delta^2=S\to\infty\); the integral of \(f\) over the resulting interval below \(s_0\) is at least its length times \(f(s_0)\). Thus the inverse lies in \([\delta/2,2\delta]\). Let \(R=f(s_0)/f(s_a)\). From (3), (6) one has \(R=1+O(\varepsilon)\), \(0<R\le1\), and
\[
 s_a'=R s_0',\qquad
 s_a''=R s_0''+
   [R L(s_0)-R^2 L(s_a)] (s_0')^2.
\tag{7}
\]
The bracket has magnitude at most \(C\varepsilon\,n\delta\): the term from \(R-1\) uses \(|L|\le C n\delta\), while the difference \(L(s_0)-L(s_a)\) is \(O(\varepsilon/\delta)\), smaller by \(n\delta^2\ge1\). Consequently the additive error in (7) is at most \(C\varepsilon \gamma J\,\delta w\). With the choices after (5), \(s_a'\) lies between \(7\delta w\) and \(13\delta w\), and \(s_a''\) between \(-5\delta w\) and \(-3\delta w\), uniformly in \(U\) and \(a\).

Set \(x=(1-wU)s_a\), \(y=(1-wU)\sqrt{1-s_a^2}\). Exactly as in the preceding proof, \(x'\asymp\delta w>0\), \(x''\le-\delta w\), \(y'\asymp-w<0\), and \(|y''|\le C\delta^2 w\). Thus \(y''x'-y'x''<0\). Continue the meridian \(y=F_a(x)\) affinely with its tangent slopes off the two endpoints; these slopes are between \(-C/\delta\) and \(-c/\delta\). Its left endpoint is at \(x=s_a(0)\ge0.99\delta\) for large \(n\) by (6), with height \(1-O(\delta^2)\). The left extension is at least one on \(0\le x\le\delta/2\), and the right extension is negative at \(x\ge C\delta\). Then the symmetric cut \(\{|y|\le F_a(|x|)\}\cap B_2^n\) is convex, contains \((\delta/2)B_2^n\), and on the shell carries exactly the two deletion caps of one-sided mass \(g_a(U)\). Indeed the circular upper meridian has derivative \(O(\delta)\) on the entire possible crossing region, whereas \(F_a\) has slope at most \(-c/\delta\). This proves uniqueness of the boundary crossing at the prescribed point. At smaller radii the deleted angular set is contained in the two caps of threshold \(s_a(0)\ge0.99\delta\), by convexity and the presence of the origin.

## 2. Fixed-sample comparison at the improved exponent

Use the same symmetric cuts with a uniform axis and the *common* Poisson intensity \(\Lambda=B_0/(2g_*)\) for every \(a\). The maximum expected deletion intensity at any point is at most \(B_0+a\le2\alpha S\), because \(a\le c_*\sqrt n\le\alpha S\). From (2), on the entire shell the one-point inclusion probabilities satisfy \(p_a(z)=e^{-a}p_0(z)\) exactly.

For points whose angle has absolute cosine at most \(1/2\), the two deletion-axis sets have intersection contained in at most four caps of threshold \(2(0.99)\delta/\sqrt3>\delta\). Formula (3) bounds the ratio of such a cap to \(g_*\) by \(\exp(-c n\delta^2)=\exp(-cS)\). Thus the joint deletion intensity is itself at most \(e^{-c'S}\), absorbing the prefactor \(O(B_0)\). For two independent radial directions from the ambient ball or a normalized one-point mean law \(Q_a\), the bad-angle probability is at most \(C e^{-cn}\). The inner ball has ambient mass at most \(\exp(-nw)=\exp(-\gamma S)\); since mean retained volume fraction \(Z_a\ge\exp(-2\alpha S)\), its normalized one-point mass is at most \(\exp[-(\gamma-2\alpha) S]\).

These are precisely the estimates of §§2–3 of the preceding proof with \(\sqrt n\) replaced by \(S=o(n)\). To make the transfer explicit, the relative variance of the retained volume fraction is the expectation under \(Q_a^{\otimes2}\) of \(e^{\Lambda\sigma(D_z\cap D_{z'})}-1\), at most \(O(e^{-cS})+C e^{2\alpha S-cn}\). Hence the relative volume error is at most \(e^{-c'S}\) with exceptional probability \(e^{-c'S}\). In the actual experiment with a fixed good body, a given observed pair has bad-angle probability at most \(C e^{4\alpha S-cn}\) by its density \(V^{-2}\) relative to the ambient pair law. For a good \(N\)-list, the Poisson joint likelihood relative to the product one-point likelihood is at most \(\exp(N^2 e^{-c'S})\). Restricting the actual mixture to good bodies and lists therefore gives an upper density bound by \((1-e^{-c'S})^{-N}\exp(N^2e^{-c'S})\,Q_a^{\otimes N}\), discarding only \(e^{-c'S}+CN^2e^{4\alpha S-cn}\) mass. For \(N\le e^{c_0S}\), both errors are exponentially small in \(S\). On the shell the conditional laws \(Q_a\) coincide and the mean volume ratios satisfy \(Z_0/Z_a=e^a(1+O(e^{-(\gamma-2\alpha)S}))\). Their product laws, then their actual fixed-sample mixtures, have total variation distance \(O(e^{-cS})\). Compare \(a=0\) and \(a=A\); high-probability volumes differ by \(e^A(1+O(e^{-cS}))\), and the successful factor-\(e^{A/4}\) output intervals are disjoint for all \(A\ge1\). The randomized estimator consequence is then exactly the same as before. This proves the stated tradeoff, with all constants independent of both \(n\) and \(A\).

*Independently checked companion. This supersedes the earlier lower scale at fixed accuracy but is not a separate named problem or an optimality assertion.*
