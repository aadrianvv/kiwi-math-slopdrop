# Santaló's contained segments: global disks at short length and the exact local transition

*Research draft. Independently checked; no external peer review.*

For a planar convex body \(K\), let
\[
 M_\ell(K)=\int_0^{2\pi}|K\cap(K-\ell u_\theta)|\,d\theta,\qquad
                  u_\theta=(\cos\theta,\sin\theta).
\]
This is the invariant measure of oriented segments of length \(\ell\) contained in \(K\) (the placement measure is planar Lebesgue measure times angle measure). Normalize the prescribed perimeter to \(2\pi\), so the comparator is the unit disk \(B\).

**Theorem.** The disk is the unique global maximizer, up to translation, for all \(0\le \ell\le 10^{-4}\). Write
\[
 \ell_*=2\cos(\varepsilon_*/2)\approx 1.858125,\qquad
 (2\cos\varepsilon_*-1)\cot(\varepsilon_*/2)=3\varepsilon_*/2,
                       \qquad 3/4<\varepsilon_*<\pi/3.                 \tag{1}
\]
For \(0<\ell<\ell_*\) the disk is a strict local maximizer in the Hausdorff topology of all convex bodies of the prescribed perimeter, modulo translation. For \(\ell_*\le\ell<2\) it is a saddle, with larger values attained by arbitrarily close perimeter-preserving ellipses, even at equality in (1). Moreover, there is an interval immediately below \(\ell_*\) where the disk is a strict local maximizer but is not a global maximizer.

The exact ancient target is [Santaló, *Integral Geometry* (1967), §1.3, the author archive reprint p. 307](https://dugifonsespecials.udg.edu/bitstream/handle/10256.2/8234/SANTAL%C3%93%20047.pdf?isAllowed=y&sequence=1#page=5): fix the perimeter and maximize the measure of contained segments of a specified length. He notes the disk result at length zero only. The [1986 follow-up, §3](https://dugifonsespecials.udg.edu/bitstream/handle/10256.2/10182/SANTAL%C3%93%20205.pdf?isAllowed=y&sequence=1#page=4) gives chord formulas and inequalities integrated over lengths, not the fixed-length optimization. This short-length and sharp disk-local result is complementary to [the longest-segment tip theorem](santalo-contained-long-segments-sharp-tips.md) in the same project. None of these short/global and local assertions identifies the global optimizer at all lengths. The model fixes perimeter, not area, and uses the measure of **contained** segments, not the probability that a random line through a uniform interior point has a long chord.

## 1. Polar rectangle identity

Let \(K\) be star-shaped about the origin with radial function \(a(\theta)>0\). Put \(g_\ell(R)=|RB\cap(RB-\ell e_1)|\). For any nonnegative radial kernel \(k(r)\), let \(M_k(K)=\int_K\int_K k(|x-y|)\,dx\,dy\). For fixed \(\phi,\psi\), the radial integrand \(rs\,k(|r u_\phi-s u_\psi|)\) is symmetric in \(r,s\). Twice its integral over \([0,a(\phi)]\times[0,a(\psi)]\) is the sum of its integrals over \([0,a(\phi)]^2\) and \([0,a(\psi)]^2\), minus its integral with both radial variables between \(a(\phi)\) and \(a(\psi)\). Rotation invariance of the first integrals therefore gives
\[
 M_k(K)=\frac{1}{2\pi}\int_0^{2\pi} M_k(a(\phi) B)\,d\phi-\tfrac12 S_k(a),
 \quad
 S_k(a)=\iint d\phi\,d\psi
    \int_{\min(a(\phi),a(\psi))}^{\max(a(\phi),a(\psi))}
    \int_{\min(a(\phi),a(\psi))}^{\max(a(\phi),a(\psi))}
                rs\,k(|r u_\phi-s u_\psi|)\,dr\,ds\ \ge0.               \tag{2}
\]
This is the radial rectangle identity used for power kernels in [Figalli–Fusco–Maggi–Millot–Morini, Eq. (5.19)](https://arxiv.org/pdf/1403.0516#page=28).

For \(\ell>0\), use \(k_\eta(r)=\chi_\eta(r-\ell)/r\), where \(\chi_\eta\ge0\) is an approximate identity of mass one supported in \([-\eta,\eta]\), \(\eta<\ell/2\). Polar integration of \(y-x\) gives \(M_{k_\eta}(K)=\int \chi_\eta(r-\ell) M_r(K)\,dr\to M_\ell(K)\) by continuity of translations of the indicator in \(L^1\). This is also true of the disk term, by dominated convergence over the bounded radii. In particular
\[
 M_\ell(K)\le\int_0^{2\pi}g_\ell(a(\theta))\,d\theta .                 \tag{3}
\]
For \(R>\ell/2\) the elementary lens area and its radius derivatives are
\[
 g_\ell(R)=2R^2\arccos\frac{\ell}{2R}-\frac{\ell}{2}\sqrt{4R^2-\ell^2},
 \quad g_\ell'(R)=4R\arccos\frac{\ell}{2R},\quad
 g_\ell''(R)=4\left(\arccos\frac{\ell}{2R}
                   +\frac{\ell}{\sqrt{4R^2-\ell^2}}\right).            \tag{4}
\]

## 2. Global short-length disk

If \(0<\ell\le10^{-4}\) and \(M_\ell(K)\ge M_\ell(B)\), then \(|K|\ge g_\ell(1)\ge\pi-2\ell\), since \(M_\ell(K)\le2\pi |K|\) and the unit-disk lens area as a function of distance has derivative \(-\sqrt{4-\ell^2}\). Center \(K\) first at its Steiner point, so its support function \(h\) has constant term one and no degree-one harmonic. Denote its real Fourier coefficients by \(a_j,b_j\) on degrees \(j\ge2\). The planar support-function perimeter and area formulas give
\[
 \pi-|K|=\frac{\pi}{2}\sum_{j\ge2}(j^2-1)(a_j^2+b_j^2),\qquad
 \eta_0:=\|h-1\|_\infty\le
 \sqrt{\frac{3(\pi-|K|)}{2\pi}}<\frac1{100}
\]
by Cauchy–Schwarz and \(\sum_{j\ge2}(j^2-1)^{-1}=3/4\). The same formulas hold for nonsmooth convex bodies, by smoothing the support function, or by the \(H^1\) area formula.

Now translate to the centroid. Before this translation the radius was between \(1-\eta_0\) and \(1+\eta_0\); the polar centroid identity gives centroid shift at most
\(2\eta_0(1+\eta_0+\eta_0^2/3)/(1-\eta_0)^2<3\eta_0\).
Thus the new radial function is \(1+f\) with \(\|f\|_\infty<1/20\). Also \(|f'|\le1/2\) almost everywhere: the supporting normal \(n\) at \((1+f(u))u\) has \(n\cdot u\ge19/21\), so the tangential component of \(n\) is at most \(3/7\). The convex gauge has subgradients \(n/h_K(n)\) there in ray coordinates, with \(h_K(n)\ge19/20\). Passage from the gauge to its reciprocal along the sphere bounds \(|f'|\) by \((21/20)^2(20/19)(3/7)<1/2\).

Since the perimeter is \(\int\sqrt{(1+f)^2+f'^2}=2\pi\), writing \(E=\int f'^2\) gives
\[
 -\int f=\int\frac{f'^2}{\sqrt{(1+f)^2+f'^2}+1+f}
                   \ge \tfrac49 E .
\]
The denominator is between \(19/10\) and \(9/4\). Thus the constant Fourier component satisfies \(\|f_0\|_2^2\le |\int f|/20\le E/38\). The centroid equation \(\int (1+f)^3 u_\theta\,d\theta=0\) gives
\(\|f_1\|_2^2\le \pi^{-1}(1+1/60)^2\|f\|_2^4\le \|f\|_2^2/100\).
Higher modes have squared norm at most \(E/4\); consequently \(\|f\|_2^2\le 3E/10\). By (4), \(g_\ell'(1)>4\) and \(g_\ell''(R)\le7\) for the radial range here. Taylor expansion in (3) yields
\[
 M_\ell(K)-M_\ell(B)\le
             g_\ell'(1)\int f+\tfrac72\int f^2
             \le(-16/9+21/20)E.
\]
If \(E=0\), the radius is constant and the perimeter makes it one; otherwise this contradicts competition with the disk. At \(\ell=0\) use the ordinary isoperimetric inequality.

## 3. Uniform second variation at any fixed length below the disk diameter

Fix \(0<\ell<2\), put \(\alpha=2\arcsin(\ell/2)\in(0,\pi)\) and \(\beta=(\pi-\alpha)/2\). At \(a=1+f\) with \(\delta=\|f\|_\infty+\operatorname{Lip}(f)\) small, the shell term in (2) satisfies
\[
 \lim_{\eta\downarrow0}S_{k_\eta}(1+f)
   =\frac{1}{\sin\alpha}\sum_{\pm}\int_0^{2\pi}
         (f(\phi)-f(\phi\pm\alpha))^2\,d\phi
       +O_\ell(\delta\|f\|_2^2).                                    \tag{5}
\]
Here is a direct uniform proof, which avoids differentiating any singular radial potential. Use \(\psi=\phi+\theta\); in each of the two radial intervals put \(r=1+f(\phi)+t(f(\psi)-f(\phi))\), \(s=1+f(\phi)+t'(f(\psi)-f(\phi))\), with \(t,t'\in[0,1]\). The squared radial Jacobian is \((f(\psi)-f(\phi))^2\), regardless of the interval ordering. With \(t,t',\phi\) fixed, \(H(\theta)=|r u_\phi-s u_{\phi+\theta}|\) is close to \(2|\sin(\theta/2)|\). The region \(|H-\ell|\le\eta\) is inside two fixed small intervals about \(\pm\alpha\), on each of which \(H\) is monotone and bi-Lipschitz with constants depending on \(\ell\): \(r',s'=O(\delta)\) a.e. and \(H H'=rs\sin\theta+O_\ell(\delta)\). Under \(\theta\mapsto H\), the radial weight \(rs/(H|H'|)\) is \(1/\sin\alpha+O_\ell(\delta+\eta)\) on these windows. Also
\[
 |\theta\mp\alpha|\le C_\ell\big(|f(\phi)|+|f(\phi\pm\alpha)|+\eta\big)
\]
there, by evaluating \(H\) at \(\pm\alpha\) and using the lower bi-Lipschitz estimate. The Lipschitz bound on \(f\) then lets us replace the squared difference at \(\phi+\theta\) by that at \(\phi\pm\alpha\), with integrated error \(O_\ell(\delta\|f\|_2^2)+o_{\eta\downarrow0}(1)\). Integration over the two approximate-identity windows and over \(t,t'\) proves (5), even for Lipschitz \(f\); existence of the limit also follows from (2) and the convergence of its first term.

The perimeter constraint gives \(\int f=-\frac12\int f'^2+O(\delta\int f'^2)\). Expanding the first term of (2) using (4) and using (5) gives the diagonal expansion
\[
 \begin{split}
 M_\ell(K)-M_\ell(B)
   &=2\sum_{j\ge0} W_j(\alpha)\|f_j\|_2^2
                       +O_\ell(\delta\|f\|_{H^1}^2),\\
 W_j(\alpha)&=-(j^2-1)\beta+
                 \frac{\cos(j\alpha)-\cos\alpha}{\sin\alpha}.
 \end{split}                                                         \tag{6}
\]
Indeed, (5) contributes \(4(1-\cos(j\alpha))/\sin\alpha\) to the shell eigenvalue, while \(g_\ell'(1)=4\beta,\ g_\ell''(1)=4(\beta+\tan(\alpha/2))\). In (6) \(W_1=0\) as required by translation invariance.

Write \(\varepsilon=\pi-\alpha\). For \(j=2\),
\[
 W_2=(2\cos\varepsilon-1)\cot(\varepsilon/2)-3\varepsilon/2 .
\]
It is strictly decreasing from \(+\infty\) to a negative value on \((0,\pi/3]\), and negative for \(\varepsilon\ge\pi/3\), so its sole root is (1). It is positive at \(3/4\): equivalently
\(\cos(3/2)+\cos(3/4)>(9/8)\sin(3/4)\), as follows, for example, by the alternating Taylor bounds through cosine order six and sine order five. If \(\varepsilon\ge\varepsilon_*\), then
\[
 \frac{\tan(\alpha/2)}{\beta}
 =\frac{2\cot(\varepsilon/2)}{\varepsilon}\le \frac4{\varepsilon^2}
                   <\frac{64}{9}<8 .
\]
Thus \(W_j(\alpha)\le-\beta(j^2-1-64/9)\) for \(j\ge3\), using \(\cos(j\alpha)\le1\). At \(\ell<\ell_*\) the second mode is strictly negative as well. After centering at the centroid, the lower modes can be absorbed in the remainder: the perimeter yields \(\|f_0\|_2^2=O(\delta\int f'^2)\), and the centroid gives \(\|f_1\|_2^2=O(\delta^2\|f\|_2^2)\). Hence the negative quadratic form coercively dominates \(-c_\ell\|f\|_{H^1}^2\), for small enough \(\delta\), unless \(f=0\). For a convex body Hausdorff-near the unit disk the centroid-centered radial norm \(\delta\) is indeed small by the same support-normal/gauge argument as §2 (a concentric support sandwich of half-width \(e\) gives tangential gauge derivatives \(O(\sqrt e)\)); centroids converge by convergence of the bounded-domain moment integrals. This proves strict local maximality without any smoothness assumption. For \(\ell>\ell_*\) but \(\ell<2\), smooth degree-two perturbations with fixed perimeter increase the value. At every such \(\ell\), and also at equality, sufficiently high smooth modes decrease it: \(W_j\sim-\beta j^2\), and a sufficiently small fixed-mode radial perturbation, scaled to fix perimeter, stays strictly convex.

## 4. The zero quadratic mode at the exact transition

Use the ellipses \(K_t=(Z_0(t))^{-1}\operatorname{diag}(e^t,e^{-t})B\), where
\[
 Z(t,\theta)=\sqrt{\cosh(2t)-\cos(2\theta)\sinh(2t)},\qquad
 Z_0(t)=\mathbb E_\theta Z(t,\theta).
\]
The perimeter of \(\operatorname{diag}(e^t,e^{-t})B\) is \(2\pi Z_0(t)\) by its ellipse parametrization, so the perimeter is exact. If \(G(x)=g_x(1)\) denotes the lens area as a function of distance, affine change of variables gives
\[
 \frac{M_\ell(K_t)}{2\pi}=Z_0^{-2}\,\mathbb E_\theta G(\ell Z_0 Z).
\]
All Taylor expansions here are uniform in angle for fixed \(0<\ell<2\). Put \(\Delta=Z_0 Z-1\). Expanding the square root and using \(\mathbb E_\theta\cos^2(2\theta)=1/2,\ \mathbb E_\theta\cos^4(2\theta)=3/8\) gives the following coefficients (odd averaged powers of \(t\) vanish by symmetry):
\[
\begin{array}{c|rr}
 & [t^2]&[t^4]\\ \hline
 Z_0 & 3/4 & 1/64\\
 Z_0^{-2} &-3/2&53/32\\
 \mathbb E\Delta &3/2&19/32\\
 \mathbb E\Delta^2 &1/2&295/96\\
 \mathbb E\Delta^3 &0&33/16\\
 \mathbb E\Delta^4 &0&3/8
\end{array}
\]
The quadratic coefficient is \(-\frac32(G-\ell G')+\frac14\ell^2G''=W_2\), as also follows from (6). The fourth-order coefficient is
\[
 \tfrac{53}{32}(G-\ell G')+\tfrac{223}{192}\ell^2G''
      +\tfrac{11}{32}\ell^3G'''+\tfrac{1}{64}\ell^4G^{(4)} .
\]
At the transition \(G-\ell G'=\ell^2G''/6\), so this is
\(\frac{23}{16}\ell^2G''+\frac{11}{32}\ell^3G'''+\frac1{64}\ell^4G^{(4)}>0\) because
\(G''=\ell/\sqrt{4-\ell^2},\ G'''=4/(4-\ell^2)^{3/2},\
G^{(4)}=12\ell/(4-\ell^2)^{5/2}\).
Thus arbitrarily small ellipsoidal deformations strictly increase the objective at exactly \(\ell_*\). At \(\ell>\ell_*\) they already do so to second order. Fixing one of the strictly better ellipses at \(\ell_*\), continuity of \(M_\ell\) in \(\ell\) shows that the same ellipse beats the disk throughout a left neighborhood of \(\ell_*\), despite the disk's strict local maximality there. All lengths in the theorem scale by \(P/(2\pi)\) at a general prescribed perimeter \(P\).

