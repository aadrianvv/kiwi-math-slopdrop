# The sharp angular threshold in every power-weighted Bergman space

## 1. Statement and scope

For \(\alpha>-1,\ p>0,\ 0<\epsilon<\pi\), put \(dA_\alpha(z)=(1-|z|^2)^\alpha dA(z)\), \(M(f)=\int_{\mathbb D}|f|^p\,dA_\alpha\), and \(S_\epsilon(f)=\int_{f^{-1}(\Sigma_\epsilon)}|f|^p\,dA_\alpha\), where \(\Sigma_\epsilon=\{w\ne0:|\arg w|<\epsilon\}\). There is a positive uniform constant \(c=c(\alpha,p,\epsilon)\) such that
\[
 S_\epsilon(f)\ge c M(f)
 \quad\text{for every holomorphic \(f\) on \(\mathbb D\) with \(f(0)=0\) and \(M(f)<\infty\)}
 \tag{1}
\]
**if and only if**
\[
 \boxed{\quad 2p(1-\epsilon/\pi)<2+\alpha.\quad} \tag{2}
\]
In the positive regime, \(M(f)\le C(|f(0)|^p+S_\epsilon(f))\) holds without the zero normalization. In the negative regime including equality, (1) fails even among bounded univalent functions. Consequently the estimate holds for *every* positive sector angle exactly when \(\alpha\ge 2p-2\) (within the standing condition \(\alpha>-1\)).

The unweighted \(p=1\) case is the [Ortel–Smith conjecture proved in the companion note](ortel-smith-bergman-angular-mass.md). The weighted question is explicit in [Pérez-González–Ramos Fernández, J. Austral. Math. Soc. 86 (2009), printed p. 234](https://doi.org/10.1017/S1446788708000517): for \(p\ge1\) they recall their positive univalent range \(\alpha>2p-1\), the failure for some angle when \(\alpha<2p-2\), and ask about the intervening range and removal of univalence. The older [Marshall–Smith 1999, Example 4.3](https://ems.press/content/serial-article-files/37950#page=23) and [Ramos Fernández–Pérez-González 2004, Theorem 1.2 and §4](https://www.academia.edu/130110535/The_Angular_Distribution_of_Mass_by_Weighted_Bergman_Functions) already show failure at fixed smaller angles when, respectively, \(\alpha=0,\ p>1\) and \(p=1,\ -1<\alpha<0\), using related sector maps. The new claims are the complete positive range without univalence and the exact fixed-angle threshold including equality. No result for a general Bergman–Orlicz gauge is claimed.

## 2. Positive range

Assume (2), and choose
\[
 \max\{1,\,2p(1-\epsilon/\pi)\}<q<2+\alpha,\qquad t=p/q .
\]
If holomorphic \(F\) omits \(\Sigma_\epsilon\) and is not identically zero on a connected domain, it has no zeros there by open mapping (or is a nonzero constant). Its principal power then gives the positive harmonic function
\[
 u=\operatorname{Re}((-F)^t), \qquad
 \cos(t(\pi-\epsilon)) |F|^t\le u\le |F|^t,
\]
where the cosine is strictly positive by the choice of \(q\). In the exact geometry of §2 of the companion note, use \(Q_K=(1/(2K),4)\times(-5/2,5/2)\), \(B_K=[1/K,2/K]\times[-1/2,1/2]\), \(P=[1,2]\times[-1/2,1/2]\). At height \(x_0=3/(2K)\), let \(u_i\) be the values at the centers of the \(K\) horizontal cells in \(B_K\). The Harnack disks there show \(u\asymp u_i\) on each bottom cell, and harmonic measure in \((x_0,3)\times(-2,2)\) gives \(u(w)\gtrsim K^{-1}\sum_i u_i\) for all \(w\in P\), with uniform geometric constants. Hence, with all integrals in this paragraph weighted by \(x^\alpha\),
\[
 \int_{B_K}x^\alpha |F|^p\le C K^{-(2+\alpha)}\sum_i u_i^q,
 \qquad
 \int_P x^\alpha |F|^p \ge c K^{-q}\Big(\sum_i u_i\Big)^q
                       \ge c K^{-q}\sum_i u_i^q .
\]
The bottom weight is comparable to \(K^{-\alpha}\), even for negative \(\alpha\), and the top weight is comparable to one. Thus an exact sector omission amplifies bottom mass by \(bK^{2+\alpha-q}\) in the top box, with \(b>0\) independent of \(K\).

For fixed \(K,L\), the analog of (4) in the companion follows with mass \(x^\alpha |F|^p\): if the enlarged mass is at most \(L\) times bottom mass and the enlarged sector mass is at most \(\eta\) times bottom mass, the same amplification with coefficient \(b/2\) holds for some \(\eta>0\). To see this, normalize the bottom to one by multiplication with the inverse \(p\)-th root of its mass. The weight is bounded above and below on compact subsets of \(Q_K\). The submean inequality for \(|F|^p\), valid also for \(0<p<1\), supplies a normal family. A limit with sector mass tending to zero omits the open sector, whereas the masses on \(P,B_K\) converge; the exact estimate precludes failure of the half-amplification.

Use the very same dyadic cylinder partition and covers from §3 of the companion. On \(0<x<4a\le1\), the disk measure pulls back to \((1-e^{-2x})^\alpha e^{-2x}dx\,dy\asymp_\alpha x^\alpha dx\,dy\). All three local box masses scale by the common factor \(h_n^{2+\alpha}\) under \(w\mapsto h_nw+iy_I\). Thus each physical bottom mass is bounded by its enlarged mass divided by \(L\), plus its enlarged sector mass divided by \(\eta\), plus \(2b^{-1}K^{-(2+\alpha-q)}\) times its top mass. The enlarged overlap is \(D_K\le6(2+\lceil\log_2(8K)\rceil)\), and top and bottom boxes partition their respective strips. Taking first \(K\) large, then \(L\) large relative to \(D_K\), yields
\[
 \int_{|z|>e^{-2a/K}} |f|^p\,dA_\alpha
 \ \le\ \tfrac12 M(f)+C S_\epsilon(f).
\]
The zero-normalization argument is also unchanged: if \(M(f_j)=1\), \(|f_j(0)|^p\to0\) and \(S_\epsilon(f_j)\to0\), normality follows from the submean inequality and the positive lower bound of the disk weight on every compact disk. The limiting holomorphic function omits the sector and has a zero at the origin, hence is zero. This contradicts a fixed positive fraction of the mass in the compact disk \(|z|\le e^{-2a/K}\). This proves the positive claims.

## 3. Sharp failure, including the critical angle

Assume \(2p(1-\epsilon/\pi)\ge2+\alpha\). Set \(s=(2+\alpha)/p\), so \(0<s\le2(1-\epsilon/\pi)<2\), and take
\[
 f_r(z)=-\frac{z}{(1-rz)^s},\qquad \tfrac12<r<1,
\]
with the principal power. These are bounded holomorphic functions with \(f_r(0)=0\), and are univalent by the elementary starlikeness criterion: \(\operatorname{Re}(z f'_r(z)/f_r(z))=\operatorname{Re}(1+srz/(1-rz))>1-s/2>0\) off zero.

Write \(a_r=1-r\), and near \(z=1\) use \(z=e^{-(x+iy)}\), \(|y|\) small. Uniformly for \(r\ge1/2\) in a fixed small cylindrical box,
\[
 |1-r z|\asymp a_r+x+|y|,\qquad
 dA_\alpha(z)\asymp_\alpha x^\alpha dx\,dy,\qquad |z|\asymp1.
 \tag{3}
\]
The first comparison follows from \(1-r e^{-x}\cos y\ge c(a_r+x)\), \(r e^{-x}|\sin y|\ge c|y|\), and the triangle inequality. On \(a_r<x<\delta_0,\ |y|<x\), (3) gives \(M(f_r)\ge c\log(\delta_0/a_r)\), since \(sp=2+\alpha\). For every fixed small \(\delta>0\), the mass outside \(0<x<\delta,\ |y|<\delta\) is bounded uniformly as \(r\uparrow1\), with a constant depending on \(\delta\): this region stays a positive distance from \(1\), and the weight is integrable.

On the small box, the circular distance from the argument of \(-(1-rz)^{-s}\) to zero is exactly
\[
 \pi-s|\arg(1-rz)|
   \ \ge\ \epsilon+s\big(\tfrac\pi2-|\arg(1-rz)|\big)
\]
by the assumed angular inequality. Multiplication by \(z\) changes the argument by at most \(|y|\). Consequently \(f_r(z)\in\Sigma_\epsilon\) on the small box forces \(\pi/2-|\arg(1-rz)|<\delta/s\). With \(\delta\) sufficiently small, \(\operatorname{Re}(1-rz)/|\operatorname{Im}(1-rz)|\le C_s\delta\); the two elementary bounds from (3) and \(|\operatorname{Im}(1-rz)|\le |y|\) give
\[
 a_r+x\le C_s\delta |y|.
\]
Thus the sector mass in the small box, by (3) and \(\alpha>-1\), is bounded above by
\[
 C\int_{a_r/(C_s\delta)}^\delta
    y^{-(2+\alpha)}
       \left(\int_0^{C_s\delta y}x^\alpha\,dx\right)dy
 \ \le\ C'\delta^{1+\alpha}\log(1/a_r)
\]
for all sufficiently small \(a_r\) with \(\delta\) fixed; the empty integral is zero, and the two signs of \(y\) are included in the constant. The constants \(C,C'\) can be fixed uniformly for all small \(\delta\). Divide by the logarithmic lower bound for \(M(f_r)\), let \(r\uparrow1\), then let \(\delta\downarrow0\), to conclude \(S_\epsilon(f_r)/M(f_r)\to0\). This gives failure at the endpoint as well as below it.