# Wave focusing refutes the general \(L^p\) substitute for Hörmander’s bounded-domain estimate

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

[Problem 61 in Vladimir Maz’ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*, IEOT 90:25 (2018), §7.7, p. 31](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=31) asks whether Hörmander’s estimate \(\|u\|_{L^2(\Omega)}\le C\|L(D)u\|_{L^2(\Omega)}\), for constant-coefficient \(L(D)\) and \(u\in C_c^\infty(\Omega)\) on a bounded domain, still holds with \(L^p\) in place of \(L^2\).

**Theorem.** For every odd spatial dimension \(d\ge5\), the constant-coefficient wave operator \(\square=\partial_t^2-\Delta_x\) fails this inequality on a fixed bounded ball in \(\mathbb R^{1+d}\) whenever \(p>2d/(d-3)\). In particular there is a counterexample for every prescribed \(p>2\) by choosing \(d\) sufficiently large; already \(d=5\) and \(p=6\) refute the question. The same holds for \(p=\infty\). The proof makes no claim for \(p<2\) or for the sharp fixed-dimensional range. It uses only the classical odd-dimensional spherical-means formula for the wave equation. A targeted search did not identify this exact bounded-domain counterexample in prior work; the phenomenon of wave focusing and the spherical-means bounds themselves are classical.

## Construction

Fix a real \(f\in C_c^\infty(B_1(0))\) with \(f(0)>0\) and let \(v(s,y)\) be the smooth free-wave solution with data \(v(0,y)=f(y)\), \(v_s(0,y)=0\). Choose a smooth scalar cutoff \(\chi(t)\) supported in \((-2,2)\), identically one for \(|t|\le1\). For \(0<\delta<1/4\), put
\[
w_\delta(t,x)=v(t/\delta,x/\delta),\qquad u_\delta(t,x)=\chi(t) w_\delta(t,x).
\]
Then \(w_\delta\) is the free wave with displacement \(f_\delta(x)=f(x/\delta)\) and zero velocity. Finite propagation puts the support of \(u_\delta\) in \(\{|t|\le2,\ |x|\le2+\delta\}\), contained in the fixed open ball of radius \(4\) in \(\mathbb R^{1+d}\). Smoothness and compact support are exact. By continuity of \(v\) and \(v(0,0)>0\), it is bounded below by a fixed positive constant on a sufficiently small spacetime cylinder centered at \((0,0)\). Its \(\delta\)-dilate yields
\[
\|u_\delta\|_p\gtrsim_{d,p,f}\delta^{(d+1)/p}.
\]

## Shell estimate for the forcing

On \(t>0\) write \(M(t,x)=\int_{\mathbb S^{d-1}} f_\delta(x+t\omega)\,d\bar\sigma(\omega)\), where \(d\bar\sigma\) is probability surface measure. If \(d=2\ell+1\), the classical odd-spatial-dimensional means formula at zero initial velocity is
\[
w_\delta(t,x)=c_d\,\partial_t(t^{-1}\partial_t)^{\ell-1}
                         [t^{d-2}M(t,x)].
\]
By evenness in time the following estimates apply equally at negative \(t\). At \(1\le t\le2\), all coefficients of this differential expression and its \(t\) derivative are bounded; the largest derivative orders of \(M\) are \(\ell\) and \(\ell+1\), respectively.

Each derivative integrand for \(\partial_t^j M\) has size at most \(C_j\delta^{-j}\) and vanishes unless \(|x+t\omega|\le\delta\). This last condition implies \(\big||x|-t\big|\le\delta\); when satisfied, \(|x|\ge 3/4\). Moreover
\[
t\left|\omega+x/|x|\right|
 \le |x+t\omega|+\big||x|-t\big|
 \le 2\delta.
\]
The directions therefore belong to a spherical cap of surface measure \(O_d(\delta^{d-1})\), uniformly at the cutoff times. Thus, on \(1\le |t|\le2\),
\[
|w_\delta|\lesssim\delta^{d-1-\ell}=\delta^{(d-1)/2},\qquad
|\partial_t w_\delta|\lesssim\delta^{d-2-\ell}=\delta^{(d-3)/2},
\]
and both are zero outside the spherical shell \(\big||x|-|t|\big|\le\delta\). This shell has \(d\)-dimensional volume \(O_d(\delta)\) at each such time.

Now \(\square u_\delta=\chi'' w_\delta+2\chi'\partial_t w_\delta\), supported on the cutoff-time regime used above. The amplitude and shell-volume bounds prove
\[
\|\square u_\delta\|_p\lesssim_{d,p,f,\chi}\delta^{(d-3)/2+1/p}.
\]
Consequently any uniform estimate would force \(\delta^{d/p-(d-3)/2}=O(1)\), contrary to \(p>2d/(d-3)\) as \(\delta\downarrow0\). For \(p=\infty\) the same calculation uses \(1/p=0\). Separate rescaling and translation put the example in any prescribed nonempty open domain in the same spacetime dimension, since one fixed scaled ball fits and the operator is homogeneous.
