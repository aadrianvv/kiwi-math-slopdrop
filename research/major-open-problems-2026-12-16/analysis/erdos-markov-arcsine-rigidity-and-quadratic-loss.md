# Arcsine rigidity for near-extremizers of Markov's inequality

A companion to [A uniform strict Markov factor from a fixed central zero-free disk](erdos-markov-central-zero-free-disk.md). Use \(I=[-1,1]\), let \(p_n\ne0\) be a complex polynomial of degree at most \(n\), and count zeros with multiplicity.

1. If \(\|p_n'\|_I/(n^2\|p_n\|_I)\to1\), then \(n^{-1}\sum_{p_n(z)=0}\delta_z\) converges weakly on \(\mathbb C\) to the arcsine probability \(\omega(dx)=\mathbf1_{(-1,1)}dx/(\pi\sqrt{1-x^2})\). In particular, for any fixed \(0<r<1\) and \(\epsilon>0\), having at most \((2\arcsin(r)/\pi-\epsilon)n\) zeros in \(|z|<r\) forces an eventual uniform bound \(c(r,\epsilon)n^2\), \(c(r,\epsilon)<1\), for the derivative factor. The same holds for avoidance of any prescribed weak neighborhood of \(\omega\). This is a necessity statement, not a sufficiency criterion for near equality.
2. In the fixed zero-free disk theorem one can take \(c(r)=1-c\min\{r,1/2\}^2\) with a universal \(c>0\), with \(n_0(r)\) still allowed to depend on \(r\). No matching upper bound on the deficit as \(r\downarrow0\) is asserted.

The classical related literature uses different near-extremal hypotheses: [Blatt–Saff–Simkani (1988)](https://doi.org/10.1112/jlms/s2-38.2.307) on best approximants, [Mhaskar–Saff (1991)](https://doi.org/10.1016/0021-9045(91)90093-P) on \(n\)-th root extremality of weighted norms, [Stahl–Totik (1992)](https://www.cambridge.org/core/books/general-orthogonal-polynomials/DEDE421EBB167366382A0FF450478D63) on regular \(n\)-th root orthogonal polynomial asymptotics, and [Saff–Stylianopoulos (2015), (1.2)](https://arxiv.org/pdf/1409.0726#page=2) on \(\limsup\|P_n\|_E^{1/n}\le\operatorname{cap}(E)\) for monic \(P_n\). In particular the latter monic condition does not follow from near equality in Markov: the degree-\(n\) polynomial \(T_{n-1}+e^{-n^2}T_n\) is derivative-near-extremal on \(I\) but its monic normalization's \(n\)-th root norm tends to infinity. Targeted searches combining near equality in the derivative Markov inequality and zero counting did not locate the derivative criterion above; the arcsine limit for Chebyshev itself is, of course, classical.

## 1. The deficit controls both edge type and the bulk log potential

Normalize \(\|p\|_I=1\), and set
\[
z(w)=\tfrac12(w+w^{-1}),\quad Q(w)=w^n p(z(w)),\quad
u=n^{-1}\log |p|,\quad V(w)=-n^{-1}\log|Q(w)|.
\]
Here \(Q\) is a polynomial with \(\|Q\|_{\partial\mathbb D}=1\), and on \(0<|w|<1\) we have \(V(w)=g(z(w))-u(z(w))\ge0\), with \(g(z(w))=-\log|w|\). Denote normalized circle measure by \(dm\), usual area by \(dA\), disk Green's function by \(G(w,a)=\log|(1-\bar a w)/(w-a)|\), and put \(b=-\log|Q|/n\) on the circle. Then
\[
 V(w)=\int_{\partial\mathbb D}\frac{1-|w|^2}{|\eta-w|^2}b(\eta)\,dm(\eta)
       +\frac1n\sum_{\substack{Q(a)=0\\ |a|<1}}G(w,a).
\tag{1}
\]
To see this, divide out the finite Blaschke factors of the interior zeros so that the remaining logarithm is harmonic in the disk, with boundary values unchanged. Poisson representation for that finite product of linear factors includes zeros on the unit circle: approximate each such root \(a\) from outside by \(ta,\ t\downarrow1\). On the circle, \(|\eta-ta|^2=(t-1)^2+t|\eta-a|^2\) gives \(L^1(dm)\) domination of the negative logarithm; the positive part is bounded. Thus the Poisson limit and representation follow without a boundary regularity gap.

The two kernels in (1) have the pointwise lower bounds
\[
 P_w(\eta)\ge (1-|w|^2)/4,\qquad
 G(w,a)\ge (1-|w|^2)(1-|a|^2)/16.
\]
For the latter use \(G=\frac12\log(1+(1-|w|^2)(1-|a|^2)/|w-a|^2)\), \(|w-a|\le2\), and \(\log(1+s)\ge s/2\) for \(0\le s\le1\). Their total area integrals are \(\pi\) for \(P_w(\eta)\) and \((\pi/2)(1-|a|^2)\) for \(G(w,a)\). The latter follows by averaging \(\log|w-a|\) on \(|w|=s\), giving \(\log\max\{s,|a|\}\) by Jensen, and the numerator logarithm averages to zero. Consequently
\[
 J=\frac1\pi\int_{\mathbb D} V\,dA
   =\int b\,dm+\frac1{2n}\sum_{|a|<1}(1-|a|^2),
 \qquad V(w)\ge (1-|w|^2)J/8 .
\tag{2}
\]

For \(|w|\ge1/2\) one has \(-\log|w|\le2(1-|w|^2)\). Thus a sequence with \(J_n\ge \eta>0\) has \(u_n\le(1-\min\{\eta/16,1/2\})g\) in the same fixed neighborhood of \(I\); it follows from the endpoint scaling and complex Bernstein argument in §3 of the companion that its normalized derivative limsup is strictly less than one. Near-extremality therefore forces \(J_n\to0\).

For any finite \(R\), if \(|z(w)|\le R\), the inequality \(2|z(w)|\ge |w|^{-1}-|w|\) gives \(|w|\ge1/(2R+1)\). The derivative of the inverse map \(z(w)\) is bounded there. Hence, using the change of area variable off the zero-area slit, we have
\[
 \|g-u_n\|_{L^1(\{|z|\le R\})}\le C_R J_n.
\tag{3}
\]
The equilibrium potential identity \(g(z)=\log 2+\int_I\log|z-x|\,d\omega(x)\) off the slit follows by averaging \(z(w)-\cos\theta=(1-we^{i\theta})(1-we^{-i\theta})/(2w)\). Now take distributional Laplacians, with \(\Delta\log|z-a|=2\pi\delta_a\). Equation (3) gives vague convergence of the normalized zero measures to \(\omega\). Each has mass at most one while \(\omega\) is a probability, so convergence is weak (and \(\deg(p_n)/n\to1\)). This also yields the uniform strict factor over zero measures outside any fixed weak neighborhood by contradiction, taking a sequence of counterexamples whose derivative factors tend to one. The disk-boundary restriction follows since \(\omega(\{|z|=r\})=0\) and \(\omega(\{|z|<r\})=2\arcsin r/\pi\).

## 2. Quadratic uniform loss for central disks

Use the proof of the companion with \(0<r\le1/2\), \(R=r/2\), \(M=2r\), and \(y=r/128\). On \(|z|\le R\), the identity \(g(z)=|\operatorname{Im}\arcsin z|\) and \(|(\arcsin z)'|\le2\) give \(g(z)\le2|\operatorname{Im}z|\le r\), so \(M-u>0\). The symmetric Poisson argument there yields a deficit at one of \(\pm iy\) of at least \(y/4\) (indeed \(2M(y/R)^2=16(y/r)y=y/8\)), and then \(b=y/12\) on the associated closed disk \(B_\pm=\overline B(\pm iy,y/4)\).

On the two sides of the slit near zero the reciprocal Joukowski branches are \(w=z\mp i\sqrt{1-z^2}\). On \(|z|\le1/4\) their derivatives differ from \(1\) by at most \(1/\sqrt{15}<1/2\); hence their analytic continuations are uniformly bi-Lipschitz on this disk by integrating along straight chords. Write \(w_0=w(\pm iy)\), where the sign is chosen by the deficit. Then \(1-|w_0|^2=1-\exp[-2\operatorname{arsinh}(y)]\asymp y\). For \(w\) on the image of \(\partial B_\pm\), we have \(|w-w_0|\ge y/8\) and \(1-|w|^2\le5y\) from \(g(z)\le2|\operatorname{Im}z|\). Thus \(\max_{\partial w(B_\pm)}G(w,w_0)\) is bounded by an absolute constant. The same Green comparison as in the companion gives \(V(w)\ge c_1 y G(w,w_0)\) in the annulus sufficiently close to \(|w|=1\) (the annulus may depend on \(r\)). The preceding pointwise Green bound now gives \(V(w)\ge c_2 y^2(1-|w|^2)\ge c_3 r^2 (-\log|w|)\), with absolute positive constants and \(|w|\ge1/2\). Endpoint scaling gives derivative limsup at most \((1-c_3r^2)^2\). Absorb half the improvement for an eventual bound, and for \(r>1/2\) use the restriction to radius \(1/2\). 
