# The polarization gap can increase as the containing disk grows

*Research draft, 17 December 2026. Counterexample to both inequalities of Betsakos's 2001 Conjecture 3.*

For \(R\ge1\) let \(D_R=\{z\in\mathbb C:|z|<R\}\), and put
\[
  a=\tfrac14 e^{i\pi/4},\qquad b=\tfrac12 e^{-i\pi/4},\qquad
  K_\varepsilon=\overline B(a,\varepsilon)\cup\overline B(b,\varepsilon).
\]
Write \(P\) for polarization across the real axis toward the upper half plane and \(S\) for circular symmetrization about the positive real ray. Set \(h_R(K)=\omega(0,K,D_R)\) in Betsakos's notation: this is the probability of hitting \(K\) before exiting \(D_R\), not the probability of hitting the outer boundary of \(D_R\setminus K\). Equivalently on this smooth domain it is the value at zero of the harmonic function equal to \(1\) on the small circles and \(0\) on the outer circle.

**Theorem.** For any fixed \(1\le R_1<R_2<\infty\) and every sufficiently small \(\varepsilon>0\), the two gaps for \(P K_\varepsilon\) and \(S K_\varepsilon\) coincide and satisfy
\[
\begin{aligned}
0<h_{R_1}(K_\varepsilon)-h_{R_1}(P K_\varepsilon)
 &< h_{R_2}(K_\varepsilon)-h_{R_2}(P K_\varepsilon).
\end{aligned}
\]
Taking \(R_1=1\) reverses each conjectured inequality for any fixed radius \(R_2>1\).

## Proof

For small \(\varepsilon\), the two disks are disjoint, are entirely in the respective upper and lower half planes, and have disjoint ranges of radii \(|z|\). Following Definition 4.1 of Betsakos, \(P K_\varepsilon\) keeps the upper disk and reflects the lower one, so its centers are \(a,\overline b\), both of argument \(\pi/4\). Under circular symmetrization as in (3.3), each nonempty \(|z|=\rho\) meets only one of the original disks, in an arc symmetric about the argument of that disk's center. Centering these arcs on the positive ray therefore rotates each disk separately to the positive ray. Thus \(S K_\varepsilon\) has centers \(1/4,1/2\), and is a rotation of \(P K_\varepsilon\). Their harmonic measures at \(0\) agree.

Let \(x,y\) be a fixed pair of distinct, nonzero centers in \(D_R\). Use the disk Green function with logarithmic singularity normalized to coefficient \(1\):
\[
 g_R(z,w)=\log\frac{|R^2-\overline w z|}{R|z-w|}.
\]
Put \(L=\log(1/\varepsilon)\), \(A_R(w)=g_R(0,w)=\log(R/|w|)\), and \(B_R(w)=\log((R^2-|w|^2)/R)\). On the circle of radius \(\varepsilon\) about \(x\), \(g_R(z,x)=L+B_R(x)+O_R(\varepsilon)\) and \(g_R(z,y)=g_R(x,y)+O_R(\varepsilon)\); the swapped assertions hold on the other small circle. These errors are uniform on the circles since the regular parts and off-diagonal Green functions are smooth in fixed neighborhoods of the centers.

Let \(M_R\) be the symmetric \(2\times2\) matrix with diagonal \(B_R(x),B_R(y)\) and off-diagonal \(g_R(x,y)\). Define \(c=(LI+M_R)^{-1}(1,1)^\mathsf T\). The function \(c_1g_R(z,x)+c_2g_R(z,y)\) is harmonic on the punctured domain, zero on the outer circle, and differs from \(1\) on both inner circles by \(O_R(\varepsilon/L)\), since \(c=O_R(1/L)\). The maximum principle gives the same error at \(0\) relative to the exact harmonic measure. Expanding the \(2\times2\) inverse at \(L=\infty\), and absorbing \(\varepsilon/L=e^{-L}/L\), yields
\[
 h_R\big(\overline B(x,\varepsilon)\cup\overline B(y,\varepsilon)\big)
 = \frac{A_R(x)+A_R(y)}{L}
 -\frac{
 A_R(x)B_R(x)+A_R(y)B_R(y)
 +(A_R(x)+A_R(y))g_R(x,y)}{L^2}
 +O_R(L^{-3}).                                                    \tag{1}
\]
Here the centers are fixed within each comparison. The two configurations \((a,b)\) and \((a,\overline b)\) have the same center moduli, so only the Green interaction differs in (1). Let \(q=(8R^2)^{-1}\). The reflected centers are closer, and the explicit Green formula gives
\[
 g_R(a,\overline b)-g_R(a,b)
 =\log\left(\sqrt5\frac{1-q}{\sqrt{1+q^2}}\right).
\]
Indeed their respective mutual distances are \(1/4\) and \(\sqrt5/4\), and their respective Green numerators are \(R^2-1/8\) and \(\sqrt{R^4+(1/8)^2}\). Thus
\[
 h_R(K_\varepsilon)-h_R(PK_\varepsilon)
 =\frac{\displaystyle
 \log(8R^2)\log\left(\sqrt5\frac{1-q}{\sqrt{1+q^2}}\right)}{L^2}
 +O_R(L^{-3}).                                                     \tag{2}
\]
The second logarithm at \(R=1\) equals \(\log(7/\sqrt{13})>0\), and increases strictly with \(R\): \(q\) decreases and \(\log(1-q)-\tfrac12\log(1+q^2)\) is strictly decreasing in \(q\in(0,1)\). The first factor is positive and strictly increasing as well. The positive coefficient in (2) therefore has a strictly positive difference between any two fixed radii \(R_1<R_2\); the errors are smaller than that difference divided by \(L^2\) as \(\varepsilon\downarrow0\). This proves the assertion.

## Scope and source

- [Betsakos, *Geometric Theorems and Problems for Harmonic Measure*, Rocky Mountain J. Math. 31 (2001), Conjecture 3, p. 785](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-31/issue-3/Geometric-Theorems-and-Problems-for-Harmonic-Measure/10.1216/rmjm/1020171668.pdf#page=13) gives the two inequalities (4.10) and (4.11) with exactly the gap order above. The harmonic-measure convention is specified on p. 774; polarization is Definition 4.1, and circular symmetrization is (3.3) and is the operation discussed immediately before the conjecture.
- The fixed-radius comparison is not contradicted: the gap in (2) is strictly positive. It is the asserted monotonicity in the outer domain that fails. No radial-slit extremal conjecture or uniform claim as \(R_2\to\infty\) for one fixed \(\varepsilon\) is asserted.
- Searches for Betsakos's exact inequalities and for polarization-gap monotonicity under disk expansion did not locate a prior solution. The Green-function approximation for small obstacles is standard; the application to these two conjectural inequalities is the claim here.
