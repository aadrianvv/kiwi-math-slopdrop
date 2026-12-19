# Spherical cut annuli for all nondegenerate covariances

**Research draft; 19 December 2026.** [Lo–Menshikov–Wade, *Cutpoints of non-homogeneous random walks*, ALEA 19 (2022), 493–510, Problem 2.3, printed p. 498](https://alea.math.cnrs.fr/articles/v19/19-19.pdf#page=6) ask for infinitely many genuinely spherical \((h,k)\) cut annuli for centered bounded-step random walks with arbitrary positive-definite covariance in \(\mathbb R^d,\ d\ge3\). Their Corollary 2.2 gives this for scalar covariance, and whitening in general only gives ellipsoidal annuli in the original coordinates. The [James–Peres (1996) §2 construction and Lemma 2.2](https://www.mathnet.ru/links/3287424b77e62c3874078d02c8c95323/tvp3239.pdf#page=6) of approximate spheres uses boundaries of Green-superlevel sets on the lattice; the [§4 remark](https://www.mathnet.ru/links/3287424b77e62c3874078d02c8c95323/tvp3239.pdf#page=14) is about those approximate spheres, not literal Euclidean spheres for arbitrary covariance. Our proof keeps the Euclidean metric in all local shell tests, using whitening only to bound the far-return probability. No radial Markov property is needed.

**Theorem.** Let \(Y_n\) be an \(\mathbb R^d\)-valued adapted process, \(d\ge3\), with jumps \(\zeta_n=Y_{n+1}-Y_n\) bounded by \(B\), and suppose for every \(n\)
\[
 \mathbb E(\zeta_n\mid\mathcal F_n)=0,\qquad
 \mathbb E(\zeta_n\zeta_n^{\mathsf T}\mid\mathcal F_n)=M
\]
for a fixed deterministic positive-definite matrix \(M\). Almost surely, for every \(h>0\), \(k\ge1\), the process has infinitely many disjoint spherical \((h,k)\) cut annuli centered at the origin. Here an annulus is \(\{u:r<\|u\|<r'\}\) of width at least \(h\) such that the path is initially in the bounded complement, then makes at least \(k\) consecutive visits at strictly increasing radii in that annulus, and stays in the unbounded complement thereafter. In particular this answers Problem 2.3 for every bounded iid increment law of the specified mean and covariance, including nonsymmetric laws and arbitrarily severe fixed anisotropy. No unbounded-increment theorem is claimed.

## 1. Radial shell exits in the original coordinates

Set \(R_n=\|Y_n\|\). For \(r=\|Y_n\|\) large, let \(e=Y_n/r\), \(\Delta=R_{n+1}-R_n\). The Taylor estimate \(\Delta=e\cdot\zeta_n+O(B^2/r)\) is uniform in \(e\). Hence for some constants \(C,v>0\),
\[
 0\le \mathbb E(\Delta\mid\mathcal F_n)\le C/r,\qquad
 \mathbb E(\Delta^2\mid\mathcal F_n)\ge v \tag{1}
\]
uniformly at large radii, since the second moment is \(e^{\mathsf T} M e+O(1/r)\). The lower drift bound, in fact at every radius, follows from convexity and the conditional zero mean. In particular \(R_n\) is a submartingale when the initial point is bounded (localize on \(\mathcal F_0\)-events for any almost surely finite initial point), and the walk has uniformly positive probability of an outward radial increment at least \(\varepsilon>0\) whenever the current radius is large (use \(\mathbb E|\Delta|\ge v/B\) and nonnegative mean).

The path is nonconfined. For example fix a unit vector \(u\). The same bounded-jump, zero-mean and nondegenerate second-moment argument for \(u\cdot\zeta_n\) gives a uniformly positive conditional probability of an increment at least a fixed \(\varepsilon_0>0\), at every position. From any point in a fixed ball, a fixed number of consecutive such steps forces an exit. Iterating conditional chances across deterministic blocks shows that the path cannot remain in any fixed ball; thus \(\limsup R_n=\infty\) almost surely. All upper radial entrance times used below are finite. All conditional estimates may be used at a stopping time by partitioning according to its integer value.

For time \(s\) write \(\tau_{s,r}=\inf\{n\ge s:R_n\le r\}\) and \(\eta_{s,y}=\inf\{n\ge s:R_n\ge y\}\). For every fixed \(C_0<\infty\), on \(r<R_s\le r+C_0\) and \(r\) large we have the two bounds
\[
 \mathbb P(\eta_{s,y}<\tau_{s,r}\mid\mathcal F_s)
 \le \min\{1,C_1/(\min(r,y-r))\}\quad(y>r), \tag{2}
\]
\[
 \mathbb P(\eta_{s,Ar}<\tau_{s,r}\mid\mathcal F_s)
 \ge \frac{\delta}{(A-1)r+B}\quad
 \text{if }R_s\ge r+\delta,\quad A>1\text{ fixed}. \tag{3}
\]
For (2), initially work with \(y\le2r\) and \(y-r>C_0\). Let \(g_r(x)=1-\exp[-K(x-r)/r]\). On \(r<x<y\), \(g_r'>0,\ g_r''=-(K/r)g_r'\) and the bounded-increment Taylor remainder is \(O_{B,K}(g_r'/r^2)\). By (1), choosing \(K\) large makes \(g_r(R)\) a supermartingale, up to the two exits. Its value at the lower exit is at least \(g_r(r-B)\), and at the upper one at least \(g_r(y)\). The conditional upper exit probability is therefore at most
\[
 \frac{g_r(R_s)-g_r(r-B)}{g_r(y)-g_r(r-B)}
 \le C/(y-r+B),
\]
since \(g_r'\) is comparable to \(1/r\) throughout \([r-B,2r]\). For \(y-r\le C_0\) use the trivial bound one; for \(y\ge2r\) apply the bound at \(2r\). For (3), stop the submartingale \(R\) at the two exits; at a lower exit it is at most \(r\), and at an upper exit at most \(Ar+B\). Hence \(r+\delta\le r+(Ar+B-r)\mathbb P(\eta_{s,Ar}<\tau_{s,r}\mid\mathcal F_s)\). All stopping uses bounded processes up to exit; when already at or above the target the upper exit inequality in the favorable direction is automatic.

## 2. Lower escape from a spherical shell using only a distant whitened barrier

Write \(T=M^{-1/2}\). The whitened increments are centered, bounded and of conditional second moment matrix \(I\). Take \(0<\gamma<d-2\). For \(\phi(u)=\|u\|^{-\gamma}\) outside a fixed large ball, Taylor's theorem gives
\[
 \mathbb E[\phi(TY_{n+1})-\phi(TY_n)\mid\mathcal F_n]
 =-\tfrac12\gamma(d-2-\gamma)\|TY_n\|^{-\gamma-2}
       +O(\|TY_n\|^{-\gamma-3})
 \le0
\]
at all sufficiently large whitened distances. This uses the conditional trace of the Hessian, i.e. \(\Delta\phi\), and a uniform third-derivative bound on bounded neighborhoods. The nonnegative potential can be extended in a bounded way inside a fixed ball; when stopping at first entrance of a much larger ball the terminal value is in the displayed power-law region by bounded jumps. If \(D=\|T\|_{\rm op}\) and \(a>0\) is the smallest singular value of \(T\), then Euclidean return to radius \(\le r\) implies whitened entrance to radius \(\le Dr\). From a Euclidean state with radius \(\ge A r\) the whitened starting radius is at least \(a A r\). Optional stopping at the first whitened entrance, first with a finite cutoff and then taking its limit, shows that its probability is at most \((D/(aA))^\gamma\). Choose a fixed \(A\) large enough for this to be at most \(1/2\). This estimate holds at \(\eta_{s,Ar}\) conditional on its full history.

Combine (3) and that distant bound, and for the upper estimate let \(y\to\infty\) in (2). For all sufficiently large \(r\) and fixed \(0<\delta\le C_0<\infty\),
\[
 \frac{c_\delta}{r}\le \mathbb P(\tau_{s,r}=\infty\mid\mathcal F_s)
 \le\frac{C_1}{r}\quad\text{on }\{r+\delta\le R_s\le r+C_0\}. \tag{4}
\]
The lower probability in (4) follows by reaching the distant Euclidean radius \(Ar\), not by replacing a desired spherical annulus with an ellipsoidal one.

## 3. From shell estimates to actual spherical cut annuli

We include the extraction step to make the arbitrary adapted dependence explicit. It is the same positive-prefix and two-point mechanism as [Lo–Menshikov–Wade §5](https://alea.math.cnrs.fr/articles/v19/19-19.pdf#page=11), with the Euclidean exit estimates (2) and (4) in place of their radial-drift condition.

Fix \(h,k\). Choose \(b>\max(h,(k+1)B)+1\) and \(J\ge k\) such that \(J\varepsilon>b+1\), where \(\varepsilon\) is the lower radial increment in §1. Use trial radii on a fixed arithmetic progression of spacing larger than \(\max(b,(J+1)B+1)\). After a deterministic time \(s\), use only large trial levels \(x>\max_{u\le s}R_u\). The witness \(A_x\) requires \(J\) increments at least \(\varepsilon\) starting at the first entry into \([x,\infty)\), then no return to \([0,x+b]\). The entry radius is in \([x,x+B]\), the end radius of the prefix is in \([x+b+1,x+(J+1)B]\), and the first \(k\) positive steps yield interior visits to \((x,x+b)\). All earlier positions before the entry are below \(x\), all positions after the prefix above \(x+b\), and the visits inside are consecutive and strictly increasing. Distinct progression points certify disjoint annuli. By uniform positive step chances and (4),
\[
 c/x\le \mathbb P(A_x\mid\mathcal F_s)\le C/x .
\]
For two trial radii \(x<y\), reaching level \(y\) occurs strictly after the \(x\)-prefix on \(A_x\). To have both events, the path from the end of that prefix until the first \(y\) entrance must avoid \([0,x+b]\). The requirement is measurable by that entrance, where the \(y\)-witness has conditional probability at most \(C/y\) regardless of the previous history. Use (2) for the crossing after the \(x\)-prefix (whose starting overshoot above \(x+b\) is bounded) to obtain
\[
 \mathbb P(A_x,A_y\mid\mathcal F_s)
 \le \frac C y\min\{1,C/(\min(x,y-x))\}.
\]
Shifting the boundary by the fixed constant \(b\) only changes constants at the chosen spacing.

Over an eligible finite range of \(x\)'s set \(Z=\sum_x {\bf1}_{A_x}/\log x\) and \(H=\sum_x 1/(x\log x)\). The conditional mean of \(Z\) is comparable to \(H\). Its conditional second moment is at most \(C(H^2+H)\): for \(x<y\le2x\), the harmonic sum of \(1/(y-x)\) is \(O(\log x)\), which cancels the later \(1/\log y\) at comparable levels; for \(y>2x\) the pair bound is \(C/(xy)\). The diagonal is \(O(H)\) as well. This is uniform in the history and in the finite cutoff. The deterministic \(1/(x\log x)\) sum on the progression diverges after any finite threshold, so conditional Paley–Zygmund gives a uniform positive probability that the nondecreasing sums \(Z\) tend to infinity as the cutoff grows. More explicitly, for any target size, at large enough cutoffs half the conditional mean exceeds that target, and then one lets the target grow. For eligible levels the entrance after \(s\) is the global first entrance, so these certificates all belong to one fixed sequence of whole-trajectory events. Conditional on \(\mathcal F_s\), infinitely many such certificates have probability bounded below by the same positive constant for every \(s\). Lévy's upward theorem makes that probability one. A countable intersection over integer \(h,k\) gives the statement for every required \(h,k\).
