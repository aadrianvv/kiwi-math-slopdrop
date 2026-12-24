# A non-Feller stochastic coalescent with a bounded Hölder kernel

17 December 2026. Research draft, independently proof-checked.

This strengthens the counterexample to Aldous's 1999 Bernoulli §5.4, Open Problem 6 (author preprint Open Problem 13), and the strict-positivity suggestion in Aldous's 1998 ICM article §2. See the [published review](https://doi.org/10.2307/3318611), [author preprint p. 43](https://www.stat.berkeley.edu/users/aldous/Papers/me78.pdf#page=43), and [ICM p. 206](https://ems.press/content/book-chapter-files/27235#page=2).

**Theorem.** For every \(0<\theta<1\) there is a bounded symmetric \(C^{0,\theta}\) kernel on the closed nonnegative quadrant, smooth and strictly positive on its interior and zero on both axes, whose finite unit-mass stochastic coalescents do not extend to a Feller process on decreasing mass-one sequences in the \(\ell^1\) topology. The nonnegative kernel used in the construction can instead be chosen homogeneous of degree \(\theta\) on the full quadrant (before imposing global boundedness and strict positivity); it is then bounded on the closed unit square. The theorem does not claim failure at \(\theta=1\).

## 1. Bounded rates with a fast cascade

Choose \(\theta<\beta<1\), and for \(j\ge1\) write
\[
 R_j=\lceil 3^{\beta j}\rceil,\qquad
 C=\left(\sum_{j\ge1} R_j3^{-j}\right)^{-1},\qquad
 r_j=C3^{-j},\qquad s_j=\sum_{i\ge j}r_i=\frac C2\,3^{1-j}.
\]
The infinite target state consists of \(R_j\) copies of each \(r_j\) and has mass one. Note \(r_j=2s_{j+1}\), \(s_j=r_j+s_{j+1}\). Take two finite approximations with all the target particles of levels \(1,\ldots,N\) intact. The missing mass is \(T_{N+1}=\sum_{j>N}R_jr_j\). In the first approximation \(A_N\), divide that mass into finitely many equal fillers, each of mass \(<s_{N+1}/10\). In the second approximation \(B_N\), use one carrier of mass \(s_{N+1}\), and divide \(T_{N+1}-s_{N+1}>0\) into equal fillers, again each of mass \(<s_{N+1}/10\). This is possible simply by choosing a sufficiently large integer number of fillers in each approximation. After sorting, both agree exactly with the target through the last level \(N\) particle and each has \(\ell^1\) error at most \(2T_{N+1}\).

Take an even nonnegative smooth bump \(\phi\) supported in the union of \((\log(7/4),\log(9/4))\) with its reflection, with \(\phi(\log2)=1\). For positive \(x,y\) set
\[
K_*(x,y)=(x+y)^\theta\,\phi(\log(x/y)),
\]
and put \(K_*=0\) on either axis. In mass-one states, these rates are bounded by \(\|\phi\|_\infty\). A merger is permitted only for masses whose ratio of larger to smaller lies in \((7/4,9/4)\). Two raw particles have ratio 1 or a power of 3, and the fillers have ratio 1 with one another and ratio at least 10 with any raw particle or carrier we use. Thus \(A_N\) is absorbing under \(K_*\).

Starting from \(B_N\), at stage \(j\) (\(j=N,N-1,\ldots,1\)), the single carrier has mass \(s_{j+1}\) and the only possible merger is between it and one of the \(R_j\) raw copies of mass \(r_j\). Indeed, for a level \(i\) raw particle its mass divided by the carrier mass is \(2\cdot3^{j-i}\); the ratio of larger to smaller is then 2 for \(i=j\), at least 6 for \(i<j\), or one of \(3/2,9/2,\ldots\) for \(i>j\). The small raw particles from completed stages create no extra transitions. Each merger at stage \(j\) gives a carrier of mass \(s_j\), thereby continuing the cascade. The total stage rate, including all choices of identical raw particle, is \(R_js_j^\theta\). The completion time has mean at most
\[
M=\sum_{j\ge1}\frac1{R_js_j^\theta}<\infty,
\]
since the terms are bounded by a constant times \(3^{-(\beta-\theta)j}\). Thus at time \(\tau=2M\) the cascade has completed with probability at least \(1/2\), independently of \(N\). The largest mass then is at least \(s_1>r_1\), while the largest mass from \(A_N\) stays \(r_1\).

## 2. Strict positivity and joint regularity up to the axes

Write \(\delta=s_1-r_1>0\), and put \(\varepsilon=\delta/(4\tau)\). On the unit square use \(K=K_*+\varepsilon xy\). The extra merger rate is at most \(\varepsilon/2\) in any mass-one state. Couple by interleaving an independent rate-\(\varepsilon/2\) Poisson clock, accepting each particular pair \(i<j\) with probability \(2x_ix_j\). Conditional on no such clock tick through time \(\tau\), the evolution has its \(K_*\) law, and the probability of that event is \(u=e^{-\varepsilon\tau/2}=e^{-\delta/8}\).

Largest mass \(F\) is nondecreasing along any merger trajectory and bounded by one. Therefore
\[
\mathbb E_{A_N}F(X_\tau)-r_1\le (1-r_1)(1-u)\le \delta/8,
\qquad
\mathbb E_{B_N}F(X_\tau)-r_1\ge \delta u/2\ge 7\delta/16,
\]
using \(u\ge 1-\delta/8\ge7/8\). Agreement with finite laws and weak continuity at the common \(\ell^1\) limit would force the two expectations to have the same limit. This proves failure for the bounded continuous observable \(F\).

For joint regularity, put \(r=x+y\) and write \(K_*=r^\theta\psi(x/r)\), with \(\psi\) a smooth function compactly supported in \((0,1)\). On \(r>0\) the function and gradient satisfy \(|K_*|\le C_\theta r^\theta\), \(\|\nabla K_*\|_\infty\le C_\theta r^{\theta-1}\), also across the ratio support boundaries. Consider two points in the closed quadrant with \(\ell^1\) distance \(d\) and larger radial sum \(r\). If \(d\ge r/2\), the function bound gives difference \(O(d^\theta)\). Otherwise the segment has radial sum at least \(r/2\); the gradient bound gives \(O(d r^{\theta-1})=O(d^\theta)\). This proves joint Hölder regularity, in particular at the origin and at the axes. The added product is smooth and Lipschitz on the unit square and vanishes on the axes. Thus this is a \(C^{0,\theta}\) counterexample even with the usual additional requirement \(K(0,0)=0\).

For the stated globally bounded version, replace \(K_*\) by \(\chi(x+y)K_*\), where \(\chi\) is a nonnegative smooth cutoff equal to one through 2 and zero from 3 onward. Replace the added product by \(\varepsilon b(x)b(y)\), where \(b\) is smooth nonnegative, equals the identity on \([0,1]\), equals 1 on \([2,\infty)\), and is positive away from zero (smoothly interpolate by a convex combination). These changes do not affect the unit-square kernel. They preserve joint Hölder regularity, because the cutoff has bounded gradient in the transition region, and the replacement product is bounded and Lipschitz on the whole quadrant. Strict positivity on the interior follows from this added product.

The [Evans–Pitman sufficient condition as quoted by Aldous](https://www.stat.berkeley.edu/users/aldous/Papers/me78.pdf#page=43) uses a joint Lipschitz bound and a zero at the origin; this counterexample shows that merely replacing that joint Lipschitz bound by any \(C^{0,\theta}\) assumption with \(\theta<1\) does not suffice. The simple analytic counterexample in the companion note achieves real analyticity on the open quadrant instead, without asserting boundedness at the origin. This note makes no separate priority claim for the underlying 1999 question.
