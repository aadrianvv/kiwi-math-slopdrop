# The joint Hardy-number and critical-moment range of complementary Jordan* domains

**Theorem.** For every \((a,b)\in[1/2,\infty]^2\) there are complementary Jordan* domains \(D,E\) with Hardy numbers \(h(D)=a\) and \(h(E)=b\). For each finite coordinate one can independently prescribe whether the critical Brownian exit-time moment is finite or infinite: the moments in question are \(\mathbb E[\tau_D^{a/2}]\) and \(\mathbb E[\tau_E^{b/2}]\). The choice of either interior starting point does not affect finiteness.

A Jordan* curve is a Jordan curve on the Riemann sphere through infinity, and its complementary domains in the plane are the two Jordan* domains used here. In [Boudabra–Buttigieg–Markowsky, *A Collection of Results Relating the Geometry of Plane Domains and the Exit Time of Planar Brownian Motion*, §4.1, Theorem 4.10](https://link.springer.com/article/10.1007/s40315-022-00456-2), the authors disprove their qualitative complementary-domain conjecture by realizing the pairs \((1/2,1/2)\) with both critical moments infinite and \((\infty,\infty)\), already the extreme possible exponents. We use their second example for \((\infty,\infty)\). The joint range and independent endpoint choices are a separate strengthening, not a new refutation of their original qualitative conjecture. [Markowsky–McDonald, *A Collection … II* (2026), Theorem 5.1](https://link.springer.com/article/10.1007/s40315-026-00615-9) realizes the finite critical moment for a **single** domain at any prescribed permissible exponent, using changes delayed to large radii; we adapt that device to control both sides, with an opposite monotonicity rule for the infinite flags. Targeted searches on complementary Jordan domains and their Hardy-number pairs did not locate the joint statement above.

## 1. Conventions and tilted log bands

For simply connected \(A\ne\mathbb C\) and a conformal map \(f:\mathbb D\to A\), \(h(A)=\sup\{p>0:f\in H^p\}\), with the usual Hardy integral means; the universal bound is \(h(A)\ge1/2\). Burkholder's equivalence, as used in the 2022 source, gives \(f\in H^p\) exactly when the exit time has a finite \(p/2\)-th moment. Equivalently, if \(M_A=\max(1,\sup_{t\le\tau_A}|B_t|)\), then \(\mathbb E M_A^p<\infty\). The latter equivalence follows also by applying the Brownian maximal moment inequality (BDG) to the stopped process, first at bounded times and then by monotone convergence. Harnack or the corresponding Hardy majorant gives independence of the interior starting point. A wedge of full opening \(\omega\in(0,2\pi]\) has Hardy number \(\pi/\omega\), as follows from the conformal power of the half-plane (including the slit plane).

Given \(k\ge0\), \(s=1+k^2\), and a continuous profile \(0<\theta(x)<2\pi\), parametrize the two regions by
\[
 z=\exp(x+i(kx+v)),\qquad
 0<v<\theta(x)\quad\hbox{or}\quad \theta(x)<v<2\pi,\qquad x\in\mathbb R.
\]
Their two boundary legs each meet every circle centered at zero exactly once and are disjoint at positive finite radii. At the two ends their spherical limits are 0 and infinity. Hence their union with those two endpoints is a Jordan* curve and these open regions are exactly its complementary components. On either component \(\log z=x+i(kx+v)\) is a holomorphic branch. The map
\[
 w=\exp((1-ik)\log z)=\exp(sx+kv+iv)                                  \tag{1}
\]
is conformal onto its image: \(0<v<2\pi\) gives a unique argument, and \(x\) is then fixed by the modulus. Its modulus is between \(|z|^s\) and \(e^{2\pi k}|z|^s\). Thus under (1) the Hardy number of the original component is \(s\) times that of its image, with membership at every scaled exponent exactly preserved (apply the modulus comparison to the composed disk Riemann maps and all their integral means). We will construct the two image exponents and all endpoint flags in this fixed chart; the image regions need not be complements.

When \(a,b<\infty\), choose \(s\ge1\) so that
\[
 a_0=a/s\ge1/2,\qquad b_0=b/s\ge1/2,\qquad 1/a_0+1/b_0>2.             \tag{2}
\]
If \(\min(a,b)=1/2\), use \(s=1\). Otherwise there is such an \(s<2\min(a,b)\), because multiplying \(1/a+1/b\) by \(2\min(a,b)\) gives a value strictly larger than two. If just one coordinate is infinite, exchange the regions if necessary and write \(a=\infty\), \(b<\infty\), then use \(s=2b\), \(b_0=1/2\). The pair with two infinite coordinates is already known as stated above.

## 2. The stage properties in the image chart

In the case (2), define
\[
 L=2\pi-\pi/b_0,\qquad U=\pi/a_0,\qquad L<U.
\]
Keep all profile values strictly between \(L\) and \(U\). This means the first chart image lies inside the wedge \(0<\arg w<U\) and the second inside \(L<\arg w<2\pi\). Consequently their Hardy numbers are at least \(a_0,b_0\), including the possibilities \(U=2\pi\) and \(L=0\). Start with a constant intermediate profile and fixed interior basepoints at \(x=0\). In the mixed-infinity case, start with a constant \(0<\theta_0<\pi/2\), require profiles to decrease toward zero at infinity, and use only the second region as the active side. Its wedge upper bound is the whole slit plane, giving \(h\ge b_0=1/2\). In either case a **finite stage** is constant beyond some \(x\) and has only finitely many transitions. For the two finite exponents all the first image's angles then lie in a wedge of opening strictly less than \(\pi/a_0\), and likewise for the second; in the mixed case the same strict statement holds on the finite side.

An edit is a change of the constant tail, starting at \(x=X>1\), interpolating monotonically on \([X,X+1]\) to the new constant, and leaving everything to the left untouched. The active side chooses its new angular opening closer to its allowable maximum and strictly larger than the old tail opening. Thus in the image chart that side enlarges and the other shrinks, since the chart (1) is fixed. For any two fixed finite-stage profiles connected by such an edit, both before and after images on either side of finite exponent \(p\) lie in a common wedge of opening strictly less than \(\pi/p\), irrespective of how far out \(X\) is. This gives a common integrable dominating \(M^p\) at the fixed basepoint. The edit changes neither chart image inside \(|w|<e^{sX}\), by (1) and \(k\ge0\); the stopped Brownian paths in the dominating wedge almost surely have bounded maximal radius. Thus as \(X\to\infty\) both \(p\)-th maximal-radius moments tend to their pre-edit values by dominated convergence. In particular an active expansion for a **finite** flag can be delayed sufficiently that its critical moment increases by at most a prescribed error. The other side, if required finite, has shrunk so its critical moment does not increase.

For the opposite task, a large flat interval gives a lower bound on maximal-radius moments. Suppose the active new angular width is \(\omega\) and exponent \(\gamma=\pi/\omega\). On a log plateau \(X+1\le x\le Y\), the image contains the whole annular sector of that width, from radius \(r_0\) to \(R_*\), provided
\[
 \log r_0>s(X+1)+2\pi k,\qquad \log R_*<sY.
\]
At a point with radius in a small fixed neighborhood of \(2r_0\) and with angle separated from both sector edges, the probability of reaching any radius \(R\in[4r_0,R_*]\) before leaving the sector is at least \(c(r_0/R)^\gamma\). Indeed, measured from one sector edge, the harmonic function
\[
 \left[(r/R)^\gamma-\left(r_0^2/(rR)\right)^\gamma\right]\sin(\gamma v')
\]
vanishes on the two wedge sides and the inner circle and is at most one on the outer circle. The maximum principle (or optional stopping) yields the bound. The constant is uniform for all openings in a sufficiently small fixed neighborhood of the allowed maximum, since the entry ball can use an angle strictly inside the **old** sector.

More explicitly, once \(X\) is fixed, choose \(r_0\) and such an entry ball with its center in the old stage's active tail and at radius \(2r_0\), choosing the angle strictly in its tail angular interval. Choose a compact path in that old chart domain from the fixed basepoint to the ball. Brownian motion has a positive probability \(q\) of entering that ball along a small tube about the path before exit (by finitely many interior balls). The active expansion contains this tube independently of the final new width. Pick \(Y\) large enough to include the tube and the requisite flat annulus. Those data then remain valid in the final shape if subsequent edits occur farther out. Strong Markov and the sector bound give the lower estimate
\[
 \mathbb E M^t\ \ge\ t c q\, r_0^\gamma
                      \int_{4r_0}^{R_*} R^{t-\gamma-1}\,dR             \tag{3}
\]
for every \(t>0\), in any completion that retains the tube and plateau. If \(t>\gamma\), this grows arbitrarily large as \(R_*\to\infty\). If \(t=p\) is the target exponent, first fix \(X,r_0,q\) and then let the new width approach its allowed maximum, so \(\gamma\downarrow p\). Taking \(R_*\) large after that makes (3) arbitrarily large, since the integral to infinity is \((4r_0)^{p-\gamma}/(\gamma-p)\). This works also at \(p=1/2\) without ever using an angular width of exactly \(2\pi\).

## 3. The induction and the two moment flags

Alternate the active side among the two finite-exponent sides, or use only the finite side in the mixed-infinity case. At stage \(j\), all choices start beyond all previously protected radii and at a log radius at least \(j\). Write \(p\) for the active image target exponent.

* **Finite critical flag.** Choose the new constant width before choosing \(X\), so that the active side enlarges, the width tends to its allowed maximum along its active stages, and \(p<\gamma<p+1/j\). Then take \(X\) far enough out by dominated convergence that its \(p\)-th maximal-radius moment increases by at most \(2^{-j}\); any other finite flag cannot increase because its domain shrinks. Fix the tube described above and choose \(R_*\) sufficiently large that (3) at \(t=p+1/j\) is at least \(j\). Protect that tube and plateau in all subsequent edits.

* **Infinite critical flag.** Choose \(X\), the entry radius and the old-domain tube first. Lower \(\gamma\) toward \(p\) by a strict active enlargement and then choose \(R_*\) large, so (3) at \(t=p\) is at least \(j\). Again protect the tube and plateau. The opposite side has shrunk, so a finite flag there is not endangered.

In the mixed case choose the widths tending to the maximum \(2\pi\) on the active side, with the other widths monotonically tending to zero. The induction stabilizes the profile on every bounded log-radius prefix and produces a continuous final profile valued strictly between 0 and \(2\pi\) at every finite \(x\). The stopped paths in final and finite-stage chart domains at a fixed basepoint agree eventually almost surely: the final exit time is finite, since both domains lie in a slit plane, and the path up to exit has bounded radius. Below that radius the domains and all their local boundaries eventually agree by (1). It follows by Fatou and the summable increases that the required finite endpoint moments hold in the final domains. Protected tests (3) give the infinite endpoint moments. In the finite-flag case, for every \(t>p\) eventually \(p+1/j<t\), and \(M\ge1\), so the protected lower bounds also imply \(\mathbb E M^t=\infty\). The wedge comparisons of §2 give the complementary finite range \(t<p\). Thus all finite target exponents and flags hold exactly.

In the mixed-infinity case, the first chart domain's angle tends uniformly to zero as its radius tends to infinity, since \(x=(\log|w|-kv)/s\) and \(v\) is bounded. For every small aperture it therefore lies outside a bounded disk in an arbitrarily narrow wedge. It is entirely contained in a translate of any slightly wider wedge with the same bisector: move the vertex backward far enough to contain that bounded disk, and use convexity of the acute wedge to retain the narrow tail. Its Hardy number is consequently infinite. Finally transfer all exponents and endpoint flags to the genuine complementary Jordan* pair by (1) and the \(H^p\)/exit-time equivalence. This gives the claimed full joint range.
