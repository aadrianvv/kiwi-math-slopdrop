# Oscillation of synchronously reflected Brownian separation outside an ellipse

**Theorem.** Let \(E\) be any nondegenerate closed ellipse in the plane, including a disc, and let \(X,Y\) be normally reflected Brownian motions in its exterior driven by the same standard planar Brownian motion. For any distinct deterministic starts in the closed exterior, almost surely the two particles never meet and
\[
 \liminf_{t\to\infty}|X_t-Y_t|=0,
 \qquad
 \limsup_{t\to\infty}|X_t-Y_t|=+\infty.
\]
In particular this is microscopic and macroscopic oscillation, not merely failure of convergence to zero. The theorem concerns the unbounded exterior, not a bounded domain with two holes. The single-disc nonconvergence statement of Burdzy is already known; see the scope and credits below.

## 1. A harmonic coordinate for the ellipse

A similarity reduces to the centered axis-aligned case. Write \(z=\Phi(w)=a w+b/w\), \(a>b\ge0,\ |w|\ge1\). On \(|w|=1\) this is the ellipse with semiaxes \(a+b,a-b\). The map is analytic, injective on the closed exterior of the circle, and a conformal bijection of open exteriors. Indeed
\[
 \Phi(w)-\Phi(v)=(w-v)\bigl(a-b/(wv)\bigr), \tag{1}
\]
which gives injectivity and a two-sided Lipschitz inequality there. The open image is the unbounded component of the complement of the boundary ellipse (for example by properness and the open mapping theorem), and \(\Phi'\ne0\) on a collar of the circle. Let \(w(z)\) be the inverse and define
\[
 h(z)=b w(z)+a/w(z),\qquad
 G(z)=z+\overline{h(z)}
    =L\bigl(w(z)+1/\overline{w(z)}\bigr),\qquad
 L(u)=a u+b\bar u. \tag{2}
\]
This is a smooth harmonic vector on a neighborhood of the closed exterior. It is injective: the inner disk-exterior coordinate keeps the angle and sends a radius \(r\ge1\) to \(r+1/r\), which is strictly increasing on that interval, and \(L\) is invertible. At \(|w|=1\), the radial derivative of \(G(\Phi(w))\) vanishes, and \(D\Phi\) sends the outward radial direction to the exterior unit normal times a positive scalar. Thus the normal derivative of \(G\) is zero.

Two bounds will be used. By (1) and \(|(w+1/\bar w)-(v+1/\bar v)|\le2|w-v|\) for \(|w|,|v|\ge1\), \(G\) is globally Lipschitz on the closed exterior. Further,
\[
 h(z)=\frac ba z+\frac{a^2-b^2}{a\,w(z)},
 \qquad G(z)=z+\frac ba\bar z+O_{a,b}(1)
 \tag{3}
\]
uniformly there. The real-linear leading map in (3) has smallest singular value \(1-b/a>0\). Consequently \(|G(Y)-G(X)|\le C|Y-X|\), and bounded transformed distance also implies bounded physical distance.

## 2. The conformal martingale clock is infinite

By the common Brownian driver, harmonicity, and the zero normal derivative on the supports of both reflection regulators, the difference
\(M_t=G(Y_t)-G(X_t)\) satisfies
\[
 dM_t = \overline{\bigl(h'(Y_t)-h'(X_t)\bigr)\,dB_t}.
\]
The affine holomorphic parts \(z\) in \(G\) have canceled. Thus, regarding complex numbers as real vectors, the two real coordinates have common quadratic variation
\(A_t=\int_0^t |h'(Y_s)-h'(X_s)|^2\,ds\) and zero mutual quadratic covariation. The conformal version of the Dambis–Dubins–Schwarz time-change theorem gives \(M_t=W_{A_t}\), where \(W\) is an ordinary planar Brownian motion starting at \(G(Y_0)-G(X_0)\ne0\), extended on an enlargement if the clock is finite. Planar Brownian motion does not hit any given point other than its initial point, so \(M_t\ne0\) at every finite physical time. This gives noncoalescence.

Suppose \(A_\infty<\infty\). Then \(M_t\) has a finite nonzero limit \(W_{A_\infty}\), by the same point-polarity observation at all clock times, not an independence assertion about \(A_\infty\). By (1)–(3) there are eventual bounds
\[
 0<\delta\le |X_t-Y_t|\le K<\infty.
 \tag{4}
\]
It is enough to consider fixed rational \(\delta>0\), integer \(K\ge1\), and (4) holding after a fixed integer time, since their countable union covers the event.

We use the elementary occupation fact that an exterior reflected Brownian motion \(X\) spends infinite time in each annulus \(\{R<|z|<R+1\}\) with \(R>a+b+1\). Here are details. From \(|X|\le R+1\), the time to reach radius \(R+2\) is finite almost surely: Itô applied to \(|X|^2\) stopped there has interior drift \(2\,dt\), and boundary drift \(2X\cdot n(X)\,dL_X\ge0\) since the ellipse is convex and centered. The stopped martingale is integrable at each bounded time by localization, giving \(2\mathbb E(t\wedge\tau)\le (R+2)^2\). From radius \(R+2\), the time to radius \(R\) is finite almost surely by ordinary planar Brownian recurrence, with no reflection before that entrance. This gives alternating inner and outer passage times, all finite. After each inner passage, stop at radius \(R+1/2\), and try over the next \(s_0>0\) time units to keep the driving Brownian increment in the disc of radius \(1/4\). This has a fixed positive probability and keeps the reflected path inside the annulus (indeed there is then no reflection). Choose the next outer passage only after the trial interval; if by its end the path is already beyond \(R+2\), go directly to the next inner entrance. The same exit/entrance arguments show the construction continues almost surely. The attempt intervals are disjoint, and by the strong Markov property each trial has the same positive conditional probability of success. Iterating the failure bounds proves infinitely many successes and hence infinite occupation.

Choose such an \(R\) also satisfying \(R>K+a+b+2\). On times in the annulus after (4) holds, \(X,Y\) lie in a compact set of pairs, both away from the obstacle. They are not equal because of \(\delta\), and \(Y=-X\) is also impossible since \(2|X|>K\). But
\[
 h'(z)=\frac{b-a/w(z)^2}{a-b/w(z)^2}
\]
is a nonconstant injective Möbius function of \(1/w(z)^2\). Thus \(h'(Y)=h'(X)\) is equivalent to \(w(Y)=w(X)\) or \(w(Y)=-w(X)\), respectively \(Y=X\) or \(Y=-X\). The absolute difference therefore has a positive minimum on the indicated compact set. Infinite occupation on that deterministic annulus contradicts \(A_\infty<\infty\). We conclude \(A_t\to\infty\) almost surely.

## 3. Transfer of the two oscillations

A continuous nondecreasing unbounded clock attains every clock time. Therefore \(M_t\) comes arbitrarily close to zero and has arbitrarily large norm, at arbitrarily late physical times, by the neighborhood recurrence and unboundedness of planar Brownian motion. The large oscillation transfers immediately by the global Lipschitz bound for \(G\).

For the other direction, the inverse of the radial coordinate in (2) is uniformly continuous, including at radius two. To see this explicitly, write \(r=|w|\ge s=|v|\ge1,\ q=r-s\), and \(j(r)=r+1/r\). Then
\[
 j(r)-j(s)=q\bigl(1-1/(rs)\bigr)\ge q^2/(1+q).
\]
Also, if \(e=|(w+1/\bar w)-(v+1/\bar v)|\), the angular contribution to \(|w-v|^2\) is at most \(e^2\), because \(j(r)j(s)\ge rs\) and the angle is unchanged. Thus \(e\to0\) implies \(|w-v|\to0\) uniformly, regardless of their locations. Apply this and the upper Lipschitz bound in (1) after undoing \(L\) to transfer the small oscillation from \(M\) to the physical distance. This proves the theorem.

## 4. Prior and exact scope

* Burdzy’s old [Problem 5(ii)](https://sites.math.washington.edu/~burdzy/open_mathjax.php) asks for positive probability of a positive late limsup outside a disc. The Nov. 29, 2026 [Left to Solve proof, PR 48795](https://github.com/lefttosolve2/open-math-agents/pull/48795) already gives almost-sure late separation in exactly that geometry. Its [standalone Lean proof](https://github.com/pmaster/math-notes/blob/51db7a0749e73a946da9d92ced34f2d72a4a4fba/notes/synchronous-reflection-exterior-disc/Nonconvergence.lean) explicitly uses the disk harmonic Neumann coordinate \(w+1/\bar w\), conformal gap, and inverse-log annular bounds. The public record also lists a shorter later proof; no novelty for the old disc question or its inverse-log estimate is claimed here. The proof above generalizes the credited coordinate, with the additional infinite-clock argument; this oscillation statement is not being inferred merely from the older disc nonconvergence.
* [Burdzy–Chen–Jones, 2006, Proposition 2.4](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-50/issue-1-4/Synchronous-couplings-of-reflected-Brownian-motions-in-smooth-domains/10.1215/ijm/1258059475.pdf#page=6) computes zero Lyapunov exponent for the exterior of every ellipse; a zero exponent is not a noninfinitesimal path assertion. Their nearby Conjecture 2.5, about the sign and zero-exponent classification for exteriors of general simply connected obstacles, is not claimed here. Targeted searches for synchronously driven reflected Brownian motion and separation outside an ellipse found that exponent calculation but no matching noninfinitesimal elliptic oscillation result.
* There is a precise limitation of this coordinate method. For a smooth simply connected bounded obstacle, suppose a coordinate of the form \(G(z)=z+\overline{h(z)}\), with \(h\) analytic outside the obstacle, \(C^1\) to its boundary and at most linear at infinity, has zero normal derivative. Writing the normal as \(n\), the condition is \(h'(z)n=-\bar n\), so on the tangent \(i n\) it gives \(h'(z)(i n)=\overline{i n}\). Hence \(h(z)=\bar z+\mathrm{constant}\) on the boundary. Pull back by the exterior conformal map \(\Phi(w)=a w+a_0+\sum_{j\ge1}a_j w^{-j}\), which extends continuously and bijectively to the smooth Jordan boundary. The boundary Fourier series of \(h\circ\Phi\) can have no positive mode \(w^j\) with \(j\ge2\), by exterior analyticity and the linear growth condition. The boundary equality thus gives \(\bar a_j=0\) for every \(j\ge2\); the obstacle is an ellipse (or a circle). This is a rigidity statement for the chosen harmonic-coordinate mechanism, not a claim about the actual Lyapunov exponent, nor does it classify several-hole exteriors.
