# Endpoint lower tail for Brownian exits from spiral-like domains

Let \(W\subsetneq\mathbb C\) be a spiral-like domain about an interior center, and let \(T_W\) be the first exit time of standard planar Brownian motion started at any \(x\in W\). Write
\[
 H(W)=\sup\{p>0:\mathbb E_x T_W^p<\infty\}.
\]
If \(H(W)<\infty\), there is \(c(W,x)>0\) such that
\[
                      \mathbb P_x(T_W>t)\ge c(W,x)t^{-H(W)}
                      \qquad\text{for all sufficiently large }t .
\tag{1}
\]
In particular the logarithmic survival exponent is \(H(W)\). Moreover, for any planar domain \(U\) with \(H(U)>H(W)\), at the fixed interior starting points of the two domains the ratio \(\mathbb P(T_W>t)/\mathbb P(T_U>t)\) tends to infinity.

This proves [Betsakos–Boudabra–Markowsky, *On the probability of fast exits and long stays of a planar Brownian motion in simply connected domains*, arXiv:2001.08331, §3, Conjectures 1 and 2, p. 10](https://arxiv.org/pdf/2001.08331#page=10), published in [J. Math. Anal. Appl. 493 (2021), 124454](https://doi.org/10.1016/j.jmaa.2020.124454). Their Conjecture 2 asks for the lower bound only with any power \(p>H(W)\); (1) also attains the endpoint. The formal comparison conjecture requires \(W\) to be spiral-like; no unrestricted comparison is asserted. This uses the established Hardy-index formula of [Hansen, *The Hardy class of a spiral-like function*, Michigan Math. J. 18 (1971), 279–282, via Markowsky, *The exit time of planar Brownian motion and the Phragmén–Lindelöf principle*, Thm. 2](https://arxiv.org/pdf/1306.3274#page=4). The moment index is independent of the interior starting point: under conformal maps from the disk moving the basepoint composes with a disk automorphism, which preserves Hardy membership (see also Markowsky’s Proposition 2). Neither that index formula nor divergence of the critical moment is new. The contribution is the actual all-time endpoint survival bound despite angular slices potentially having different maximizing arcs at every radius. Targeted searches for the two stated conjectures and subsequent spiral-like survival did not locate this bound. [Markowsky–McDonald (2026), §5](https://link.springer.com/article/10.1007/s40315-026-00615-9) construct other wedge-like domains with a finite critical moment; those are not spiral-like, consistently with the older index result here.

## 1. A full spiral sector of the critical aperture is contained in \(W\)

Translate the center to zero. Write the contraction property as \(z\exp(s e^{-i\sigma})\in W\) when \(z\in W,\ s\le0\), with \(\cos\sigma>0\), and put \(b=-\tan\sigma\). The twisted angular coordinate \(\arg z-b\log|z|\) (modulo \(2\pi\)) is invariant along these contractions. The usual spiral-like order has \(|\sigma|<\pi/2\); a pure rotation about the interior center would give a disk or the plane, and a negative cosine would make every sufficiently small disk expand to the plane. These do not produce a proper domain of finite index.

For \(r>0\) let \(S_r\) be the open set of allowed twisted angles on \(|z|=r\). By contraction \(S_R\subset S_r\) if \(R>r\). Let \(A_r\) be the supremum of lengths of open arcs in \(S_r\), taking zero if it is empty, and \(A=\inf_{r>0}A_r\). This is precisely the \(A_W\) in the Hardy formula, since twisting rotates each circle. By that formula
\[
             H(W)=\frac{\pi}{2A\cos^2\sigma}<\infty ,
\]
so \(0<A\le2\pi\). Pick \(r_j\uparrow\infty\) and arcs in \(S_{r_j}\) whose lengths tend to \(A\), without requiring that an arc attaining the supremum exists at any radius. Extract a subsequence of arc midpoints converging on the circle to \(\theta_0\). Every angle in the open critical arc \((\theta_0-A/2,\theta_0+A/2)\) lies in those arcs for all sufficiently large \(j\), by its positive margin from the two limiting endpoints. This still holds when \(A=2\pi\), where only the antipodal endpoint is omitted. For every fixed \(r\), eventual inclusion \(S_{r_j}\subset S_r\) then puts the whole open critical arc in \(S_r\). Thus \(W\) contains
\[
 V=\{r e^{i(\theta_0+b\log r+\xi)}:r>0,\ |\xi|<A/2\}.
\tag{2}
\]
In particular this is a single open spiral sector at the actual critical aperture, not a varying family of subcritical sectors.

## 2. A central escape event in the sector gives an endpoint survival bound

The logarithm in \(V\) has the single-valued analytic branch \(\log r+i(\theta_0+b\log r+\xi)\), using the open angular strip in (2). Let \(\nu=\pi/A\) and \(\gamma=\nu(1+b^2)=2H(W)\). The map
\[
   \Phi(z)=\exp\!\left(\nu\big[(1-ib)\log z-i\theta_0\big]\right)
\]
is a conformal bijection from \(V\) onto the right half-plane. In fact its argument is \(\nu\xi\in(-\pi/2,\pi/2)\), and its log modulus is \(\nu[(1+b^2)\log r+b\theta_0+b\xi]\). If \(R>0\), the similarity \(z\mapsto R e^{ib\log R}z\) preserves \(V\) and multiplies \(\Phi\) by \(R^\gamma\).

Fix a compact interior ball \(K\subset V\). From \(z\in K\), the probability of hitting the central circular arc \(\{|\zeta|=R^\gamma,\ |\arg\zeta|\le\pi/6\}\) before any other boundary of the right half-disk is at least \(c_K R^{-\gamma}\) for all sufficiently large \(R\), starting the half-disk Brownian motion at \(\Phi(z)\). To see this, scale to radius one. The relevant harmonic function equals the Poisson extension on the whole disk of the selected arc indicator minus its reflection across the imaginary axis: by oddness it has boundary value zero on the diameter and is the desired harmonic measure on the right. Near zero it is \(c_0\operatorname{Re}w+O(|w|^2)\), with \(c_0>0\) by the first Fourier coefficient of the boundary data. The points \(w=\Phi(z)/R^\gamma\) have real part at least a fixed positive constant times \(R^{-\gamma}\), and modulus \(O_K(R^{-\gamma})\). This proves the uniform lower bound.

Conformal invariance of stopped planar Brownian harmonic measure transfers the arc event back to \(V\), by killing on the boundary of the preimage of the half-disk. No comparison of conformal Brownian clocks is made. The preimage of the central unit arc is a compact subset of \(V\). The preimage of the radius-\(R^\gamma\) arc is its scale-rotate image, so around each such hit point there is a Euclidean ball of radius \(c_1 R\) contained in \(V\). After the hit, an independent standard Brownian motion has a fixed positive chance to stay in that ball for an additional time \(R^2\), by scaling and strong Markov. No upper bound on the time already spent reaching the arc is required: survival for \(R^2\) *after* the arc implies total survival for at least \(R^2\). Consequently
\[
             \inf_{z\in K}\mathbb P_z(T_V>R^2)\ge c_2 R^{-\gamma}.
\tag{3}
\]

For every fixed \(x\in W\) there is a deterministic time \(t_0>0\) with \(\mathbb P_x(T_W>t_0,\ B_{t_0}\in K)>0\). For example, join \(x\) to the interior of \(K\) by a polygonal path whose compact image lies in connected open \(W\), and use the positive Brownian probability of staying in a small tube about this path and ending in \(K\). Equivalently this follows by strict positivity of the killed heat kernel on connected domains. By the Markov property at \(t_0\), \(V\subset W\) and (3) imply (1) for \(t=R^2\), since a lower bound on survival beyond \(t_0+R^2\) is also one beyond \(R^2\).

Finally, for each \(p<H(W)\), the finite moment gives \(\mathbb P_x(T_W>t)\le \mathbb E_x[T_W^p]t^{-p}\). Together with (1) this gives the claimed logarithmic exponent. For the comparison, choose \(H(W)<q<H(U)\); dividing the bound (1) by the Markov upper bound at power \(q\) for \(U\) gives at least a positive constant times \(t^{q-H(W)}\). A separate Schlicht normalization is immaterial to all these conclusions, since scaling a domain multiplies the exit time by a positive constant.

## Reviewed companion from the December campaign

# K1381 independent targeted audit GROUP with K1397 (not a second ranked result). The unrestricted Schlicht domain gives two different logarithmic survival powers and hence tests why the spiral-like conjecture's hypothesis matters; it does not contradict the positive result for spiral-like domains. BBM's 2020/2021 question is primary prior; Markowsky–McDonald May 2026 widening wedges address finite critical moments, not this oscillation. The alternating radial wide half-plane/narrow pi/4 wedge construction is checked: tube cost exp(-Cr²) to a wide annulus with r²=o(log R), half-plane survival lower r/sqrt R minus exponentially small escape, narrow sector contained in translated wedge up to sqrt R/log R, fourth-power harmonic measure plus exp(-c log²R) disk survival. Fixed conformal-radius normalization does not change powers. Attach as support, no second count. See [bbm-schlicht-exit-tail-oscillation](supporting/bbm-schlicht-exit-tail-oscillation.md).
