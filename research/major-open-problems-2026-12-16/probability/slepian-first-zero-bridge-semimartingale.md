# The first Slepian-zero bridge-like path is a continuous semimartingale

Research draft, 17 December 2026. Companion to [the endpoint singularity proof](slepian-first-zero-bridge-singularity.md).

Let \(B\) be standard Brownian motion, \(F=\inf\{t\ge0:B_{t+1}=B_t\}\), and \(X_u=B_{F+u}-B_F\), \(0\le u\le1\). **Claim:** \(X\) is a continuous semimartingale in its own usual completed right-continuous filtration, with quadratic variation \([X]_u=u\). This answers the semimartingale-status question noted on p. 2 of [Pitman–Tang (2015)](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-20/issue-none/The-Slepian-zero-set-and-Brownian-bridge-embedded-in-Brownian/10.1214/EJP.v20-3911.pdf#page=2). No Markov claim is made, and the semimartingale terminology is not a claim that \(F\) is a Brownian stopping time.

## 1. Reference law on one deterministic block

Fix \(0\le a<b=a+h\) with \(h<1\) and \(L=1-h\). Use the Brownian increments \(A_r=B_{a+r}-B_a,\ C_r=B_{a+1+r}-B_{a+1}\) for \(r\in[0,h]\). Set \(G=B_{a+1}-B_b\), \(D=B_{a+1}-B_a=A_h+G\), and let \(J_r=B_{b+r}-B_b-(r/L)G\), \(0\le r\le L\), be the bridge in the middle gap. Under the original law \(A,C,G,J\) are independent, with \(G\) a variance-\(L\) Gaussian and \(J\) a length-\(L\) zero-to-zero Brownian bridge. Thus the joint law of \(A,C,D,J\) is equivalent to the reference law with \(D\) standard normal independent of \(A,C,J\), all three paths retaining their original types. The reconstructed gap endpoint under the reference is \(G=D-A_h\); it is not independently resampled.

Under the reference law put \(U=(C-A)/\sqrt2,\ V=(C+A)/\sqrt2\), and let \(\tau\) be the first hit of zero by \(D/\sqrt2+U\); as in the singularity proof only \(0<\tau<h\) is used. Work with the reference probability restricted and normalized on this event, which depends only on \(D,U\). Conditional on
\[
 (D,\tau,V_\tau)=(d,t,v),\qquad 0<t<h,\ d\ne0,
\]
the pair of future increments \((U_{t+r}-U_t,V_{t+r}-V_t)_{0\le r\le h-t}\) consists of independent Brownian motions. They are independent of both pre-hit pieces and \(J\), conditional on these initial parameters. In fact the U assertion is strong Markov with \(D\) revealed initially; the V assertion follows by first fixing the independent time \(t\), then using Brownian conditional law given \(V_t=v\) and independent future increments. The pre-hit pieces are conditionally independent: \(U\) is a first-passage bridge after translating by \(d/\sqrt2\), while \(V\) is a scalar Brownian bridge from 0 to \(v\). The conditioning on \(V_\tau\) introduces no coupling between the conditioned pre-hit U and V laws because U and D determine \(\tau\), independently of V before that conditioning.

The window selected at \(a+t\) thus consists of three consecutive increments, with known conditional lengths \(h-t,L,t\):
1. \(A_{t+r}-A_t\) is standard Brownian motion. Its endpoint determines \(A_h\), because \(A_t=(v+d/\sqrt2)/\sqrt2\) was available initially.
2. \(J_r+(r/L)(d-A_h)\) is a Brownian bridge to a now-known endpoint, driven by the independent gap bridge.
3. \(C_r=(U_r+V_r)/\sqrt2\) over \(0\le r\le t\) is the sum of the two independent conditioned pre-hit paths, divided by \(\sqrt2\). Its offset in the window is \(d-A_t\).

In (3), writing \(y=|d|/\sqrt2\), the path \(U\) has the law of \(\operatorname{sgn}(d)(Z_r-y)\), where \(Z\) is the norm of a three-dimensional Brownian bridge from a fixed point of norm \(y\) to the origin. Indeed the killed-kernel formula in the singularity note gives the time reversal as a \(\mathrm{BES}(3)\) bridge from 0 to radius \(y\); the radial bridge from 0 has the same law conditional on any specified terminal vector of norm \(y\), by rotational invariance. Reversing that vector Brownian bridge gives the assertion. The independent scalar bridge \(V\) ends at \(v\).

Generate the three stages in this order, revealing \((d,t,v)\) initially and thereafter using the natural Brownian drivers of the current and past stages only. In particular, do not reveal the endpoint of stage 1 before it is traversed; only the lengths and the endpoints of stages 2 and 3 when their drivers start must be known. The window is adapted to this enlarged filtration.

## 2. The drifts are integrable through both bridge endpoints

For a scalar or vector Brownian bridge \(Y\) from \(x\) to \(z\) in time \(T>0\), the standard martingale-plus-drift realization has drift \((z-Y_r)/(T-r)\) before \(T\). Its absolute integral is finite a.s.: the expected norm is at most
\[
 |z-x|/T+C\sqrt{r(T-r)/T}/(T-r)
\]
at time \(r\), which is integrable. The martingale part has unit coordinate quadratic variations and extends to \(T\). These statements also hold conditionally on any finite prescribed initial and terminal values and positive duration.

For \(Z_r=|Y_r|\) in stage 3, the three-dimensional vector bridge from nonzero \(x\) to 0 avoids 0 before its endpoint, by absolute continuity on each proper initial segment relative to three-dimensional Brownian motion (points are polar). Itô's formula gives drift \(1/Z_r-Z_r/(T-r)\) and a martingale part with quadratic variation \(r\) before \(T\). The second drift term is integrable as above. For the first, the law of \(Y_r\) is a normal vector with arbitrary mean and scalar variance \(\sigma_r^2=r(T-r)/T\); uniformly in the mean,
\(\mathbb E|Y_r|^{-1}\le C/\sigma_r\). On the ball of radius \(\sigma_r\) this follows by bounding the density by \((2\pi\sigma_r^2)^{-3/2}\) and integrating \(1/|y|\), and outside by \(1/\sigma_r\). This bound is integrable in \(r\). Hence the radial bridge is a semimartingale through its endpoint, with its martingale part extending there. The martingale parts of the third-stage scalar and radial bridges have zero covariation by the independent drivers, so their sum divided by \(\sqrt2\) still has unit quadratic variation.

Therefore the stage concatenation is a continuous semimartingale on \([0,1]\) in the enlarged filtration. One may take the stage decompositions conditional on the initial parameters and localize the finite variation, without needing unconditional integrability in those parameters. Quadratic variation is elapsed time, including at the two stage boundaries by continuity. Stricker's filtration-shrinkage theorem yields the semimartingale assertion in the window's own filtration under this reference law.

## 3. Transfer to the first global Slepian-zero window

Use the disjoint intervals \((j/2,(j+1)/2)\), \(j\ge0\), which cover \(F\) almost surely because \(F\) is positive finite and at each deterministic boundary \(r\), \(S_r\) has a continuous law. On the event that \(F\) lies in a given interval \((a,b)\), it equals \(a+\tau\), as a path identity. Thus its conditional window law is absolutely continuous with respect to the reference window law just analyzed: the original three block variables and \(J\) are equivalent to the reference quadruple, and the additional event that \(F\) falls in this interval can only restrict the pushforward of its law with \(0<\tau<h\). It need not be expressible solely in the block variables for this domination. Stability of semimartingales under absolutely continuous probability changes on a finite horizon gives the claim for each block law; quadratic variation is inherited as well.

For completeness the countable mixture keeps the semimartingale property. Work on canonical continuous path space with law \(P\) of \(X\), a countable mixture of the conditional block laws \(P_i\) with positive weights. Each \(P_i\ll P\), so the usual augmentation of the natural filtration for \(P\) is contained in the corresponding augmentation for \(P_i\). For any sequence of elementary predictable integrands tending to zero in uniform norm, their stochastic sums converge to zero in \(P_i\)-probability for every \(i\), by the Bichteler–Dellacherie good-integrator criterion. Summing the probabilities over the countable mixture gives the same under \(P\), hence the canonical path is a semimartingale under \(P\). The assertion \([X]_u=u\) can likewise be checked on dyadic quadratic variations in probability for the countable block laws and then passed to the mixture.