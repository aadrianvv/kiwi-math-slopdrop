# Small negative curvature still forces uniformly hyperbolic weighted graphs to be rough intervals

Companion to [the rough interval note](doubling-hyperbolic-rough-interval.md). This is a genuine real-weight stability statement, not an appeal to the discrete curvature gap of simple graphs. The threshold is qualitative at the final marked-limit step.

**Theorem.** Fix \(0<\eta\le1/2\), \(\Lambda\ge1\), and \(\delta\ge0\). There exist \(\varepsilon_0>0\) and \(C<\infty\), depending only on those parameters, as follows. Let \(P\) be an irreducible reversible Markov kernel on a finite or countable set, with \(P(x,y)\ge\eta\) for every positive off-diagonal entry. Let its reversible measure be scaled into \([\Lambda^{-1},\Lambda]\). Use the combinatorial distance of the undirected support graph, with unit-edge realization, assumed to have \(\delta\)-thin triangles. If \(Q=(I+P)/2\) obeys
\[
  W_1(Q_x,Q_y)\le 1+\varepsilon_0\quad(x\sim y),
\]
then the rough-interval and geodesic-spine conclusions of the preceding note hold with additive bound \(C\). In particular all sphere sizes are bounded, the measure doubles, and the half-lazy walk has a uniform \(O(n)\) rootwise second moment. Additional diagonal holding in \(P\) is allowed. No conclusion with a curvature-independent parameter or without a hyperbolicity bound is asserted.

## 1. Quantitative growth on one mesoscopic scale

Here only symmetry of the off-diagonal support is required. Write \(L=P-I\) and assume \(W_1(Q_x,Q_y)\le1+\varepsilon\) along every edge. For all real \(R\ge0\),
\[
 |B(o,R)|\le \binom{\lfloor R\rfloor+b}{b}\le(1+R)^b,\qquad
 b=\left\lfloor\frac{2+2\varepsilon R}{\eta}\right\rfloor-2. \tag{1}
\]
This adapts [Ding–Liu–Zhou, Proposition 3.1 and Theorem 2.1](https://arxiv.org/html/2612.15157v1); the adjustment is the exact accumulated curvature loss in the selection induction.

For \(A\ne\varnothing\) in \(S(x,\ell)\) put \(F=d(\cdot,A)\) and \(U(A,x,\ell)=LF(x)-2\varepsilon\ell\). If along an edge \(F(u)-F(v)=1\), dual Lipschitz comparison gives \(LF(v)\ge LF(u)-2\varepsilon\), since \(Q=I+L/2\). Claim that \(U>1-k\eta\) implies \(|A|\le \binom{\ell+j}{j}\) with \(j=\max(0,k-4)\) for \(k\ge1\). If \(\ell=0\) this is immediate. If \(k\le4\) and there were two targets, two rooted shortest paths to them fork at a vertex \(v\) after at most \(\ell\) steps. Distance to \(A\) decreases by one along all these path edges. Hence \(LF(v)\ge LF(x)-2\varepsilon\ell>1-4\eta\). At the fork it is at most \(1-4\eta\), since two distinct outgoing neighbours have difference -1 and all other differences are at most +1.

For \(k>4\), take a neighbour \(z\) of \(x\) on a shortest path to \(A\) and split \(A=A_+\sqcup A_-\) by whether \(d(z,a)=\ell-1\). In the nonempty \(A_+\) branch, the depth drops by one. At \(z\), distance to \(A_+\) agrees with \(F\), but is no smaller elsewhere, so its Laplacian at \(z\) is at least \(LF(x)-2\varepsilon\). Thus \(U(A_+,z,\ell-1)\ge U(A,x,\ell)\) and the induction at \((\ell-1,k)\) applies. If \(A_-\) is nonempty, distance to \(A_-\) agrees with \(F\) at \(x\) and is larger by at least 1 at \(z\), hence its Laplacian at \(x\) increases by at least \(\eta\). Induction at \((\ell,k-1)\) applies. Add via Pascal. Finally \(LF(x)\ge-1\), so use the same \(k=\lfloor(2+2\varepsilon R)/\eta\rfloor+1\) for every integer \(\ell\le R\) and sum over spheres. This proves (1).

Set \(\Delta=\max(1,\lceil\delta\rceil)\), \(E=\lceil 2/\eta\rceil\). Take an integer \(R_0\ge1\) so large that \(a=E\log(1+R_0)/R_0 < \log(2)/(4\Delta)\). If \(\varepsilon\le\eta/(4R_0)\), (1) gives a uniform radius-\(R_0\) size bound \(M_0=(1+R_0)^E\). Covering an \((r+s)\)-ball by \(s\)-balls centered in its \(r\)-ball (using a geodesic) and iterating yields
\[
  |B(o,r)|\le M_0^{\lceil r/R_0\rceil}\le\exp(a(r+R_0)).
\]
In the projected stopped-chain argument of the preceding note, the upper bound on the number of short-path edges can now be \(M(r+2J_0)=\exp(a(r+2J_0+R_0))\), \(J_0=4\Delta+4\). The required inequality
\[
 r/2-2\Delta-J_0
 \le \Delta\lceil\log_2 M(r+2J_0)\rceil+1
\]
is impossible for large enough fixed \(r\), since the coefficient of \(r\) on the right is \(<1/4\). This gives a uniform ambient BFS bag diameter \(B(\eta,\delta)\) for the entire near-flat range used so far. The radius-\(R_0\) argument is necessary here to get an arbitrarily small *linear exponential rate*, rather than using the depth-dependent exponent in (1) for all radii at once.

## 2. Weighted marked stability and diffusion

For a fixed \(B,\eta,\Lambda\) there exist \(\varepsilon_*>0\) and finite \(L_*\) for which three components of the complement of any set \(S\) of diameter at most \(B\) cannot each reach distance \(L_*\) from \(S\). If no such pair existed, choose a sequence with \(W_1(Q_x,Q_y)\le1+1/j\), and three arms each of depth at least \(j\). Mark \(S\) and the first-step labels as in the preceding note. Pass to the rooted graph limit with those marks. There is a uniform degree bound \(\lfloor1/\eta\rfloor\), and a further diagonal subsequence makes the finitely many kernel entries and the measures on each ball converge. The support persists by \(\eta>0\), stochasticity passes by bounded degree, and \(m(x)P(x,y)=m(y)P(y,x)\) passes with the same positive measure bounds. Wasserstein cost for the bounded one-step supports is continuous in the two finite vectors, whose graph distance costs stabilize. The limit therefore has nonnegative curvature. Each long-arm first step gives a separate infinite component of the complement of the marked set, exactly as witnessed by the impossibility of a finite connecting path avoiding that set. Each one has infinite measure since the lower measure bound persists. Apply [Hua–Münch, Theorem 3.14](https://arxiv.org/pdf/2105.11887#page=13), with conductances \(m(x)P(x,y)\) and combinatorial metric; the Laplacian condition follows from \(Q\)-contraction on edge-saturating Lipschitz tests. This is a contradiction.

Choose \(\varepsilon_0=\min(\varepsilon_*,\eta/(4R_0))\) with the bag bound of §1. The layering quotient is a tree with no three arms of length \(L_*\); hence it lies within distance \(L_*\) of a path. Run the exact additive lift from §3 of the preceding note. This proves the rough interval and the uniform sphere bound. Counting and measure volume doubling follow by measure comparison. The same rooted-geodesic pair proof yields Poincaré (conductances of \(Q\) are at least \(\eta/(2\Lambda)\) on edges). The reversible, uniformly elliptic, holding kernel \(Q\) now satisfies [Delmotte, Theorem 1.7](https://ems.press/journals/rmi/articles/5107); its heat kernel has the Gaussian upper estimate. Summing \(k^2 e^{-c k^2/n}\) using the uniform sphere bound and \(m(B(o,\sqrt n))\gtrsim\sqrt n\) gives \(O(n)\). If the eccentricity of \(o\) is smaller than \(\sqrt n\), the bound holds without the estimate. We do not apply the nonnegative-curvature martingale argument verbatim to \(\varepsilon_0>0\); it is the doubling/Poincaré conclusion that licenses the weighted Gaussian route.

For a simple example of a genuinely negative edge within this scope, weight the integer path edge \(0\)--\(1\) by \(1+\tau\) and all others by one, and use normalized conductance transition. The reference measure is comparable to one after scaling, and the edge \(-1\)--\(0\) has negative curvature, tested by \(f(j)=j\): \(Qf(0)-Qf(-1)=1+\tau/[2(2+\tau)]\). All Wasserstein distances along edges are at most \(1+\tau/(2+\tau)\) by comparison to the unweighted half-lazy laws, moving only neighbour mass at 0 and 1, so genuine slightly negative kernels fit for arbitrarily small \(\tau\). This example only demonstrates scope, not priority for the path.

Priority boundary: (1) is the explicit finite-scale perturbation of Ding–Liu–Zhou's argument; the marked limit uses the existing salami theorem. The combined structural and diffusive stability under a fixed thinness bound is not asserted for general negatively curved graphs. A targeted search did not locate the exact combined statement; no priority is certified.


The positive lower measure condition is relevant even at zero curvature for the rough-interval conclusion. On a three-ray star choose probability \(1/3\) along each edge out of its centre, and, at every noncentral vertex, probability \(2/3\) toward the centre and \(1/3\) away from it. The reversible measure is proportional to \(2^{-d(o,x)}\), so all three ends have finite measure. The half-lazy kernel has curvature zero: across any edge of a tree the exact cost is the sum of absolute masses across cuts; for adjacent \(x,y\), this gives \(W_1(Q_x,Q_y)=2-P(x,y)-P(y,x)=1\) in this example. The uniform ellipticity and \(\delta=0\) alone therefore do not force a rough interval, although this particular graph still has bounded sphere sizes.

This is the symmetric normalized variant of the already published [Hua–Münch Example 6.1 and Lemma 6.1](https://arxiv.org/pdf/2105.11887#page=20), which in fact keep one arm of infinite measure (their total jump rate is constantly two, so their rates normalize to the same Markov setting). No novelty is claimed for the measure counterexample.
