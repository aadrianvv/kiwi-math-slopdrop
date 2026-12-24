# Finite Poisson Brownian paths converge locally to interlacements, with sharp rates

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed. Erhard–Martínez–Poisat, [Brownian Paths Homogeneously Distributed in Space, Open Question (3), PDF p.6](https://arxiv.org/pdf/1311.2907v2#page=6) (preprint 2013, published 2017), ask for a rigorous relation of their finite-time path model to random interlacements. Erhard–Poisat [2016, Remark 1.3(4), printed p.420](https://alea.math.cnrs.fr/articles/v13/13-17.pdf#page=4) specify the long-time/dilute regime \(t\to\infty,\ \lambda t=\alpha\), fixed sausage radius; their equation (1.3) gives the interlacement power law in the separation. We prove the local trajectory law in that regime and determine precisely when the full interlacement coefficient survives simultaneous growth of time and separation. This is not a critical percolation convergence assertion.

Use Brownian motion with generator \(\tfrac12\Delta\). Its heat kernel is \(p_s(x,y)=(2\pi s)^{-d/2}e^{-|x-y|^2/(2s)}\), and \(e_K\) is the equilibrium measure for \(G=\int_0^\infty p_s\,ds\); write \(c_K=e_K(K)\). Brownian interlacements have intensity \(\alpha\nu\) in [Sznitman's normalization, Theorem 2.2](https://ethz.ch/content/dam/ethz/special-interest/math/department/Research/Research_Groups/Sznitman/Publications/2013_scalinglimits.pdf#page=9), so the mean number of whole interlacement trajectories hitting \(K\) is \(\alpha c_K\).

**Local theorem.** Fix \(d\ge3\), \(\alpha>0\), and compact \(K\subset\mathbb R^d\) with \(c_K>0\). Start a Poisson cloud of independent Brownian paths at Lebesgue intensity \(\alpha/t\) and run each path for exactly \(t\). For each path hitting \(K\), record the oriented continuous path from its first to its last visit to \(K\), including the excursions in between, with its duration but no absolute time. Compare this finite point measure of marks with the same marks from Brownian interlacements at level \(\alpha\). Their total variation distance has sharp order
\[
 \begin{cases}
 t^{-1/2},&d=3,\\
 (\log t)/t,&d=4,\\
 1/t,&d\ge5.
 \end{cases}
\]
The same upper bounds hold for the occupied sets in any fixed compact observation window, after any fixed sausage radius \(r\ge0\) is attached to the paths. In fact the coupling controls all marked records in that window simultaneously, and the upper bound for a finite interval of intensity levels follows by adding independent Poisson level labels. In \(d=1,2\) this unconditioned \(\alpha/t\) scaling instead gives a locally empty limit. The classical nontrivial interlacement limit here is in \(d\ge3\).

**Two-window theorem.** For fixed compact nonpolar \(K_1,K_2\subset\mathbb R^d\), \(d\ge3\), let \(I_1,I_2\) indicate a hit of \(K_1\) and \(R\theta+K_2\) by the finite cloud, respectively, for a unit vector \(\theta\). Set \(c_i=c_{K_i}\). Uniformly as \(t,R\to\infty\) with \(\theta\) arbitrary,
\[
 R^{d-2}\operatorname{Cov}(I_1,I_2)
 =2\alpha e^{-\alpha(c_1+c_2)}c_1c_2(2\pi)^{-d/2}\,\mathcal H_d(t/R^2)+o(1),\quad
 \mathcal H_d(\ell)=\int_0^\ell(1-u/\ell)u^{-d/2}e^{-1/(2u)}\,du. \tag{1}
\]
Here \(\mathcal H_d(0)=0\) and \(\mathcal H_d(\infty)=\int_0^\infty u^{-d/2}e^{-1/(2u)}du\). Hitting the two targets by radius-\(r\) sausages is the same assertion with each \(K_i\) replaced by its closed \(r\)-neighborhood. Thus the sequential dilute-then-large-distance reading of (1.3) of the 2016 paper is correct; the displayed power law with the unrestricted joint reading of its two limits is false (take \(t/R^2\to0\)). A finite strictly positive \(t/R^2\) produces a strictly smaller positive coefficient than in interlacements. All statements fix the dimension and target shapes.

## 1. Exact last-exit splitting and local path coupling

Let \(H_K\) be first hit, \(L_K\) the last hit at a nonnegative time, set \(L_K=0\) if there is no hit, and put
\[
 h_K(x)=P_x(H_K<\infty),\qquad q_K(t,x)=P_x(H_K\le t),\qquad F_K(t)=\int q_K(t,x)\,dx.
\]
We use the classical last-exit and path laws as stated in [Sznitman, (2.2) and the disintegration preceding (2.10)](https://ethz.ch/content/dam/ethz/special-interest/math/department/Research/Research_Groups/Sznitman/Publications/2013_scalinglimits.pdf#page=10):
\[
 P_x(L_K\in ds,B_{L_K}\in dz,\ L_K>0)=p_s(x,z)\,ds\,e_K(dz). \tag{2}
\]
Given \(L_K=s>0,B_s=z\), the path up to \(s\) is the Brownian bridge from \(x\) to \(z\) of duration \(s\). The past statement follows from (2) by the Markov property at arbitrary deterministic times \(0<s_1<\cdots<s_k<s\): the cylinder density is the product of consecutive transition densities times \(p_{s-s_k}(x_k,z)\), divided by \(p_s(x,z)\), and continuous paths are determined by rational-time evaluations. No stopping-time property of \(L_K\) is used. Upon integrating over \(dx\), reversing that bridge gives standard Brownian motion from \(z\) up to \(s\) because the symmetric Gaussian transition densities telescope after disintegrating its endpoint. In particular, under the integrated last-exit law, \(s\in(0,t]\) has Lebesgue intensity \(ds\), independently of the endpoint-disintegrated Brownian mark of variable length \(s\).

There is no contribution from a lone visit at time zero under \(dx\): its integrated probability is at most \(\int_K(1-P_\varepsilon{\bf1}_K(x))dx\to0\) by strong continuity of the heat semigroup. Thus \(h_K=G e_K\) Lebesgue-a.e., \(P_s h_K(z)=P_z(L_K>s)\) for \(s>0\), and
\[
 A_K(t):=\int P_x(H_K\le t<L_K)\,dx
       =\int h_K(x)q_K(t,x)\,dx,\qquad F_K(t)=t c_K+A_K(t). \tag{3}
\]
For the middle equality reverse the segment of length \(t\) using the symmetry of the stationary Lebesgue path measure; given its terminal position, the reversed length-\(t\) segment has the Brownian law, and the post-\(t\) Brownian future is independent with hitting chance \(h_K\) almost everywhere. The last equality uses (2) and the null lone-visit exception.

For mark measurability, take the ambient Polish state space \([0,\infty)\times C([0,1],\mathbb R^d)\), with the normalized parametrization of a mark of duration \(\ell\) as \(u\mapsto w(\ell u)\); for \(\ell=0\) the function is constant. First and last visits to a compact set on a bounded continuous time interval are measurable (on rational-ended subintervals a hit is the condition that the continuous distance has minimum zero). For the infinite horizons one exhausts by bounded intervals; transience makes the last visit finite on paths that hit \(K\). Thus the recipes define finite Poisson random measures, including multiplicities, on one common mark space.

To couple, independently extend every finite Brownian path past \(t\). Split the Poisson cloud of paths that hit \(K\) by whether \(0<L_K\le t\) or \(L_K>t\). The first part, by (2) after integrating starting positions, is a Poisson process of parameters \((s,z,W)\) of intensity
\[
 (\alpha/t)\,{\bf1}_{(0,t]}(s)\,ds\,e_K(dz)P_z(dW).
\]
Here \(W\) is the backwards Brownian segment, extended independently beyond \(s\) using the Brownian Markov law; this extension is only a coupling device, not recovery of the actual past. Its finite-model mark is the reversal of \(W\) from time zero through its last visit to \(K\) at or before \(s\). Match it to the reversal of \(W\) through its full last visit to \(K\).

The matched full marks have exactly the Brownian interlacement law. Indeed the \(K\)-chart of \(\nu\), recentered at the first hit, has future law \(e_K(dz)P_z\). For an arbitrary compact \(K\), this also follows from Sznitman's ball chart (2.3), (2.5): use a ball \(B\) with \(K\subset\operatorname{int}B\), start its future by \(e_B(dy)P_y\), and use the strong Markov property at the first hit of \(K\). The last \(K\)-hit distribution under \(e_B(dy)P_y\) is \(G e_B(z)e_K(dz)=e_K(dz)\) by (2), since \(G e_B=1\) inside \(B\). Time reversal of \(\nu\), [Sznitman (2.16)](https://ethz.ch/content/dam/ethz/special-interest/math/department/Research/Research_Groups/Sznitman/Publications/2013_scalinglimits.pdf#page=11), identifies its first \(K\)-hit distribution with that last-hit distribution and identifies the reversal of the forward cropped mark with the same marked law. In the ball computation a possible zero-duration visit to \(K\) under \(e_B\) cannot be at starting time, since \(\partial B\cap K=\emptyset\).

The second part of the finite cloud has mean \(\alpha A_K(t)/t\). The expected number of discrepancies among paired marks is at most \(\alpha D_K(t)/t\), where
\[
 D_K(t)=\int_0^t ds\int e_K(dz)P_s h_K(z).
\]
By symmetry of \(p_s\) and (2),
\[
 D_K(t)=\int h_K(x)\left(\int_0^t ds\int p_s(x,z)e_K(dz)\right)dx\le A_K(t).
\]
Consequently the probability the entire marked configuration differs is at most \(2\alpha A_K(t)/t\). Independent level labels in \([0,\alpha]\) give agreement at all those levels on the same good event. Moreover, the zero-mark probabilities give the lower bound
\[
 d_{\rm TV}\ \ge e^{-\alpha c_K}\big(1-e^{-\alpha A_K(t)/t}\big). \tag{4}
\]
For an occupied set query in a compact window \(D\) and radius \(r\), use \(K=\{x:\operatorname{dist}(x,D)\le r\}\); the marked records retain all path points relevant to \(D\). Polar windows for the unsausaged model contain no path hits almost surely by (2)–(3), so agree trivially. For \(d=1,2\), take a ball \(U\) with the target window (thickened if needed) inside \(U\). The integrated expected occupation of \(U\) over \([0,2t]\) is \(2t|U|\). After a hit by \(t\), the next length-\(t\) expected occupation is uniformly at least \(c_U\sqrt t\) for \(d=1\) or \(c_U\log t\) for \(d=2\), by the Gaussian lower bound from a bounded starting point and the strong Markov property. Hence \(F_K(t)=o(t)\), and the Poisson count tends to zero.

## 2. The endpoint surplus and sharpness of the rate

The following asymptotics for the expected sausage volume are classical; see Port, [Asymptotic Expansions for the Expected Volume of a Stable Sausage, Ann. Probab. 1990](https://www.jstor.org/stable/i313011), with the Brownian case obtained under its corresponding Gaussian normalization. We give a short direct derivation of the specific orders and constants needed in the coupling:
\[
 A_K(t)\sim
 \begin{cases}
 4(2\pi)^{-3/2}c_K^2\sqrt t,& d=3,\\
 (2\pi)^{-2}c_K^2\log t,& d=4,\\
 \displaystyle\int h_K(x)^2dx,& d\ge5 .
 \end{cases} \tag{5}
\]
First \(F_K(t)\le C_K(1+t)\): by Fubini it is the expected volume of \(\bigcup_{s\le t}(K-B_s)\), and subadditivity over the unit-length time pieces reduces this to the finite \(d\)-th moment of the maximal displacement over one unit. By the potential representation and the Gaussian bound,
\[
 \sup_z P_s h_K(z)\le C_K(1+s)^{1-d/2},\quad
 P_s h_K(z)\sim \frac{(2\pi)^{-d/2}c_K}{d/2-1}s^{1-d/2}
 \quad\text{uniformly for }z\in K .
\]
The first bound uses \(h_K\le1\) for \(s\le1\), and \(\int_s^\infty p_v(z,y)dv\) otherwise. The second follows since \(y,z\) are in a bounded set. This proves the \(d=3,4\) equivalents in (5) for \(D_K(t)\).

Write \(E(t)=A_K(t)-D_K(t)=\int h_K(x)P_x(H_K\le t<L_K)dx\). Fix \(0<\eta\le1/2\); the part \(H_K\le(1-\eta)t\) is at most \(C_K(1+\eta t)^{1-d/2}A_K(t)\) by applying the strong Markov property at \(H_K\) and the last-visit bound. For the late part drop the return condition; stationarity and symmetry of \(p_{(1-\eta)t}\) give the bound
\[
 \int P_{(1-\eta)t}h_K(y)q_K(\eta t,y)dy
 \le C_K t^{1-d/2}(1+\eta t),
\]
with the constant uniform in \(0<\eta\le1/2\) for \(t\ge2\). At \(\eta=1/2\), absorb the early term using \(A_K=D_K+E\), obtaining \(A_K=O(\sqrt t)\) in \(d=3\) and \(O(\log t)\) in \(d=4\). In \(d=4\), the late term is \(O(1)\) and the early term is \(o(\log t)\); in \(d=3\), divide by \(\sqrt t\), send \(t\to\infty\) at fixed \(\eta\) and then \(\eta\downarrow0\). In both cases \(E=o(D_K)\). For \(d\ge5\), simply use \(q_K(t,x)\uparrow h_K(x)\) in (3). The squared hitting function is integrable because \(h_K(x)=O_K(|x|^{2-d})\) at infinity, and the integral is positive for \(c_K>0\). Equations (4)–(5) finish sharpness. The new assertion is the trajectory coupling and its sharp total variation order, not the old expected-volume expansion.

## 3. Exact diffusive separation crossover

In this section write \(K'_2=R\theta+K_2\) and \(K'_1=K_1\), with notation \(e_i,h_i,q_i,H_i,L_i\) for \(K'_i\) and \(F_i,A_i,D_i\) as above. Large \(R\) makes the targets disjoint. Write \(\mathcal J=\int P_x(H_1\le t,H_2\le t)dx\). For \(i\ne j\), let \(U_{ij}\) be the integrated probability of hitting \(i\) by \(t\) and then hitting \(j\) between that first \(i\)-hit and \(t\). The two events cover both-hit paths and both hold only if the first-hit order continues to an alternating third hit. The strong Markov property at the first hit and the subsequent opposite hit gives
\[
 0\le U_{12}+U_{21}-\mathcal J
 \le (F_1(t)+F_2(t))\sup_{K'_1}h_2\sup_{K'_2}h_1
 =O((t+1)R^{4-2d}). \tag{6}
\]
Both suprema are \(O(R^{2-d})\) by the explicit Green kernel away from the targets; all constants are independent of \(\theta\).

There is an exact first-hit comparison on \([0,t]\times K'_i\): the measure \(M_i(ds,dz)=\int P_x(H_i\in ds,B_{H_i}\in dz,H_i\le t)\,dx\) is \(ds\,e_i(dz)+\mathcal E_i\) with \(\mathcal E_i\ge0\) of total mass \(A_i(t)\). Indeed reversal of the length-\(t\) paths under Lebesgue initial measure converts last hits within the finite segment to first hits. For the part whose global last hit already occurred by \(t\), (2) gives \(ds\,e_i\) after reversal of the time coordinate; all additional finite-segment hits come from the event contributing \(A_i(t)\). The strong Markov property at \(H_i\) now gives
\[
 U_{ij}=\int_0^t ds\int e_i(dz)\,q_j(t-s,z)
             +O(A_i(t)R^{2-d}).
\]
For \(z\in K'_i\), equation (2) for the second target writes
\[
 q_j(v,z)=\int_0^v ds\int p_s(z,y)e_j(dy)+P_z(H_j\le v<L_j).
\]
The integral over \(v\in[0,t]\) of the final term is at most
\[
 P_z(H_j\le t)\sup_{y\in K'_j}E_y[L_j\wedge t]
 \le C R^{2-d}\int_0^t(1+s)^{1-d/2}ds=o(tR^{2-d}).
\]
The first inequality conditions at \(H_j\): the Lebesgue length of \(v\) with \(H_j\le v<L_j\) is no larger than that truncated last-visit duration after the hit. This does not condition at the non-stopping last time. All the estimates are uniform in \(R\) and \(\theta\), and (5) makes \(A_i(t)=o(t)\). Therefore, from (6) and Tonelli,
\[
 \frac{\mathcal J}{t}
 =2\int e_1(dz)\int e_2(dy)\int_0^t (1-s/t)p_s(z,y)\,ds
       +o(R^{2-d}) .
\]
The error is uniform in the joint limit. After \(s=R^2u\), uniformly over \(y,z,\theta\) the squared scaled distance is \(1+O(R^{-1})\); the scaled kernel is dominated by \(C u^{-d/2}e^{-1/(8u)}\), integrable on \(0<u<\infty\) for \(d\ge3\). Put the factor \((1-u/(t/R^2))_+\) on that whole interval, bounded by one, to obtain the integral \(\mathcal H_d\) with uniform \(o(1)\).

Finally marked-Poisson avoidance gives
\[
 \operatorname{Cov}(I_1,I_2)
 =\exp\!\big[-\alpha(F_1(t)+F_2(t))/t\big]\,
      \big(\exp[\alpha\mathcal J/t]-1\big).
\]
Here \(F_i(t)/t\to c_i\) by (3) and \(\mathcal J/t=O(R^{2-d})\) by the previous bound. Substitution proves (1). The function \(\mathcal H_d\) is continuous and strictly increasing on \((0,\infty)\) by the positive kernel, with the asserted distinct endpoint constants. This resolves the difference between the fixed-window interlacement limit and a growing-separation limit.

## Literature positioning

Sznitman (2013) constructs Brownian interlacements and their reversibility, and Port (1990) gives the expected-volume correction. Neither import states this deterministic-horizon Poisson Brownian marked coupling or its joint time–separation crossover. See also Bowen, [Finitary random interlacements and the Gaboriau–Lyons problem](https://arxiv.org/abs/1707.09573), for the related but distinct discrete geometric-lifetime approximation. Mu–Sapozhnikov [2024, §4](https://link.springer.com/article/10.1007/s00440-024-01315-y) describe exact local Brownian interlacement bridges inside the already infinite model. The 2016 Erhard–Poisat remark correctly identifies the natural intensity scale and the sequential capacity interaction; it does not provide the simultaneous crossover. A focused literature search did not locate the same deterministic-horizon marked total variation theorem or the crossover formula.
