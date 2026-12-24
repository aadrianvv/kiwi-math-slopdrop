# Full oscillation of synchronous reflected Brownian separation outside every ellipse

Research candidate, 19 Dec 2026.

**Theorem.** Let \(K\) be a closed nondegenerate ellipse, including a disc, and let \(X,Y\) be normally reflected planar Brownian motions in the same exterior \(E=\mathbb R^2\setminus \operatorname{int}K\), driven by the same Brownian noise. For every fixed distinct pair of starts in \(E\), almost surely the particles never meet at finite time and
\[
   \liminf_{t\to\infty}|Y_t-X_t|=0,\qquad
   \limsup_{t\to\infty}|Y_t-X_t|=\infty .                    \tag{1}
\]
In fact the conformal martingale clock of the pair defined below is almost surely infinite.

**Exact priority and scope.** The positive-limsup question for a disc was [Burdzy's Problem 5(ii), PDF p. 3](https://sites.math.washington.edu/~burdzy/open.pdf#page=3), equivalently the negative answer to [Burdzy–Chen–Jones, Problem 2.6](https://arxiv.org/abs/math/0501486). This older question is already resolved. [Peter Master's readable proof, 28 Nov 2026](https://raw.githubusercontent.com/pmaster/math-notes/101fab9d85ecdf9f53dde420d40aee1db8dd37e4/notes/synchronous-reflection-exterior-disc/README.md), shared with [Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/33027), proved almost sure positive limsup outside discs **and ellipses** by the same global complex conformal martingale and Brownian time change used below. The disc was [verified in Lean on 29 Nov](https://github.com/lefttosolve2/open-math-agents/pull/48795), with the same harmonic difference in [the standalone source, lines 952–969](https://github.com/pmaster/math-notes/blob/51db7a0749e73a946da9d92ced34f2d72a4a4fba/notes/synchronous-reflection-exterior-disc/Nonconvergence.lean#L952-L969); [the 3 Dec shorter Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/141998) concerns the same statement. Finite nonmeeting in the disc already follows from [Cranston–Le Jan, 1989, §2, Theorem 2](https://www.numdam.org/item/AIHPB_1989__25_2_99_0.pdf#page=9) and from Master's nonvanishing time-change argument in both domains. The new assertion here is the divergence of that clock and therefore the two limits in (1), not the formerly open positive-limsup claim, the conformal coordinate, or finite nonmeeting. There is no bounded-domain conclusion about Burdzy's distinct Problem 5(i).

## 1. Master's martingale and the separation estimates

After translation and rotation let the semiaxes be \(a+b,a-b\) with \(a>b\ge0\). The conformal map \(f(\zeta)=a\zeta+b/\zeta\) maps \(|\zeta|\ge1\) bijectively to \(E\): circles of radius \(r\) map to nested ellipses of semiaxes \(ar+b/r,ar-b/r\), both strictly increasing for \(r\ge1\). Its difference formula gives
\[
  (a-b)|\zeta-\eta|\le|f(\zeta)-f(\eta)|\le(a+b)|\zeta-\eta|.
\]
It is injective and has nonzero derivative on a neighborhood of the closed exterior circle, since the same difference identity applies on \(|\zeta|>\sqrt{b/a}\). Define the holomorphic \(S\) on a neighborhood of \(E\) by \(S(f(\zeta))=a/\zeta+b\zeta\), and put \(h(z)=z+\overline{S(z)}\). With the invertible real-linear map \(T(u)=au+b\bar u\), this gives
\[
   h(f(\zeta))=T\!\left(\zeta+1/\bar\zeta\right).
\]
The inner expression maps \(re^{i\theta}\) to \((r+r^{-1})e^{i\theta}\), so it is injective for \(r\ge1\) and its radial derivative is zero at \(r=1\). Conformality takes the radial direction to the boundary normal, hence \(\partial_n h=0\) on \(\partial K\). Also \(h\) is coordinatewise harmonic. These are precisely Master's coordinates.

Writing \(R=|y-x|\), the difference formula and the singular values \(a-b,a+b\) of \(T\) give constants \(C,c,C_0>0\) depending only on the ellipse with
\[
  |h(y)-h(x)|\le CR,\qquad |h(y)-h(x)|\ge cR-C_0.       \tag{2}
\]
For the lower bound apply the reverse triangle inequality to the inner expression and use \(|1/\bar\zeta|,|1/\bar\eta|\le1\). Moreover, for every \(\delta>0\) there is a uniform positive lower bound for \(|h(y)-h(x)|\) on \(R\ge\delta\). When one preimage radius is \(\ge2\), the difference of the reciprocal terms has magnitude \(|\zeta-\eta|/(|\zeta\eta|)\le|\zeta-\eta|/2\), and otherwise use injectivity on the compact set of pairs with both radii \(\le2\) and physical separation \(\ge\delta\).

Use the normal Skorokhod equations and the strong solutions for smooth domains, for example [Saisho's theorem](https://doi.org/10.1007/BF00699100). Itô's formula, including both separate normal-reflection terms, gives for \(M_t=h(Y_t)-h(X_t)\)
\[
 dM_t=\overline{S'(Y_t)-S'(X_t)}\,d\overline{B_t},\qquad
 A_t=\int_0^t |S'(Y_u)-S'(X_u)|^2\,du.
\]
Thus \(M_t=M_0+W_{A_t}\) for a standard planar Brownian motion on an extension if the clock terminates; conjugated complex multiplication gives scalar quadratic variation in both coordinates and zero cross-variation. Planar Brownian motion does not hit the fixed point \(-M_0\ne0\) at any finite clock time. In particular there is no finite meeting. On \(A_\infty<\infty\), \(M_t\) converges to a *nonzero* finite limit. In the unit-disc case the equivalent real logarithmic coordinate is \(\log|M_t|=\log|\bar d-d/(XY)|\), \(d=Y-X\). We do not need to stop or localize this logarithm in the oscillation argument.

## 2. Compact pair control for convex obstacles

For any compact set of starting pairs in \(E^2\) and any \(\epsilon>0\), there is a uniform positive probability that the pair has separation less than \(\epsilon\) after one unit of time. The following control proof works for a compact smoothly strictly convex planar obstacle.

First give a deterministic piecewise smooth common translation that sends the two starts into the open exterior without reflection. At a single boundary contact move briefly along its exterior unit normal. At two contacts use a vector having positive product with both exterior normals if they are not opposite. If the normals are opposite, a common nonzero vector tangent to both supports works by strict convexity: a supporting line meets the obstacle only at its contact point. These small moves preserve \(d=y-x\) and keep any originally interior point exterior. For pairs already nearer than \(\epsilon/2\) one may instead simply use the zero driver.

For nonzero \(d\), take \(e=d/|d|\), and take the support point \(p\in\partial K\) with exterior normal \(e\). At fixed \(d\), the open allowed positions of the first particle are \(\mathbb R^2\setminus (K\cup(K-d))\), which is path connected. If the compact convex sets meet, their union is star-shaped about a common point, and any radial ray from that point, once outside, stays outside and can be joined to others on a large circle. If they are disjoint, a line strictly separates them, and within each open half-plane containing its own obstacle, a point outside that obstacle can be joined to infinity along a ray in the half-plane avoiding the obstacle (take a direction parallel to the separating line and choose the side of the bounded interval cut by the parallel line). A point on the strict separating line can move along the line. In every case the path can be taken piecewise linear in the open set. Hence one can move without reflection to the pair \((p+\gamma e,p+(\gamma+|d|)e)\) for any \(\gamma>0\). Now drive straight in direction \(-e\). The first particle reaches \(p\) and is then pinned there by the regulator, while the other can be driven to \(p+\delta e\) for any chosen \(0<\delta<\min(\epsilon/2,|d|)\). It is strictly exterior throughout by the supporting half-space. Stop there. Reparametrize the whole control into one unit.

For clarity, the pathwise continuity needed to pass from this control to Brownian tubes follows directly from convexity and smoothness. Choose \(r>0\) small so that the two exterior unit normals at boundary points of distance at most \(r\) have dot product at least \(1/2\). On a time interval with driving oscillation at most \(\omega<r/4\), start at the first contact \(p_*\), if any, and temporarily stop at exit from \(B(p_*,r)\). At any contact up to this exit the displacement has nonpositive projection onto \(n(p_*)\) by the supporting half-space, whereas each normal increment has projection at least half the regulator increment. Projecting the Skorokhod identity gives regulator increment at most \(2\omega\) at contacts, hence everywhere up to the exit. The displacement is thus at most \(3\omega<r\), so there is no exit in the interval. A finite partition for any fixed continuous driver consequently bounds regulator totals uniformly for all drivers in a sufficiently small uniform neighborhood.

Precisely, let \(U,V\) be solutions, \(e_t\) the difference of their initial-point-plus-driver paths, \(\delta=\sup_t|e_t|\), and \(k_t=U_t-V_t-e_t\) the bounded-variation difference of the regulators. Smoothness of the compact boundary gives
\[
 (x-y)\cdot n(x)\le C_K |x-y|^2,\qquad x\in\partial K,\ y\in E .
\]
This follows locally from the quadratic lower bound on the normal height of the allowed side in a tangent-plane graph, uniformly by compactness, and away from the contact from \(|(x-y)\cdot n(x)|\le |x-y|\). Use it at the two reflection points and \(|e_t|\le\delta\); then
\[
 d|k_t|^2\le(4C_K|k_t|^2+4C_K\delta^2+2\delta)\,d(L_U+L_V).
\]
Since \(k_0=0\), Stieltjes Gronwall with the uniform regulator bounds proves uniform solution continuity at the selected deterministic controls, both in the starting point and the driver. Brownian motion has positive mass in any uniform tube around a piecewise smooth driver starting at zero. Each initial pair therefore has a neighborhood and an associated common tube of positive probability giving separation \(<\epsilon\) throughout that neighborhood at time one. A finite subcover gives the uniform positive probability on every compact set of starts.

## 3. Infinite martingale clock and oscillation

The first particle returns to \(\partial K\) at arbitrarily late times almost surely. Starting in the open exterior, before its next boundary hit it is unreflected planar Brownian motion, which almost surely hits the nonempty interior of \(K\) if unrestricted; if already on the boundary the hitting time is zero. Thus one can start successive stopping-time trials at contacts of \(X\), starting each at least one unit after the last. Fix an integer \(m\), and retain trials with separation \(\le m\) at their start. This selection uses only current or past information and both starting points of each retained trial belong to a fixed compact set because \(X\in\partial K\). By Section 2 and the strong Markov property for the common driver, each retained trial has conditional probability at least \(p(\epsilon,m)>0\) of ending with separation \(<\epsilon\). The windows are disjoint. Iterated conditioning bounds the probability that \(k\) successive retained trials all exist and fail by \((1-p(\epsilon,m))^k\). Apply this after any fixed trial index to see that infinitely many retained trials yield infinitely many successes almost surely. In particular eventual bounded separation implies \(\liminf_{t\to\infty}|Y_t-X_t|=0\) almost surely, by taking countable \(m\) and \(\epsilon\downarrow0\). We did not condition trial probabilities on future boundedness.

If \(A_\infty<\infty\), Section 1 gives convergence of \(M_t\) to a nonzero finite limit. The second bound in (2) forces eventual bounded separation, so Section 2 and the preceding stopping-time argument give arbitrarily late small separations. The first bound in (2) now gives a subsequence \(M_t\to0\), contradicting that limit. Therefore \(A_\infty=\infty\) almost surely. The clock is continuous, so its range after any finite time is a full unbounded interval. Standard planar Brownian recurrence and unboundedness now give \(\liminf|M_t|=0\) and \(\limsup|M_t|=\infty\). The first bound in (2) transfers infinite limsup, and the uniform lower bound on each \(R\ge\delta\) transfers zero liminf, proving (1).

Burdzy–Chen–Jones, Propositions 2.3–2.4, computed the zero excursion Lyapunov functional for these two exterior shapes but did not give the asserted oscillation. The argument here neither uses a positive physical-time rate of boundary local time nor gives a general exterior-domain classification.
