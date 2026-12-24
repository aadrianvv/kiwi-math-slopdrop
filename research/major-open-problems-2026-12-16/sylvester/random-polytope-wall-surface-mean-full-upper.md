# Upper mean-scale surface loss: a localized flux bound and vertex-vacancy rate

Let \(K\subset\mathbb R^3\) and its boundary law have the hypotheses of [the exact near-mean upper-rate paper](random-polytope-wall-surface-mean-rate.md). Assume also the facetwise density interpolation hypothesis of [the deterministic flux result](random-polytope-wall-surface-tails.md): on one face-compatible vertex triangulation each wall density is at least the piecewise affine interpolation of its vertex values. Facetwise concavity is sufficient, including uniform surface sampling. Let \(\rho\) be the constant of (2) in that flux paper, and set \(\kappa=1/\rho\). Write \(X_n=n(V_2(K)-V_2(Q_n))\), \(M=\log n\), and use the stationary independent two-wall ideal block \(S_T\) as in the earlier upper-rate paper, with pressure \(\Lambda(\theta)\) per speed \(2T\) and upper rate \(I_+(x)\) for \(S_T/(2T)\).

**Theorem.** For any \(T_n\) with \(T_n/M\to\infty\), \(T_n/n\to0\), in both sampling models,
\[
       \lim_n M^{-1}\log\mathbb E[e^{\theta X_n};\ X_n\le T_n]
               =\Lambda(\theta)\qquad(0<\theta<\kappa).       \tag{48}
\]
If a maximizing vertex in the definition of \(\rho\) is simple (in particular, if \(K\) is simple), then the upper mean-scale rate is exact for every \(x>0\):
\[
 \lim_n M^{-1}\log\Pr(X_n>xM)=-J_+(x),\qquad
 J_+(x)=\inf_{0\le y\le x}\{I_+(y)+\kappa(x-y)\}
       =\sup_{0\le\theta<\kappa}\{\theta x-\Lambda(\theta)\}. \tag{49}
\]
The term \(\kappa(x-y)\) is a small physical cap at the optimal vertex, adding to the independent ideal bulk loss. This is the upper-tail statement; for \(x\le m\) its rate is zero. It coexists with the distinct lower vertex-shock rate of the [full lower-rate paper](random-polytope-wall-surface-mean-full-lower.md).

In particular, under the same sharpness condition, the **untruncated** positive pressure equals \(\Lambda\) throughout each model's own open bounded domain \(0<\theta<\Theta_F\) from [the positive-domain theorem](random-polytope-wall-surface-upper-moment-domain.md), since \(\Theta_F\le\kappa\). The two domains still differ (e.g. for uniform surface sampling). Equation (48) is what permits upper-tail conclusions beyond slopes accessible to the untruncated positive moment. No claim is made at the critical pressure arguments. For nonsimple maximizing vertices with no sharp cap, (48) holds as stated, but (49) is not asserted outside supporting slopes of the ideal rate in \((0,\kappa)\).

## 1. Ideal local efficiency and its moment range

Use the transverse wedge \(W\) and attainable set \(C_u\) of [the common-domain proof](random-polytope-wall-surface-upper-common-domain.md), with unit rays \(r_1,r_2\). For the ideal half from \(v\) along edge \(F\), let \(a_i(u)\) be the length missing from the old ray \(i\) before \(C_u\) meets it. These are nonnegative and at most \(h_i(u)\), the two one-wall scalar hull deficits. Truncating the wedge beyond these intercepts, the normalized angular integration equals one half of the transverse perimeter decrease, as in §1 of the common-domain proof. The new arc has length at least \(|a_1r_1-a_2r_2|\). This is \(|a_1\nu_1+a_2\nu_2|\) for the corresponding old wall normals: in the orthogonal cross-plane, the outward normals to the two rays are obtained by opposite quarter-turns, so their scalar product is the negative of that of the rays. The endpoint case \(a_i=0\) is interpreted by continuity (a zero ray intercept at the apex already fills the cone).

By the definition of \(\rho\), using weights supported just on these two incident facets at \(v\),
\[
 \tfrac12(a_1+a_2-|a_1r_1-a_2r_2|)
       \le \rho[g_1(v)a_1+g_2(v)a_2]
       \le \rho[g_1(v)h_1(u)+g_2(v)h_2(u)] .
\]
Integrating in \(u\) bounds the ideal block by a sum of independent single-wall losses with precisely these coefficients. The scalar log-area vacancy estimate (42) in the common-domain paper gives their moments at parameters strictly below their respective intensities \(g_i(v)\). Therefore
\[
                   \log\mathbb E e^{\theta S_T}=O_\theta(T+1),
                              \qquad 0<\theta<\kappa.        \tag{50}
\]
The same bound holds for every truncated set of angles. In particular \(\Lambda\) is finite and continuous inside the indicated interval. The older upper-tail FKG/association argument gives the ideal upper rate and its pressure duality throughout that interval, now using (50) at a slightly higher parameter in the tail integration.

## 2. A spatially weighted exterior surface comparison

Keep the good radial events and the \(u_0=n^{-1/2}M\) guard grid of the previous upper papers. Take the small fixed parameter \(0<\delta<1/12\) and a large separation \(R\). In the adaptive seam selection, choose one common left cut \(A_v\in[n^{-1/2+\delta},n^{-1/2+2\delta}]\) and one common right cut \(B_v\in[n^{-2\delta},n^{-\delta}]\) **for all halves incident to each vertex**. Use the same log grid from \(u_0\) on their shared cut bands, which are well inside all their intervals for large \(n\). Summing those finitely many halves' guards, the original averaging argument finds the two seams with \(O_{\delta,R}(1)\) good-event loss at each vertex. The number of deterministic cut vectors remains polynomial in \(M\). Core boxes are the old two-wall rectangles with \(A_v\le x\le B_v\), and the corresponding core integration intervals \([R A_v,B_v/R]\). The same disjointness and intensity comparison apply.

Fix a cut vector. Choose a spatial Lipschitz function \(0\le\chi\le1\) on \(K\) with:
* \(\chi=1\) in each ball of radius \(c_0 A_v/2\) about \(v\), and its near-vertex support contained in radius \(c_0 A_v\);
* its far-from-vertices support only at points with \(|x-v|\ge D_0 B_v\) for every \(v\), and \(\chi=1\) where every \(|x-v|\ge2D_0 B_v\);
* zero elsewhere and \(\operatorname{Lip}\chi=O(1/A_{\min})\).

Take \(c_0>0\) sufficiently small depending on vertex charts, \(D_0\) a sufficiently large geometric constant, and \(R\) larger still. Such a cutoff follows by summing disjoint smooth near-vertex ramps and multiplying the smooth away-from-each-vertex ramps; near and far supports are disjoint. The core input boxes lie in the zero annuli. For all good-event exterior missing fibers both old-boundary endpoints have \(\chi=1\): for \(u<u_0\) use the \(O_\beta(u_0)\) vertex balls; for \(u_0\le u\le A_v/R\) and \(R B_v\le u\le L_F/2\) use (45) of the common-domain paper. Preimages are uniformly \(o(u)\) from axial position \(u\), so lie in the first region or the far region, respectively. In the latter range they are away from all other vertices, including the opposite endpoint, by a fixed distance when outside the neighborhood of \(v\). The seams are still accounted separately.

Let \(Q\subset K\) be a full-dimensional realized hull on the good event. For almost every projection fiber which meets \(Q\), pair the two \(K\) endpoints with the corresponding \(Q\) endpoints in their order along the line. The difference between the two sums of \(\chi\) is at least minus \(\operatorname{Lip}\chi\) times the lost fiber length, since the \(Q\) interval is nested. On a missing fiber the difference is nonnegative, and is 2 on every retained exterior missing fiber. The weighted projection area formula sums boundary endpoint values with the absolute normal Jacobian; integrate over fibers and then all planes. The lost lengths integrate to \(\operatorname{Vol}_3(K\setminus Q)\) by Fubini, and the mean planar Jacobian is \(1/2\). With the \(V_2\) Kubota factor 2 this gives the **unscaled** exterior contribution bound
\[
 \Delta_{\rm ext}\le
       \frac12\left(\int_{\partial K}\chi\,dS-\int_{\partial Q}\chi\,dS\right)
                    +\operatorname{Lip}\chi\,\operatorname{Vol}_3(K\setminus Q).
                                                               \tag{51}
\]
The absence of retained exterior use on some planes causes no problem: in those planes missing fibers still contribute nonnegatively and the same possible negative term is bounded by the lost lengths.

Let \(z\) be the Lipschitz vector field in §3 of the deterministic flux paper: \(|z|\le1\) and \(z\cdot\nu_H\ge1-2\rho g_H\) along each old wall. Apply its flux argument to \(\chi z\), with no change of the common boundary terms. It gives
\[
 \frac12\left(\int_{\partial K}\chi-\int_{\partial Q}\chi\right)
 \le \rho\int_{\partial K\setminus Q}\chi\,d\mu
        +C(1+\operatorname{Lip}\chi)\operatorname{Vol}_3(K\setminus Q).
\]
On \(U(Q)=O(M/n)\), the deterministic volume remainder in the flux paper is \(O((M/n)^{3/2})\). Thus after multiplying by \(n\) the error here and in (51) is \(O(M^{3/2}n^{-\delta})=o(1)\). The event \(U(Q)\le L_0 M/n\) can be included among the good events with failure \(e^{-K M}\) for any prescribed \(K\), by the global vacancy-grid bound and increasing \(L_0\). This proves the sharp local inequality
\[
               n\Delta_{\rm ext}\le
                    \rho n\int_{\partial K\setminus Q}\chi\,d\mu+o(1). \tag{52}
\]

## 3. Independent vacancy in the cutoff support

We need an exterior envelope for the right side of (52) with the same small logarithmic entropy as before. Near \(v\), the support on each wall is covered by its fixed affine corner-box charts of sizes \(O(A_v)\), all outside the core inputs: take \(c_0\) small enough (depending only on the finite charts) so these boxes fit inside the ball \(A_v/2\). They have \(n\)-times area \(O(n^{4\delta})\) and their own local wall hulls are sufficient to upper-bound missing wall area there.

In the far region construct an auxiliary polygon \(H_{\mathbf B}\) in each wall \(H\) by truncating all its vertices \(v\) with fixed-direction corner cuts at distances comparable to \(B_v\). More explicitly choose a linear coordinate \(\ell_{v,H}\) with \(\ell_{v,H}(v)=0\), comparable to \(|x-v|\) on the pointed wall corner, and cut at \(\ell_{v,H}=C_{\mathrm{tr}}B_v\); choose \(C_{\mathrm{tr}}\) so each cut removes the ball of radius \(2B_v\) in the wall. This polygon is disjoint from all core inputs. The far support is inside \(H_{\mathbf B}\), at perpendicular distance at least \(c B_{\min}\) from its artificial cuts, by large choice of \(D_0\). The remaining original edge pieces and new artificial edges have minimum length \(c B_{\min}\), with uniformly nondegenerate fixed corner angles. All \(H_{\mathbf B}\) contain one common fixed interior disk in that wall.

Use the hull \(P_H\) of only the wall samples in \(H_{\mathbf B}\). Let \(\ell_n=\sqrt{L_0M/n}\). Except with probability \(O(e^{-cL_0M})\), each vertex of \(H_{\mathbf B}\) has a sample within \(\ell_n\), since \(\ell_n\ll B_{\min}\) and its corner contains a sector of area comparable to \(\ell_n^2\). Thus \(d_H(H_{\mathbf B},P_H)\le\ell_n\). The support-function bound (or homothetic inclusion from the common disk) gives that every point at distance \(>C\ell_n\) from the polygon boundary is in \(P_H\). On the far support only the original edge can be this close, since its distances from artificial cuts are much larger than \(\ell_n\). Its axial position \(u\) from an edge endpoint \(v\), when measured on the nearer half, is at least \(cD_0 B_v\) if its depth from the old edge is \(O(\ell_n)\).

For those original edge portions use the two lower real bracket strips on that wall over its log cells of the usual fixed ratio. The strip positions are safely beyond the artificial cuts, by \(u\ge cD_0 B_v\), and stay away from the opposite corner; they lie in \(H_{\mathbf B}\) up through the small normal thickness needed. With failure \(O(M e^{-cL_0M})\) there are bracket points of depth at most \(C L_0 M/(n u)\) in every such cell. Their interpolation gives a point of \(P_H\) on the transverse line at depth at most that value. A point on that same transverse line at depth \(C'\ell_n\) for sufficiently large fixed \(C'\) is deep enough inside all sides of \(H_{\mathbf B}\) to belong to \(P_H\) (other old sides and artificial cuts are at distance \(\gg\ell_n\)). By convexity the whole interval between belongs to \(P_H\). Thus missing wall points in far support are confined to original-edge strips of depth at most \(C L_0 M/(n u)\). This supplies the thinner independent envelope than using a Hausdorff strip alone.

Cover each such half strip by a deterministic affine rectangle beginning at \(c'D_0 B_v\), ending at the midpoint, and having depth \(C L_0 M/(n B_v)\), decreasing \(c'\) to cover the selected support range. Its \(n\)-times area is at most \(C M n^{2\delta}\); it is outside all core boxes. On the good event a point in the far support absent from \(Q\) is absent from \(P_H\), and now lies in a listed thin box; it is therefore missed by the hull of that box's samples alone. Let \(U_{\rm out}\) be the mass of the union over these thin boxes and near-vertex boxes of the parts missed by their respective local wall hulls. Then on the good event the weighted integral in (52) is \(\le U_{\rm out}\). The choice of \(H_{\mathbf B}\) and its auxiliary hull was only used to ensure the thin support; no conditioning on its success is retained in the exterior distribution. The resulting envelope depends solely on samples outside all core boxes.

For the Poisson law the same localized two-dimensional staircase grid as §2 of the common-domain proof now gives
\[
 \Pr(n U_{\rm out}>s)
 \le \exp\{C_\eta\delta M+O_{\eta,\beta,R,L_0}(\log M+1)
                                   -(1-\eta)s\}.              \tag{53}
\]
Indeed every box has side product multiplied by \(n\) at most \(n^{4\delta}\) times a fixed logarithmic polynomial, so the two multiplicative grids, each with its thin-strip discarded \(O(1/n)\) area, have \(O_\eta(\delta M)+O(\log M+1)\) levels. Reflections for affine caps and unioning over boxes and walls cost only a fixed factor on the relative approximation. The bound is uniform over cut vectors. Consequently \(\rho n U_{\rm out}\) has log moment \(O_\theta(\delta M)+O(\log M+1)\) for every \(\theta<\kappa\), independent of the core inputs.

## 4. Truncated pressure and the count sandwich

For each \(t<\kappa\),
\[
               \log\mathbb E[e^{tX_n}; X_n\le T_n]=O_t(M).     \tag{54}
\]
On \(U(Q_n)\) sufficiently small use the global deterministic flux inequality \(\Delta\le(\rho+\eta)U\) with \(t(\rho+\eta)<1\), followed by the full wall vacancy grid. On larger \(U\), the probability is \(e^{-\Omega(n)}\) while the truncated test is at most \(e^{tT_n}=e^{o(n)}\). Thus a good-event complement of probability \(e^{-K M}\), \(K\) arbitrarily large, can be removed from a small-\(\theta\) **truncated** moment by Hölder at a higher \(t<\kappa\). This step avoids an invalid use of the untruncated moment beyond its macroscopic domain.

Now use the seam/core comparison of §§2–3 of the earlier upper-rate paper, without changing its core programs, independently coupling ideal lower-density rectangles and conditioning away useful ideal far-left points. Replace only the exterior envelope by \(\rho n U_{\rm out}\). Equation (53) gives its independent moment, and (50) gives the perturbed core ideal moment at larger \(\theta(1+O(\gamma))/(1-\epsilon)<\kappa\). The weighted exterior term (52) excludes low-guard failures and loses \(o(1)\). Sum over the polynomial cut vector choices, and take the same parameter limits. To remove excluded angles \(X_n-X_{n,\beta}\le C\omega_\beta nU_n\), use Hölder at a fixed \(p>1\) with \(p\theta<\kappa\), keeping the original indicator \(X_n\le T_n\) on the retained-angle moment (so its exceptional-set control still follows from (54)), then \(\beta\downarrow0\) to make the angle moment cost \(O(\omega_\beta M)\), and \(p\downarrow1\). These steps prove the upper half of (48). On the good event every component is an upper bound and the cutoff indicator can be dropped when using the independent dominating envelope; on its complement (54) is essential.

For the lower half, the useful-left comparison (14) from the earlier paper gives an independent-core lower bound on the actual score when the actual useful left zones are empty. Use (50) at a slightly larger parameter to discard all bad ideal or real outcomes as before. The additional bad event \(X_n>T_n\) has superexponentially small probability on scale \(M\): \(\Delta\le U/(2g_*)\) and the full wall vacancy grid give \(\Pr(X_n>T_n)\le \exp(C M-c T_n)\). Its coupled ideal exponential expectation is negligible by Hölder and (50). This establishes (48) in Poisson size.

To transfer the **truncated** moment, use common independent locations and Poisson means \(n_\pm=n(1\pm\tau_n^{1/4})\), where \(\tau_n=T_n/n\); their count failures have probability \(\exp[-\Omega(n\sqrt{\tau_n})]\), negligible even multiplied by \(e^{O(T_n)}\). On the good count inequalities the scores decrease with increasing count. For the upper moment compare to the lower-count Poisson test truncated at \(C T_n\) for a fixed sufficiently large \(C\). If its score exceeds \(C T_n\), bound the original truncated test by \(e^{\theta T_n}\) and use the Poisson score tail \(\exp(C_1M-c C T_n)\). For the lower moment compare the upper-count Poisson test truncated at \(T_n/C\) to the iid test truncated at \(T_n\). If the iid score exceeds \(T_n\), use \(e^{\theta T_n/C}\) and the iid score tail \(\exp(C_1M-cT_n)\). Those global score tails are the full wall vacancy bounds, valid in both models. Choose \(C\) to make the two errors negligible, and apply the Poisson (48) to these constant-multiple cutoffs. The normalizations \(n/n_\pm\to1\), \(\log n_\pm/M\to1\), and multiplicative changes in \(\theta\) squeeze by continuity inside the open pressure interval. This proves (48) for fixed size, rather than assuming monotonicity of the truncated test itself.

## 5. Add a sharp small vertex cap: the complete upper rate

Assume a simple maximizing vertex in the definition of \(\rho\). For any \(\eta>0\), the cap construction in §4 of the deterministic flux paper provides a fixed tangent truncation direction there with asymptotic old-wall-cost / surface-gain ratio \(\le\kappa+\eta\). For fixed \(s>0\), choose its depth \(h\asymp\sqrt{M/n}\) so the surface loss of the deterministically truncated body \(P_h\) is \(sM/n\). Its wall vacancy cost is \(\le(\kappa+\eta+o(1))sM\) in Poisson size. Its cap lies in a ball of radius \(C h\) at that vertex. In every retained plane nearly all this cap's projected loss is on the old radial endpoint regions, disjoint from the central portions used in the ideal-core lower bound. More explicitly:
* Any point of \(\pi_E K\setminus\pi_E P_h\) has all its preimages in the removed cap, so is within \(C h\) of the projected vertex. Because \(P_h\) contains a homothetic inner copy with radial deficit \(O(h)\), the corresponding old projected radial boundary point is also within \(C_\beta h\) of that vertex. If its visible edge did not contain the vertex, the selected exposing margin \(b\ge\beta\) and the vertex's fixed positive distance from that edge line would force a positive support slack, a contradiction for large \(n\). If the visible edge does contain it, \(J\ge\beta\) puts the axial position within \(C_\beta h\) of that endpoint. Thus the loss cannot overlap the ideal-core interval \([R A,B/R]\), whose lower endpoint is much larger than \(h\).
* Discarding non-retained planes loses at most \(C\omega_\beta U(P_h)\) of the cap's intrinsic deficit, by projection of the two missed boundary fiber endpoints (or the one-end inequality). Its retained normalized contribution is at least \(s-O_\rho(\omega_\beta s)\).

Force this cap vacancy, implying \(Q_n\subset P_h\). The cap is disjoint from all core inputs around the vertices, so it can be imposed together with the old absence of useful far-left points in the independent-core **lower** comparison. The union vacancy's probability is at least the product of the two factors, by the Poisson void formula even if they overlap. Thus the cap's retained contribution adds to the lower ideal comparison before exponentiating or bounding tails. Its proof may discard the old coupled bad events, by choosing exponential error rate larger than the fixed target tail rate.

For any \(0\le y\le x\), use the ideal lower comparison at threshold slightly above \(y\) (or a small positive one if \(y=0\)) and the cap at \(s>x-y\) arbitrarily close to \(x-y\). Density, core, angle and vacancy slacks can all be sent to zero in the fixed-parameter order of the earlier proof. Taking \(\eta\downarrow0\) and continuity of \(I_+\), this yields
\[
     \liminf M^{-1}\log\Pr(X_n>xM)
                           \ge -[I_+(y)+\kappa(x-y)] .
\]
The case \(s=0\) is just the original lower comparison, or follows by shrinking a positive cap. Optimize over \(y\). The upper bound follows from (48) by Chernoff at every \(0<\theta<\kappa\), paying the superexponentially rare event \(X_n>T_n\). The infimal convolution \(J_+\) in (49) is convex, finite and nondecreasing; its conjugate for \(0\le\theta\le\kappa\) is \(\Lambda(\theta)\) (at \(\kappa\) interpreted by increasing limits) and is infinite for \(\theta>\kappa\). This follows by separating the \(y\) and \(x-y\) optimizations; the finite-support dual identity for \(I_+\) is given by the usual tail-integration grid and (50), and its limit at \(\kappa\) by monotone interchange of the suprema. Supporting slopes, or convex biconjugation, give the equality in (49). This proves (49) in Poisson size. Independent Poisson count monotonicity and continuity of \(J_+\) give the same fixed-size result; unlike the moment, for a strict tail no truncation-order complication is needed.

Finally, the availability of arbitrarily small caps with asymptotic cost/deficit \(\kappa\) gives \(\Theta_F\le\kappa\) for either \(F(u)=u\) or \(F(u)=-\log(1-u)\), since \(F(u)/u\to1\) at zero. At \(\theta<\Theta_F\) the global positive moment at a slightly higher parameter is bounded on scale \(M\) by the positive-domain paper, so the untruncated-vs-truncated difference at \(T_n\) is negligible by Hölder and the surface tail bound. This proves the stated full **open** bounded pressure-domain assertion for such a simple maximizing vertex. \(\square\)

**Scope.** The weighted endpoint pairing localizes *new* surface cost, unlike the unweighted two-endpoint inequality alone. The sharp upper rate in (49) requires a genuinely attaining small cap; the interpolation-only flux bound does not supply it at a nonsimple optimizer. No claim is made for nonsimple sharp rates without that extra information. The ideal angular pressure can be finite strictly above \(\kappa\) when the worst edge wedge efficiency is smaller than the best vertex efficiency, in which case (49) has a linear large-\(x\) continuation of slope \(\kappa\). The compact arguments here concern fixed \(x\) on the mean scale, not a simultaneous limit \(x=x_n\to\infty\).

**Equivalent missing-mass truncation and cube illustration.** Formula (48) also holds when the test is truncated by \(U(Q_n)\le u_n\), \(u_n\to0\), \(nu_n/M\to\infty\). For the upper comparison use \(X_n\le Cnu_n\) deterministically on that mass event for large \(n\). For the lower compare the \(X_n\le cnu_n\) test with small fixed \(c>0\): the discarded \(U(Q_n)>u_n\) contribution is at most \(e^{\theta c n u_n}\exp(CM-c_1nu_n)\), negligible when \(c\theta<c_1\) by the vacancy bound. On a unit uniform cube the vertex efficiency is \(3-\sqrt3\), while each ideal edge wedge has efficiency \(3(1-1/\sqrt2)<3-\sqrt3\). Thus the exact upper rate from (49) is linear for all sufficiently large fixed \(x\), of slope \(1/(3-\sqrt3)\), even though the Poisson untruncated positive moment already diverges on the log scale above \(1/3\), and the fixed-size pressure has \(\Theta_{\rm fixed}\le\log 2\). This distinguishes a local moderate-size vertex cap from catastrophic macroscopic moment contributions.
