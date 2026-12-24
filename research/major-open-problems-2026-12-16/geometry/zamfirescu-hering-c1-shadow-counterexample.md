# A smooth convex body with no almost-flat finite shadows: Hering's problem

Research proof, 18 December 2026. Not externally refereed.

**Original question.** In [Zamfirescu, *On Two Conjectures of Franz Hering About Convex Surfaces*, DCG 6 (1991), pp. 171–180, Problem 1 p. 179](https://link.springer.com/content/pdf/10.1007/BF02574683.pdf#page=9), “smooth” means \(C^1\), as the abstract makes explicit. The question is whether Hering's 1986 Conjecture 2 holds in that class: for every \(\varepsilon>0\), find an exterior viewpoint \(x\) at distance at most \(1\) from \(K\) and a hyperplane \(H\) with
\[
 \max_{y\in\Sigma_K(x)}d(y,H)<\varepsilon d(x,H),\qquad
 \Sigma_K(x)=\{y\in K:\operatorname{aff}\{x,y\}\cap\operatorname{int}K=\varnothing\}.
\]
The bound on viewpoint distance is part of the question as used in the paper (p. 171). Its §3 credits Bárány's earlier nonsmooth negative example and proves a positive result at a finite elliptic point, in particular for \(C^2\) bodies. Here the smooth question has a negative answer in dimensions at least four.

**Theorem.** For every \(d\ge4\) and \(0<\gamma<1\) there is an explicit convex body \(K\subset\mathbb R^d\) with \(C^{1,\gamma}\) boundary such that for some \(c>0\),
\[
       \max_{y\in\Sigma_K(x)}d(y,H)\ \ge\ c\,d(x,H)
       \qquad (0<d(x,K)\le1)
\]
for every affine hyperplane \(H\). The same body works with \(1\) replaced by any fixed finite upper bound, with the constant allowed to depend on that bound. No counterexample in dimension three or assertion of strict convexity is made.

## 1. Convex meridian, with straight intervals on every scale

Put \(\rho=2^{-1/\gamma}\in(0,1/2)\), and let \(C\) be the distribution function of the symmetric two-branch Cantor probability on \([0,1]\), retaining the left and right subintervals of length \(\rho\) times the parent length at each step and assigning them equal masses. Set
\[
 \theta(a)=\tfrac{\pi}{2}C(a),\qquad
 r(a)=\int_0^a\cos\theta(v)\,dv,\qquad s(a)=\int_a^1\sin\theta(v)\,dv.
\]
The quarter-meridian \(p(a)=(r(a),s(a))\) is a unit-speed \(C^{1,\gamma}\) arc from \((0,b)\) to \((b,0)\); the two endpoint radii agree by the symmetry \(C(1-a)=1-C(a)\). Indeed \(C\) is \(\gamma\)-Hölder: an interval of length between \(\rho^{j+1}\) and \(\rho^j\) meets only boundedly many stage-\(j\) intervals (their lengths and minimum spacing are comparable to \(\rho^j\)), each of mass \(2^{-j}\). On \(0<r<b\) the arc is the graph \(s=g(r)\) of a concave decreasing function since \(g'(r)=-\tan\theta(a)\). Write \(l(r)=-g'(r)>0\), \(F(r)=b-g(r)\). At the top pole,
\[
 l(r)\asymp r^\gamma\quad(r\downarrow0),\qquad
             0\le F(r)\le r l(r).                                      \tag{1}
\]
In fact \(C(\rho^j)=2^{-j}\) gives \(C(a)\asymp a^\gamma\) near zero, \(r(a)\asymp a\), and \(F\) is convex. Interchanging axes gives the same estimates at the other pole.

Each parameter interval \(I\subset[0,1]\) of length \(h>0\) contains a subinterval of length at least \(c_\rho h\) on which \(C\) is constant. To see this, choose a generation with \(\rho^j\le h/4<\rho^{j-1}\). If no retained interval meets the central half of \(I\), that half lies in a gap. Otherwise a retained interval meeting the central half lies inside \(I\), and its removed middle interval has length \((1-2\rho)\rho^j>(1-2\rho)\rho h/4\). Shortening the subinterval by a fixed factor, if needed, gives an interior straight segment of the meridian. This property passes to any local tangential graph coordinate of the arc: projection onto a tangent direction is bi-Lipschitz with constants tending to \(1\) as the tangent variation decreases. It passes across a pole after reflecting the meridian in the corresponding axis, by taking a subinterval on one side of at least half the available parameter length.

Split \(\mathbb R^d=\mathbb R^k\oplus\mathbb R^m\) with \(k,m\ge2\), and put
\[
          K=\{(X,Y): |X|\le b,\quad |Y|\le g(|X|)\}.
\]
This is a convex body: the meridian subgraph is convex and coordinatewise downward closed in the positive quadrant, so the triangle inequality for the two radii gives convexity. At mixed radii its outer normal has radial components \((A,B)=(\sin\theta,\cos\theta)\) and equals \((AX/|X|,BY/|Y|)\). The boundary is \(C^{1,\gamma}\), also at the poles. Near the top pole \(F'\) is \(\gamma\)-Hölder, \(F'(0)=0\), and \(F(|X|)\) is \(C^{1,\gamma}\). For the last assertion compare radial derivatives and use, for \(0<r=|X|\le |X'|\), the bound \(r^\gamma|X/r-X'/|X'||\le 2|X-X'|^\gamma\) up to an absolute constant. The equation \(|Y|=b-F(|X|)\) solves smoothly in a nonzero radial coordinate of \(Y\) as a function of the other coordinates and \(F(|X|)\). The bottom pole is symmetric.

## 2. Shadows at distances bounded away from zero

Independent orthogonal rotations in the two factors place the viewpoint at \(x=(Re,Se')\) with \(R,S\ge0\). Its nearest point lies in the same positive meridian plane, written \(p_0=(r_0,s_0)\), by radial minimization (or invariance and uniqueness of the projection when a viewpoint coordinate is zero). In meridian notation \(x=p_0+tn_0\), \(t=d(x,K)\), with \(n_0\) the outward unit normal. We identify this two-plane with \(\mathbb R^2\). Let \(u=X\cdot e,v=Y\cdot e'\). For a fixed mixed meridian pair \((r,s)\) with outer normal \((A,B)\), the projected points of the shadow with these radii are precisely
\[
 \frac{AR}{r}u+\frac{BS}{s}v=Ar+Bs,\qquad (u,v)\in[-r,r]\times[-s,s].
                                                                       \tag{2}
\]
Indeed a boundary point lies in the shadow precisely when its unique supporting hyperplane contains \(x\). For the converse to the obvious implication, separate the line through the point and \(x\) from the open convex interior; the separating functional must be constant on the line and support at the point. All indicated projections are realized, since both factors have dimension at least two, with arbitrary transverse spherical coordinates at each fixed projection.

Suppose by contradiction the ratio in the theorem tends to zero along \(x_j,H_j\), where \(d(x_j,H_j)>0\) (otherwise the inequality is automatic). Rotate the pairs as above, pass to \(x_j\to x\), and first suppose \(t_j\to t>0\). The hyperplanes have bounded offsets when represented by signed affine functions with unit gradients: for any shadow point \(y_j\), the ratio assumption gives \(d(x_j,H_j)\le |x_j-y_j|+o(1)d(x_j,H_j)\), hence boundedness. Such points exist by (2) and the strict inequality in the next sentence, which applies to any exterior viewpoint. Thus the affine functions have a subsequential limit, also with unit gradient, and this limit must vanish at every shadow point of \(x\) that is approximated by shadow points of \(x_j\).

At the nearest meridian point to \(x\), \(n_0\cdot(x-p_0)=t>0\); by continuity there is an open arc of mixed meridian points with \(AR+BS>Ar+Bs>0\). On that arc (2) meets the open rectangle in a nonempty line segment. Every point of that open segment, and every transverse lift of it, persists along \(x_j\to x\) by solving the equation in one nonzero coordinate and continuously choosing the lift. The limiting affine function vanishes on each such lift. Independent transverse variations at one interior projection force its unit gradient to lie in the meridian plane. Thus its zero set there is a single line. But within the open arc choose a nontrivial straight subarc of the meridian. There \(l=A/B>0\) and \(s+l r\) are constant. If \(R,S>0\), the slope of (2) changes because \(s/r\) strictly decreases. If \(R=0\), the line is \(v=s(s+l r)/S\), varying with \(s\); if \(S=0\), it is \(u=r(r+s/l)/R\), varying with \(r\). In no case can one line contain all these open segments. This excludes every limit of positive viewpoint distance.

## 3. A necessary scale for almost-flat hyperplanes near the boundary

We now suppress sequence subscripts, assume \(t\to0\) and pass to \(p_0\to p_*\). Let \(\varepsilon\to0\) bound the ratios. Use an affine function with value \(1\) at \(x\) and absolute value at most \(\varepsilon\) on the shadow. Average its two transverse reflections (and their composition) fixing the meridian plane; these fix \(x\) and preserve the shadow. The resulting affine function \(\ell\) has the same bounds, and gradient \(q=(q_r,q_s)\) in the plane. Set \(Q=tq\). We will show
\[
                          Q\longrightarrow n_*/2,                       \tag{3}
\]
where \(n_*\) is the meridian normal at \(p_*\).

If \(p_*\) is mixed, write \(n_0=(A_0,B_0)\), \(\alpha_0=A_0R/r_0\), \(\beta_0=B_0S/s_0\). At \(p_0\) the reduction \((u,v)=(r_0-\xi,s_0-\zeta)\) is permitted by (2) provided \(\alpha_0\xi+\beta_0\zeta=t\), \(0\le\xi\le2r_0,\ 0\le\zeta\le2s_0\). In particular use the \(s\)-only reduction \(\zeta=t/\beta_0\) and compare it to the reduction allocating \(D=\min(t/2,\alpha_0 r_0)\) of this budget to the first coordinate. Both are feasible for small \(t\). Their affine values differ by at most \(2\varepsilon\), and the first differs from \(\ell(x)\) by \(1+O(\varepsilon)\). Hence
\[
 Q\cdot n_0+Q_s/\beta_0=1+O(\varepsilon),\qquad
 \frac{D}{t}(Q_r/\alpha_0-Q_s/\beta_0)=O(\varepsilon).                    \tag{4}
\]
Here \(D/t=1/2\) eventually, and \((\alpha_0,\beta_0)\to n_*\). More generally whenever \(D/t\) is bounded below and \((\alpha_0,\beta_0)\to n_*\), (4) gives \(Q=(\alpha_0,\beta_0)\kappa+o(1)\) with \(\kappa=Q_s/\beta_0\) and \((1+n_0\cdot(\alpha_0,\beta_0))\kappa=1+o(1)\). Thus \(\kappa\to1/2\).

At a pole interchange axes if necessary to take \(p_*=(0,b)\). If \(r_0>0\) and \(t/(r_0l(r_0))\) stays bounded, the same two reductions are feasible and satisfy \(D/t\ge c>0\): \(\alpha_0r_0/t\ge A_0 r_0/t\), with \(A_0\sim l(r_0)\). Also
\[
 \alpha_0=A_0(1+tA_0/r_0)\sim l(r_0)\to0,\qquad
 \beta_0=B_0(1+tB_0/s_0)\to1.
\]
Now (4) gives (3), with the small \(\alpha_0\) multiplied back, not inverted in the error.

It remains at this pole to consider \(t/(r_0l(r_0))\to\infty\), including \(r_0=0\) with ratio defined as \(+\infty\). These two regimes suffice after subsequence extraction. Put \(a_t=t^{1/(1+\gamma)}\). From (1), \(r_0=o(a_t)\), \(R=r_0+tA_0=o(a_t)\), and \(S=s_0+tB_0=b+t(1+o(1))\). Take the mixed radius \(r=\eta a_t\), with small fixed \(\eta>0\) so \(rl(r)\le t/4\), and let \(s=g(r),l=l(r)\). Equation (2) with \(u=\pm r\) gives \(v_\pm=(s/S)(s+l(r\mp R))\), both in \((0,s)\), since \(R/r\to0\) and \(S-s\ge t(1+o(1))\). Their affine difference gives
\[
              r q_r=(s/S)R l q_s+O(\varepsilon).                        \tag{5}
\]
The actual top-pole sphere \(|Y|=b\), \(X=0\) also supplies a projected shadow point at \((0,b^2/S)\). Its affine difference from \(x\) gives \(R q_r+(S-b^2/S)q_s=1+O(\varepsilon)\). Substitute (5) into this identity. The added coefficient \((s/S)(R/r)^2 r l=o(t)\), the extra error \(O(\varepsilon R/r)=o(1)\), and \(S-b^2/S\sim2t\). Thus \(tq_s\to1/2\); (5) then gives \(tq_r\to0\). This proves (3) also for the unbounded-ratio regime and, by axis interchange, at the bottom pole.

If \(p_*\) is in the interior of a straight interval of the mixed meridian, \(p_0\) eventually belongs to it. A fixed different mixed pair \((r_1,s_1)\) on that interval has the same normal \(n_*\) and the same outward budget \(t\). Compare first-coordinate-only and second-coordinate-only reductions there, which both are feasible for small \(t\). Their affine difference forces
\[
          Q_r/(A_*R/r_1)-Q_s/(B_*S/s_1)=O(\varepsilon).
\]
By (3) its limit is \((r_1/r_*-s_1/s_*)/2\ne0\), because \(r\) and \(s\) move strictly in opposite directions there. This excludes all such \(p_*\).

## 4. A quadratic profile forced on a straight interval

Suppose \(p_*\) does not lie in the interior of any straight meridian interval. Use a local signed meridian graph at \(p_0\):
\[
       p_w=p_0+w\tau-f(w)n_0,\quad f(0)=f'(0)=0,\qquad f\text{ convex},
\]
where \(\tau\) is a unit meridian tangent. At a pole the chart uses the reflected arc past its axis. As above interchange axes, if necessary, so that the second radius and the second normal component are positive at \(p_*\). Use a fixed small chart radius valid along the sequence; it exists by the \(C^1\) fixed meridian and the uniform near-tangent projection. The outward meridian normal is \(n_w=(n_0+f'(w)\tau)/\sqrt{1+f'(w)^2}\); the signed outward distance to its support line is
\[
        \delta_w=n_w\cdot(x-p_w)
               =\frac{t+f(w)-w f'(w)}{\sqrt{1+f'(w)^2}}.                \tag{6}
\]
The continuous function \(w f'(w)-f(w)\) is nondecreasing away from zero separately on each side, by convexity. For the limiting chart, it is positive at some arbitrarily small nonzero \(w\); otherwise that chart is straight around zero (on a side where the expression vanishes, \(f(w)/w\) is constant and hence zero). The local graphs and first derivatives converge on a fixed small chart by the continuously varying tangent coordinates of the fixed \(C^1\) arc. Consequently the nearest solution among both sides to \(w f'(w)-f(w)=t\) exists for small \(t\) and has magnitude \(L\to0\). Flip \(\tau\) to put this solution at \(+L\). On \([-L,L]\), \(0\le\delta_w\le t\), and \(\delta_L=0\).

Write \(p_w=(r_w,s_w)\) in signed coordinates, \(n_w=(A_w,B_w)\), and \(\beta_w=B_w S/s_w\). Fix the first coordinate of \(p_w\) and replace only the projected second coordinate by \(s_w-\delta_w/\beta_w\). This gives a shadow point at the same physical radii \((|r_w|,s_w)\): the first factor is kept at \(r_we\), and rotating the second factor makes its supporting-normal pairing with \(x\) decrease by exactly \(\delta_w\). This remains valid if \(r_w=0\) or \(r_w<0\), as the first factor is kept fixed and the normal uses its signed component. The reduction is feasible since \(\beta_w\to B_*>0,\ s_w\to s_*>0\) uniformly and \(\delta_w\le t\). Thus uniformly on \([-L,L]\),
\[
  1-Q\cdot n_0+(Q\cdot\tau)w/t-(Q\cdot n_0) f(w)/t
  = (Q_s/\beta_w)(\delta_w/t)+O(\varepsilon).                            \tag{7}
\]
By (3), \(Q\cdot n_0\to1/2\) and \(Q_s/\beta_w\to1/2\) uniformly. The right side of (7) is at least \(-\varepsilon\) for small \(t\). Evaluate at both endpoints and use \(f\ge0\) to see that \(|(Q\cdot\tau)L/t|\) is bounded. Then (7) gives \(f(w)=O(t)\) uniformly and (6) gives \(w f'(w)\le f(w)+t=O(t)\). All \(f'(w)\) tend to zero uniformly, by continuity of the tangent direction. Thus (6) and (7) imply
\[
        w f'(w)-2f(w)+2(Q\cdot\tau) w=o(t)
\]
uniformly on this interval. Set \(J(z)=f(Lz)/t\) and \(b_1=2(Q\cdot\tau)L/t\). The endpoint \(\delta_L=0\) in (7) gives \(J(1)=1+b_1+o(1)\). Dividing \(zJ'(z)-2J(z)+b_1z=o(1)\) by \(z^3\) and integrating \((J(z)/z^2)'\) from \(1\) to \(z\) gives
\[
                 J(z)=z^2+b_1z+o(1) \qquad(1/4\le z\le1),               \tag{8}
\]
with a uniform error. But on a subinterval of \([L/4,3L/4]\) of length at least \(c_\rho L\), the meridian chart is exactly affine by the gap property in §1. Take the second difference of (8) at the two rescaled endpoints and their midpoint. It vanishes for \(J\), whereas the quadratic term gives at least \(c_\rho^2/2\), independent of the linear term. This is a contradiction.

Every hypothetical sequence with ratio tending to zero has now been excluded, at positive distance or at the boundary. This proves the uniform assertion. The mechanism uses two transverse angular families plus retained straight meridian intervals at all scales, not the nonsmooth intersection-of-cones construction. The original paper already credits de Rham for convex curves with zero curvature almost everywhere; it does not provide this shadow obstruction. Targeted searches for the exact smooth Hering problem did not locate a later counterexample. This is separate from the positive Baire-category question, Problem 2.
