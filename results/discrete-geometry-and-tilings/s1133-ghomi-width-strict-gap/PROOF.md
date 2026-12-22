# The Ghomi–Wienholtz lower bound for closed unit-width curves is not sharp
Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

**Theorem.** There is an absolute \(\varepsilon>0\) such that every closed rectifiable space curve of positive minimum width \(w\) and length \(L\) satisfies
\[
\frac Lw\ \ge\ \sqrt{\pi^2+16}+\varepsilon.
\]
This resolves the sharpness alternative in Note 4.1 of Ghomi, *The length, width, and inradius of space curves* (2018), [author text](https://ghomi.math.gatech.edu/Papers/inradius.pdf#page=8). Ghomi's lower bound \(\sqrt{\pi^2+16}\) and the cylindrical upper competitor \(L/w<5.1151\) are prior. Ghomi proved that the lower bound cannot be attained by a curve projecting to a circle in the equality-case direction, and left open whether a less symmetric equality case could exist. We exclude all such cases; we do not give an explicit value of \(\varepsilon\), determine the optimal curve, or claim the closed (or open) unit-width minimization problem is solved.

## 1. Necessary equality data

Normalize \(w=1\). By Wienholtz's theorem as used in Ghomi's Theorem 1.1, choose a vertical direction with two parallel supporting planes visited four times in alternating order. Let \(\alpha\) be the horizontal projection and \(z\) the height. Their lengths, denoted \(L_h,L_v\), satisfy
\[
L_h\ge \pi,\qquad L_v\ge4,\qquad L\ge\sqrt{L_h^2+L_v^2}. \tag{1}
\]
The first is planar convexification and Barbier's inequality: if \(K=\operatorname{conv}\alpha\), then \(L_h\ge\operatorname{Per}K\ge\pi\) by the Cauchy width formula and the fact that every horizontal width is at least 1. The last is the integral triangle inequality for \((|\alpha'|,|z'|)\).

Suppose equality \(L=\sqrt{\pi^2+16}\) occurs. Then \(L_v=4\), so the vertical supporting planes are distance one apart and \(z\) is monotone along each of the four arcs between successive alternating visits. Equality in the last inequality of (1) gives \(|z'|=(4/\pi)|\alpha'|\) almost everywhere. In a constant-speed parametrization of the original curve, its horizontal speed is thus a positive constant almost everywhere. We can parametrize by the horizontal arclength \(s\in\mathbb R/\pi\) and normalize the height so
\[
z(s)\in[0,1],\qquad z\text{ is a triangular wave with alternating slopes }\pm4/\pi
\]
on four consecutive arcs of horizontal length \(\pi/4\). Its period is \(\pi/2\).

Also \(L_h=\operatorname{Per}K=\pi\); the Cauchy width formula and continuity give constant width one for \(K\). A constant-width body is strictly convex: a nontrivial face of \(K\) would give a nontrivial face of \(K-K=B^2\). Every point of \(\partial K\) is therefore the unique contact for some support direction and is visited by \(\alpha\). The image of \(\alpha\) contains no point in \(\operatorname{int}K\): an excursion from there to the boundary would add a positive length of image disjoint from \(\partial K\) (use the distance from an interior image point on a short continuous path to the boundary), while \(\mathcal H^1(\operatorname{image}\alpha)\le L_h=\mathcal H^1(\partial K)\). Thus \(\alpha\) maps onto \(\partial K\). Lift its orientation parameter to real arclength on the boundary. A closed surjection of winding zero has lifted range at least \(\pi\), hence variation at least \(2\pi\); winding of absolute value at least two incurs the same lower bound. With length exactly \(\pi\), the winding is of absolute value one and the lift is monotone. These variation claims follow by subdividing along the lifted boundary arcs, whose length is their arclength-coordinate variation. Since our parametrization has horizontal speed one, \(\alpha(s)=q(s)\) is the arclength parametrization of \(\partial K\) traversed once, up to choosing the starting point and orientation.

## 2. Tilted widths force a circular projection

For counterclockwise normal angle \(\theta\), let \(s(\theta)\) be a continuous nondecreasing lift of the arclength coordinate of the unique support point of \(K\), with \(s(\theta+2\pi)=s(\theta)+\pi\). Such a lift exists because unique support contacts move continuously in boundary order as the normal rotates; an interval of normals at a corner gives a constant interval of the lift, which is allowed. One can see the order by following the monotone outer normal directions along the convex boundary, taking the full interval of normals at each corner. The opposing support points are distinct, so \(0<s(\theta+\pi)-s(\theta)<\pi\).

Write the horizontal normal as \(u_\theta\), and tilt to the nonunit vector \(u_\theta+t e_z\). Its width, without normalizing the direction, is at least \(\sqrt{1+t^2}\), with equality at \(t=0\). The width is differentiable at zero and has derivative
\[
 z(s(\theta))-z(s(\theta+\pi)).
\]
Indeed the two horizontal maximizers for the two support terms are unique on the original curve, since \(q\) traverses the strictly convex boundary exactly once. Maximizers for the two supports in the tilted directions converge to them by compactness, and evaluating at the original and the tilted maximizers on each side gives the derivative. Thus the derivative is zero and the opposing support points have equal heights.

We claim this forces \(s(\theta+\pi)-s(\theta)=\pi/2\) for every \(\theta\). At a height extremum the two possible arclength positions are a half-period of the perimeter apart. At an intermediate height there are four positions, one on each linear branch of \(z\); positions with the same slope are again \(\pi/2\) apart. On the open set where the arclength separation is not \(\pi/2\), the two support points therefore lie on opposite-slope linear branches of the triangular wave. Locally equal heights imply \(s(\theta)+s(\theta+\pi)\) is constant. Both functions being nondecreasing, both are locally constant there. In each connected component of this bad set the separation is consequently one fixed number different from \(\pi/2\), impossible by continuity at a finite endpoint of the component. If the bad set were the entire line, the arclength lift would be locally constant everywhere, incompatible with its change by \(\pi\) under a full rotation. This proves the claim.

For almost every arclength \(s\), both \(q'(s)\) and \(q'(s+\pi/2)\) exist and are unit vectors. Since their points are opposite support contacts, their oriented boundary tangents are opposite. (At a differentiability point every supporting line has the tangent direction, with its outward side fixed by the chosen orientation.) Thus \(q(s)+q(s+\pi/2)\) is an absolutely continuous function with zero derivative almost everywhere and is constant. The planar body is centrally symmetric. A centrally symmetric body of constant width one is a disk of radius \(1/2\).

## 3. The circle cannot give equality, and compactness makes a gap

Ghomi's §5 already excludes equality for a circular projection. For completeness, angular coordinate \(\phi=2s\) on the circle gives a height slope of magnitude \(a=2/\pi\) on either side of the four corners of the triangular wave. Place a height maximum at \(\phi=0\); the opposite position \(\phi=\pi\) is another maximum, and normalize both heights to one. In direction \((1,0,t)\), \(t>0\), the support is \(1/2+t\) attained at \(\phi=0\). For the opposite direction and small \(t\), the maximizer must lie near \(\phi=\pi\), by uniqueness at \(t=0\). Its value is
\[
 \max_{\eta\ {\rm small}}\left(\frac12\cos\eta-t+at|\eta|\right)
   =\frac12-t+a^2 t^2+O(t^4);
\]
on the positive side one solves \(\sin\eta=2at\), with symmetry on the negative side. The normalized width is then \(1+(a^2-1/2)t^2+O(t^4)<1\) for small positive \(t\), since \(4/\pi^2<1/2\). This contradicts the normalization and rules out exact equality in (1).

Finally, fix the first point of each curve in a minimizing sequence at the origin and parametrize at constant speed on \([0,1]\). A bounded length upper bound (e.g. any of the standard polygonal competitors) gives common Lipschitz and uniform bounds. Arzelà–Ascoli gives a closed uniform limit of no greater length by lower semicontinuity. The minimum width stays one because the directional spans vary uniformly by at most twice the uniform distance. Thus the infimum over width-one closed curves is a minimum. No equality at the old lower value implies a strict uniform gap as stated. This uses no symmetry assumption.

## 4. Source comparison

Ghomi's [2018 author text, §4 Note 4.1 and §5](https://ghomi.math.gatech.edu/Papers/inradius.pdf#page=8) supplies the lower inequality, constant-width projected necessary condition, and the exclusion under circular projection. It explicitly leaves a non-symmetric equality alternative, which §2 removes. The recent Bartels–Choy–Wu–Li [arXiv:2610.19585](https://arxiv.org/abs/2610.19585) is about an **open** unit-width curve and does not establish this closed sharpness gap. Targeted searches did not locate an earlier resolution of the Note 4.1 equality question. This is a qualitative strict improvement and no sharp numerical lower bound is claimed.
