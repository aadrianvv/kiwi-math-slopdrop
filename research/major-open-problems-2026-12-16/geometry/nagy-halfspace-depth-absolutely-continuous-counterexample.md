# Two different compactly supported densities with the same halfspace depth

Research draft, December 18, 2026. This strengthens the companion [compact-support answer](nagy-halfspace-depth-compact-counterexample.md) to [Nagy–Schütt–Werner Problem 12](https://arxiv.org/pdf/1809.10925#page=43) and [Nagy, GeMS Problem 1](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems.pdf#page=2). The companion permits atoms. Here both measures are absolutely continuous in the plane and have bounded support, hence all moments. Their densities are unbounded at two specified tips and have disconnected support; a smooth or log-concave counterexample is not claimed. Earlier stable examples in [Nagy 2021](https://arxiv.org/abs/1810.09207) lack an absolute first moment, and the compact-support gap is explicit in [Nagy's 2022 habilitation, pp.13–14](https://chres.is.cuni.cz/media/documents/2023/01/09/Nagy_ThesisShort.pdf#page=14).

**Theorem.** There is a nonconstant interval \((P_s)_{|s|<s_0}\) of absolutely continuous probability measures on \(\mathbb R^2\) of identical compact support, with \(D_{P_s}(p)=D_{P_0}(p)\) for every \(p\in\mathbb R^2\). The measures differ only on one small open disk where their densities are smooth and positive.

The published abstract of [Koshevoy, *Lift-zonoid and Multivariate Depths* (2003)](https://link.springer.com/chapter/10.1007/978-3-642-57338-5_16) claims halfspace-depth characterization for absolutely continuous laws with finite exponential moments in every direction. Compact support gives all those moments, so the construction refutes that literal claim. Nagy’s habilitation already identified a gap in its proof. This does not concern the separate Oja-depth statement in the same abstract.

## 1. Core and heavy guards

Use the unit disk \(B\) and \(U=B((-1/2,0),1/16)\) as in the companion. Also use its nonzero smooth signed density \(\sigma\) supported compactly in \(U\), of total mass zero, whose halfplane integrals vanish for every line through either \(v_+=(-4,4)\) or \(v_-=(-4,-4)\). Briefly, the coordinates \(((y-4)/(x+4),(y+4)/(x+4))\) on \(x>-4\) take these pencils to coordinate level lines, and pulling back the mixed derivative of a test function supported in the image of \(U\) supplies such \(\sigma\).

Fix \(q=10^{-3}\) and \(\delta=10^{-6}\). Let \(A\) be uniform on \([0,1]\) and \(R\) independent with \(\Pr(R\le r)=r^q\) for \(0\le r\le1\). The upper guard is the law \(\nu_+\) of
\[
 v_+ + R(-\delta A,-\delta).
\]
Let \(\nu_-\) be its reflection in \(y=0\). These are supported in triangles extending slightly left from \(x=-4\), and are absolutely continuous: the map of the interiors of the parameter square onto the interior of the guard triangle is one-to-one with absolute Jacobian \(\delta^2R>0\). The two tips themselves have probability zero. Let \(\nu_0\) be the uniform law on the disk of radius \(\delta\) centered at \((4,0)\). Define
\[
P_s=\tfrac18\nu_0+\tfrac38\nu_++\tfrac38\nu_-+
       \tfrac18(\lambda_B+s\sigma).
\tag{1}
\]
For \(|s|\) small the last parenthesis is a probability with positive density throughout \(\operatorname{int}B\), so (1) is an absolutely continuous probability of fixed compact support, and the laws differ when \(s\) differs.

All halfplanes below have boundary through \(p\), as suffices for halfspace depth. For absolutely continuous laws their masses are continuous functions of the normal, so minima are attained. Points outside the common convex hull of the support have depth zero by strict separation. Within it, \(p\in[-5,5]^2\), \(p_x\ge-4-\delta\). If \(p_x\ge-4\), the halfplane \(x\ge p_x\) includes zero heavy-guard mass and has total mass at most \(1/4\). If \(p_x<-4\), take the normal \((-1,\epsilon/4)\), where \(\epsilon=1\) when \(p_y\ge0\), \(\epsilon=-1\) otherwise. The corresponding halfplane excludes the disk \(B\), the right guard, and the heavy guard of sign \(-\epsilon\): the first coordinate term \(p_x-z_x\) is at most \(\delta\) in the opposite heavy guard and its second term is at most \(-(4-\delta)/4\); for \(B\) and the right guard the first term is at most \(-3\) and the second at most \(1/4\). Thus the depth is at most \(3/8\) in this strip. In particular a halfplane whose boundary crosses \(\overline U\) and that includes an entire heavy guard cannot minimize: its mass is strictly greater than \(3/8\) because it also includes positive disk mass.

## 2. Geometry of angles that see \(U\)

Let \(u=(u_x,u_y)\) be a unit outward normal, \(H=\{z:u\cdot(z-p)\ge0\}\), and suppose \(\partial H\) meets \(\overline U\) at \(z\) and \(H\) includes no entire heavy guard. Then
\[
 u_x>0,\qquad |u_y|\le u_x,\qquad
 -9/16\le t:=u\cdot p=u\cdot z \le -3/(8\sqrt2)<-1/4.
\tag{2}
\]
Indeed, for \(u_y\ge0\) use the upper guard, and for \(u_y<0\) the lower. If \(u_x\le0\), each guard point in that chosen guard lies in the outward halfplane since its \(x\)-coordinate is below \(z_x\) and its signed \(y\)-coordinate is above the corresponding signed \(z_y\). If \(0<u_x\le |u_y|\), its scalar product relative to \(z\) is at least
\[
(-4-\delta+7/16)u_x+(4-\delta-1/16)|u_y|>0,
\]
again impossible. Now use \(\|z\|\le9/16,\ z_x\le-7/16,\ |z_y|\le1/16\) to obtain the offset bounds. Every point of the right guard is strictly inside \(H\) since \((4-\delta+7/16)u_x-(\delta+1/16)|u_y|>0\). The opposite heavy guard is strictly outside: for \(u_y\ge0\), each point of the lower guard has both coordinates less than the respective coordinates of \(z\), and the reflected statement holds for \(u_y<0\). Thus at most the heavy guard on the same side as the sign of \(u_y\) can be partly included. These strict inequalities persist in a neighborhood of the normal in all partial-inclusion cases.

Write \(F(t)\) for the uniform disk mass of an outward cap at offset \(t\). For \(|t|<1\),
\[
F'(t)=-2\sqrt{1-t^2}/\pi,\qquad
F''(t)=2t/(\pi\sqrt{1-t^2}).
\tag{3}
\]
The functions \(\sigma(H)\) have bounded first and second derivatives in the normal angle for all \(p\in[-5,5]^2\), as follows by integrating the compact smooth density in orthonormal coordinates with origin \(p\). The same bounds hold when parameterized by the slope \(m\) in either of the compact slope intervals used below, by smooth change of coordinates. We restrict \(|s|\) throughout so these signed perturbations and their derivatives are as small as needed. If no heavy guard has positive mass, either the boundary passes through one tip or both guards remain excluded in an angular neighborhood. To see this, the potentially relevant upper guard has unique exposed maximizer \(v_+\) for \(u_y>0,u_x>0\), by the form of its support, and similarly for the lower. If \(u_y=0\), both guards are strictly behind a line meeting \(\overline U\). When both guards remain excluded, the guards contribute a constant locally. The second angular derivative of the unperturbed disk mass is \(F''(t)(u'\cdot p)^2-F'(t)t\), strictly negative with a uniform bound by (2)–(3). Its perturbed version is also strictly negative, so such a line cannot minimize unless it goes through a tip.

## 3. Partial heavy-guard mass cannot minimize

By reflection assume the upper guard has positive mass and is not wholly included; the perturbation derivatives obey the same bounds on reflection. Its support then meets the boundary. By (2), \(u_y>0\) for a partially included upper guard, and we can write the halfplane as \(y\ge p_y+m(x-p_x)\). Its slope lies strictly in \((-6/5,-11/10)\): a boundary point \(w\) in the guard and a point \(z\in\overline U\) give \((-m)=(w_y-z_y)/(z_x-w_x)\), with numerator in \([63/16-\delta,65/16]\) and denominator in \([55/16,57/16+\delta]\). Put \(X=p_x+4\), \(y_0=p_y-mX\), \(S=4-y_0\). The guard is partly included only if \(S>0\), and \(y_0>3.9\), since \(w_y\ge4-\delta,\ -4-w_x\le\delta,\ m\ge-6/5\). Its mass, normalized to one before multiplying the weight in (1), is
\[
 \int_0^1 \min\{1,Q_a(m)^q\}\,da,\qquad
 Q_a=\frac{S}{A_a},\qquad A_a=\delta(1-am).
\tag{4}
\]
In a small open neighborhood of this slope, \(0<S<3\delta,\ A_a\ge\delta\), so \(0<Q_a<3\). For the upper bound on \(S\), use that at the selected slope the guard is not wholly included, hence \(S<A_a\le(11/5)\delta\) for some \(a\).

The disk offset is \(t(m)=(p_y-m p_x)/\sqrt{1+m^2}\), and direct differentiation gives
\[
 t'(m)=-\frac{p_x+m p_y}{(1+m^2)^{3/2}},\qquad
 t''(m)=
 \frac{2m(1+m^2)X-12m+(2m^2-1)y_0}{(1+m^2)^{5/2}}.
\tag{5}
\]
If \(X\le1\), the numerator in (5) exceeds
\(-2(6/5)(1+(6/5)^2)+12(11/10)+(2(11/10)^2-1)3.9>8\)
and the denominator is less than 10. Thus \(t''>1/2\) in a small slope neighborhood. There \(t\) can be kept in \([-3/5,-1/5]\) by (2), so \(F''(t)\le0,\ F'(t)<-1/2\), and \((F\circ t)''<-1/4\).

The positive curvature of (4) is uniformly small. In fact \(Q_a'=X/A_a+k Q_a,\ Q_a''=2kQ_a'\), \(k=\delta a/A_a\in[0,1]\); thus, with \(L=Q_a'/Q_a\),
\[
 (Q_a^q)''=qQ_a^q\{-(1-q)L^2+2kL\}
 \le \frac{3^q q}{1-q}<\frac1{100}.
\tag{6}
\]
Taking the minimum with a constant preserves the same upper bound on second derivative in the semiconcavity sense: subtract \(m^2/200\), then take the minimum of two concave functions. Integrating in \(a\) also preserves it. The unperturbed disk contribution to (1) has second derivative at most \(-1/32\), the guard in (4), weighted by \(3/8\), has semiconcavity bound at most \(3/800\), and the perturbed signed part can be chosen to have absolute second derivative at most \(1/128\). It follows that their sum is locally strictly concave, ruling out a minimum. This proof includes the possible negative \(X\) in the very narrow exterior guard strip.

If \(X\ge1\), the halfplane \(x\ge p_x\) gives depth at most \(1/4\). Since the right guard is wholly inside \(H\), its mass alone is \(1/8\); thus any minimizing \(H\) would have the normalized guard mass (4) at most \(1/3\). Consequently at least \(2/3\) of the \(a\)'s give \(Q_a<1\). For each of those, the derivative of the integrand in (4) is
\[
 qQ_a^{q-1}Q_a' \ge \frac{qX}{A_a}\ge \frac{5q}{11\delta}.
\]
For the other \(a\)'s the derivative is zero almost everywhere: at the selected slope, \(Q_a=1\) for at most one \(a\) since \(m<0\). Differentiation under the integral is justified by \(S>0\) and compactness of the \(a\)-interval, which give a local Lipschitz bound on all integrands. The weighted guard derivative is therefore at least \(5q/(44\delta)>100\). On the other hand \(|t'|=|p_x+m p_y|/(1+m^2)^{3/2}\le 11\) on the slope chart and \(|F'|\le1\), so the weighted disk derivative, including the small signed perturbation, is less than \(3\) in absolute value. Thus the first derivative of the total mass is nonzero, also ruling out a minimum in this case.

## 4. Equality of all depths

For any fixed \(p\) inside the common convex hull, a minimizing halfplane for either \(P_0\) or \(P_s\) has boundary disjoint from \(\overline U\), or through one of \(v_\pm\): otherwise §§1–3 exclude it. If disjoint, the whole connected patch is on one side and \(\sigma(H)=0\) by its total zero mass. If through a tip, \(\sigma(H)=0\) by the pencil property. Thus every minimizer for either measure has unchanged mass. Testing each minimum with the other's minimizer gives equality. Outside the hull, both depths are zero. This proves the theorem.