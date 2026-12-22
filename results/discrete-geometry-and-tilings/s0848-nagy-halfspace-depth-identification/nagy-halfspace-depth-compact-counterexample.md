# Halfspace depth does not characterize even compactly supported measures

Research draft, December 18, 2026.

**Theorem.** There are distinct compactly supported Borel probability measures on \(\mathbb R^2\) with exactly the same halfspace depth at every point. They can have the same three atoms, the same support, and different densities on the interior of the same disk. In fact, one such fiber contains an injective interval of measures and has arbitrarily large finite-dimensional perturbation families. The counterexample transfers to every \(\mathbb R^d\), \(d\ge2\), including with full-dimensional convex hull of support.

**Exact scope and prior.** This answers the finite-expectation clause of [Nagy–Schütt–Werner (2019), Problem 12, p.43](https://arxiv.org/pdf/1809.10925#page=43) and [Nagy, GeMS Problem 1 (2019), pp.1–2](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems.pdf#page=2), negatively, even with bounded support. [Nagy's 2018 preprint / 2021 publication](https://arxiv.org/abs/1810.09207) gives distinct heavy-tailed examples by using symmetric stable distributions; its examples lack a finite first moment. [Nagy's 2022 habilitation, pp.13–14](https://chres.is.cuni.cz/media/documents/2023/01/09/Nagy_ThesisShort.pdf#page=14) explicitly leaves boundedly supported measures open and identifies the gap in Koshevoy's earlier moment-condition proof. [Laketa–Nagy (2021)](https://doi.org/10.1016/j.jmva.2021.104727) proves exact reconstruction for finite atomic support; the disk in our example is essential to avoiding that scope. The 2025 [author's review](https://doi.org/10.1002/wics.70038) still cites Nagy's original nonuniqueness construction. No matching compactly supported counterexample was located by a targeted check. We do not classify all measures determined by their depth. The separate uniform-simplex uniqueness theorem is compatible with this example.

## 1. A perturbation invisible to two pencils

Set \(v_0=(4,0)\), \(v_+=(-4,4)\), \(v_-=(-4,-4)\), \(T=\operatorname{conv}\{v_0,v_+,v_-\}\). The closed unit disk \(B\) about the origin lies strictly inside \(T\): its distances from the origin to the three edge lines are \(4\) and \(4/\sqrt 5\). Set \(U=B((-1/2,0),1/16)\), using the open disk. There is a nonzero signed measure \(\sigma=\phi(x,y)\,dx\,dy\), \(\phi\in C_c^\infty(U)\), of total mass zero which integrates to zero on either side of every line through \(v_+\) or \(v_-\).

Indeed, on \(x>-4\) the map
\[
\Psi(x,y)=\left(\frac{y-4}{x+4},\,\frac{y+4}{x+4}\right)=(q_+,q_-)
\]
is a smooth diffeomorphism onto \(q_->q_+\), with inverse \(x+4=8/(q_--q_+)\), \(y=(x+4)(q_++q_-)/2\). Every line through \(v_\pm\), except the vertical line \(x=-4\), is a level line of the corresponding \(q_\pm\); on this domain the two sides are the coordinate lower and upper halfspaces. Take a test function \(\psi\in C_c^\infty(\Psi(U))\) with \(\partial_{q_+}\partial_{q_-}\psi\not\equiv0\), e.g. the product of two nonconstant smooth compactly supported functions in a small rectangle. Pull the signed measure \((\partial_{q_+}\partial_{q_-}\psi)\,dq_+dq_-\) back by \(\Psi\). Each coordinate marginal is zero by integration by parts; the vertical exceptional line has all the mass on one side and total mass zero. Smoothness and compact support of the pulled back density follow from the diffeomorphism and its Jacobian. Finitely many disjoint such rectangles give any desired number of independent perturbations.

Write \(\lambda_B\) for uniform probability on \(B\) and set
\[
P_s=\tfrac18\delta_{v_0}+\tfrac38\delta_{v_+}+\tfrac38\delta_{v_-}
       +\tfrac18(\lambda_B+s\sigma).
\]
For all sufficiently small \(|s|\), the disk density is positive in its interior (since \(\phi\) is bounded and zero off \(U\)), so these are probability measures of the same support and are distinct for different \(s\).

## 2. Which halfplanes can matter?

The depth at \(p\) is the infimum of the masses of the closed halfplanes
\[
H(u,p)=\{z:u\cdot(z-p)\ge0\},\qquad |u|=1.
\]
It suffices to take boundary through \(p\), by parallel translation of any halfplane containing \(p\).

If \(p\in\operatorname{int}T\), any halfplane through \(p\) includes at least one vertex by strict convex combination. The direction \(u=(1,0)\) includes only \(v_0\) among the vertices, so its mass is at most \(1/4\). Any halfplane including either heavy vertex has mass at least \(3/8\) and cannot contribute to the infimum. The relevant directions are precisely the open arc \(I(p)\) determined by
\[
 u\cdot v_+<u\cdot p,\qquad u\cdot v_-<u\cdot p.
\]
The strict convex combination forces \(u\cdot v_0>u\cdot p\) there. Writing \(p=(p_x,p_y)\), the same inequalities with \(\le\) give a closed arc with \(u_x>0\) and
\[
 -\frac{p_x+4}{4+p_y}\le \frac{u_y}{u_x}\le \frac{p_x+4}{4-p_y}.
\]
The denominators and \(p_x+4\) are positive; hence this is exactly \(\overline{I(p)}\) with two distinct endpoints. At either endpoint the line goes through one heavy vertex. For the continuous disk part we may minimize over this closed arc by continuity, even though the heavy atom at an arc endpoint is not counted in that limiting value: the approach from within \(I(p)\) counts only \(v_0\). Thus
\[
 D_{P_s}(p)=\tfrac18+\tfrac18
   \min_{u\in\overline{I(p)}}(\lambda_B+s\sigma)(H(u,p)).
 \tag{1}
\]

If \(p\notin T\), strict separation gives depth zero for all \(s\). If \(p\) is a vertex, the depth is its atom weight: it is unavoidable, and a supporting line uniquely touching \(T\) at that vertex excludes all other mass. At a point in the relative interior of an edge, every halfplane through \(p\) contains at least one endpoint of that edge, giving the lower bound by the smaller endpoint mass. Start with the exterior supporting halfplane along the edge and tilt it slightly about \(p\) so it retains the lower-weight endpoint but excludes the other one. The opposite vertex and the disk remain strictly outside by compactness and strict original separation. This realizes the lower bound. In particular all boundary depths are independent of \(s\).

## 3. No minimizing angle can see the changed patch

Take \(p\in\operatorname{int}T\), \(u\in\overline{I(p)}\), and suppose \(\partial H(u,p)\) meets \(\overline U\) at \(z=(z_x,z_y)\). Put \(t=u\cdot p=u\cdot z\). By exclusion of the heavy vertices in the closed-arc sense,
\[
(4+z_x)u_x+z_yu_y\ge4|u_y|.
\]
Since \(4+z_x\le57/16\) and \(|z_y|\le1/16\), it follows that \(|u_y|\le u_x\) and \(u_x\ge1/\sqrt2\). From \(z_x\le-7/16\) and \(\|z\|\le9/16\) we obtain
\[
 -9/16\ \le\ t\ \le\ -(3/8)u_x\ <\ -1/4 .
 \tag{2}
\]

If \(u=(\cos\theta,\sin\theta)\), the uniform disk halfplane mass is the function \(F(t)\), independent of the direction. For \(|t|<1\),
\[
 F'(t)=-\frac{2}{\pi}\sqrt{1-t^2},\qquad
 F''(t)=\frac{2t}{\pi\sqrt{1-t^2}}.
\]
Thus at such a point its second angular derivative is
\[
 F''(t)(u'(\theta)\cdot p)^2-F'(t)t
 \ \le\ -\frac{1}{2\pi}\sqrt{1-(9/16)^2}<0.
 \tag{3}
\]
Here \(t''=-t\) and the term containing \(F''\) is nonpositive by (2). Write \(G(\theta,p)=\sigma(H(u,p))\). It is twice continuously differentiable in \(\theta\), with the second derivative bounded uniformly for \(p\in T\). In fact, use \(G=\int_{a\ge0}\int_{\mathbb R}\phi(p+a u+b u^\perp)\,db\,da\); all integrands and their first two angular derivatives are supported in a fixed bounded set of \((a,b)\) because \(p\) and the support of \(\phi\) are bounded. Hence the uniform strict negativity in (3) persists for \(F+sG\) at every point in (2) if \(|s|\) is small. Such a point in the interior of the angular arc cannot be a local minimum.

Every minimum of the continuous function in (1) is therefore either at an arc endpoint, or at a line disjoint from \(\overline U\). At endpoints \(G=0\) by the two-pencil construction. At a line disjoint from \(\overline U\), the connected patch lies all on one side and again \(G=0\) because \(\sigma(U)=0\). This holds for the minima of both the base \(s=0\) and the perturbed function. Evaluating the perturbed function at a base minimizer gives one inequality between the minima, and evaluating the base at a perturbed minimizer gives the reverse one. Together with §2, \(D_{P_s}=D_{P_0}\) everywhere. The same finite-dimensional construction works for small simultaneous coefficients by taking the sum of the uniform second-derivative bounds in (3).

## 4. Higher dimensions without a lower-dimensional convex hull

Embedding the planar pair in a two-dimensional coordinate plane gives the result trivially there. To obtain a full-dimensional convex hull in any dimension, use a common apex suspension, iterated \(d-2\) times. For a probability \(P\) on \(\mathbb R^k\), fix \(0<b<1\) and set
\[
\widetilde P=(1-b)(P\otimes\delta_0)+b\delta_{(0,1)}.
\]
At \((x,t)\) with \(0<t<1\), one has
\[
D_{\widetilde P}(x,t)=
 \min\bigl\{b,\,(1-b)D_P(x/(1-t))\bigr\}.
 \tag{4}
\]
Indeed, a halfspace through \((x,t)\) containing the apex has mass at least \(b\), achieved by the horizontal upward choice. A halfspace through \((x,t)\) excluding the apex has form \(u\cdot(y-x)+a(s-t)\ge0\) with \(a<u\cdot x/(1-t)\). Consequently its section at height zero contains the closed halfspace \(u\cdot(y-x/(1-t))\ge0\), so its mass is at least the second quantity. Taking \(a\) upward to this bound gives the section closed mass by continuity from above, establishing the opposite inequality for each \(u\ne0\) and then the infimum. At \(t=0\) the same projection argument gives \((1-b)D_P(x)\): any halfspace through \((x,0)\) has a base section containing \(x\) and one may exclude the apex with any given nonzero base normal. At actual apex the depth is \(b\); every other point at \(t=1\) lies outside the support hull and has depth zero. Points at other heights outside \([0,1]\) have depth zero. Thus equal depths survive the suspension. Its compact support hull is the full-dimensional pyramid over the previous hull. No claim that the higher-dimensional versions are absolutely continuous is made.
