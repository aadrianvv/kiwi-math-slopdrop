# The critical untruncated positive pressure for uniform Poisson wall sampling

Let \(K\subset\mathbb R^3\) be a full-dimensional polytope, let \(A=\mathcal H^2(\partial K)\), let \(\mu=A^{-1}\mathcal H^2|_{\partial K}\), and let \(Q_n\) be the hull of a Poisson sample of intensity \(n\mu\). Use \(V_2(\varnothing)=0\), \(D(P)=A/2-V_2(P)\), \(U(P)=\mu(\partial K\setminus P)\), \(X_n=nD(Q_n)\), and let \(\Lambda\) be the positive ideal log-edge pressure of the [upper mean-scale theorem](random-polytope-wall-surface-mean-arbitrary-upper.md). The uniform Poisson **macroscopic** moment endpoint is \(\theta_0=2/A\), as in the [moment-domain proposition](random-polytope-wall-surface-upper-moment-domain.md), strictly smaller than the small-loss cap slope \(\kappa_*\) in the upper mean-scale theorem.

**Theorem.** For uniform Poisson wall sampling,
\[
 \lim_{n\to\infty}\frac{\log\mathbb E e^{\theta_0 X_n}}{\log n}
                 =\max\{\Lambda(\theta_0),\,2\}.                 \tag{1}
\]
In fact the critical moment restricted to hulls of sufficiently small fixed \(V_2\) is bounded above and below by constant multiples of \(n^2\). The number 2 arises from macroscopically deficient hulls with at most two points; even arbitrarily long skinny near-degenerate hulls cannot improve this exponent. In the unit cube the right side is \(\Lambda(1/3)\).

This concerns the **untruncated** critical Poisson endpoint, not the equality \(\theta=\kappa_*\) in truncated pressure. It also does not determine the endpoint of the fixed-size model, whose \(\Theta_{\rm fixed}>\theta_0\) is controlled by a different deterministic cost \(-\log(1-U)\).

## 1. Small intrinsic area: a uniform entropy bound with two points pinned

Write \(a(P)=\mathcal H^2(P\cap\partial K)\). There are fixed \(\delta_1,c>0\) such that
\[
  a(P)\le (2-c)V_2(P)\qquad(0\le V_2(P)\le\delta_1).           \tag{2}
\]
To see this for full-dimensional \(P\), choose \(o\in\operatorname{int}K\), \(R=\max_{x\in K}|x-o|\), \(b=\min_H\operatorname{dist}(o,H)/R>0\) over supporting facet planes \(H\), and set \(z(x)=(x-o)/R\). On the common wall area, the two outward normals agree almost everywhere and \(z\cdot\nu_H\ge b\). On the rest of \(\partial P\) the flux is bounded below by minus its area. The divergence theorem gives
\[
 b\,a(P)-(2V_2(P)-a(P))\le 3\operatorname{Vol}_3(P)/R.
\]
Use the Euclidean isoperimetric inequality \(\operatorname{Vol}_3(P)\le C V_2(P)^{3/2}\) and take \(\delta_1\) small. For a planar \(P\), \(a(P)\le V_2(P)\) because \(V_2(P)\) is its entire planar area; for lower dimension both sides are zero.

The compensated moment on this region is
\[
 e^n\mathbb E[e^{-\theta_0 nV_2(Q_n)}; V_2(Q_n)\le\delta_1].   \tag{3}
\]
For a hull with at least two points, let \((x,y)\) be a farthest sampled pair, \(L=|x-y|>0\). Every sampled \(z\) has axial coordinate between the endpoints, as follows from \(|z-x|,|z-y|\le L\), and distance at most \(L\) from the line. Since \(V_2(Q_n)\) bounds the area of each triangle \(xyz\), on a bin \(s\le V_2(Q_n)<(1+\eta)s\) all points are in the tube of length \(L\) and radius
\[
                  w=\min\{L,\,2(1+\eta)s/L\},\qquad 0<\eta<1.
\]
For a facet plane \(H\), project this tube onto \(H\) and enclose it in the rectangle with axes parallel and orthogonal to the projected pair, side lengths \(L+2w,2w\); when the projected pair coincides, choose any fixed plane axes. Its area is \(O(s)\) uniformly, since \(w\le L\) and \(Lw\le2(1+\eta)s\). Thus every wall patch \(Q_n\cap H\) lies in a fixed rectangle, even for arbitrarily large length-to-width ratios.

For each such rectangle, affinely normalize to the unit square and use the square grid of mesh \(1/k\). The union of closed grid cells meeting a convex subset contains it and is inside its \(\sqrt2/k\)-neighborhood. Its excess area is \(O(1/k)\) uniformly over convex subsets of the unit square, by the planar parallel-body formula and the perimeter bound \(4\) (degenerate convex sets follow by approximation). Empty patches use the empty union. Undo the normalization and intersect with the actual facet. As the number of facets is fixed, all wall patches have a simultaneous outer net by deterministic sets \(B=B(x,y,s)\subset\partial K\) consisting of these cell unions; there are at most \(C_\varepsilon\) possible unions and for the one covering the actual wall patches,
\[
                   \mu(B)\le A^{-1}a(Q_n)+\varepsilon s.
\]
The bound and cardinality are uniform in \(x,y,s,n\); the orientation choice and finite enumeration can be taken measurable. By (2), choose fixed \(\eta,\varepsilon>0\) sufficiently small so each relevant covering choice satisfies \(\mu(B)\le(\theta_0-\gamma)s\), with a fixed \(\gamma>0\).

Now sum over all unordered sample pairs rather than selecting a particular pair. For each fixed pair under the two-point Mecke identity, the remaining points are an unconditioned Poisson process of intensity \(n\mu\), so the probability that they all belong to a prescribed \(B\) is \(\exp[-n(1-\mu(B))]\). The existence of a farthest pair and its covering choice proves, for each bin intersected with \(V_2(Q_n)\le\delta_1\),
\[
 e^n\mathbb E[e^{-\theta_0 nV_2(Q_n)};
       s\le V_2(Q_n)<(1+\eta)s,\ V_2(Q_n)\le\delta_1]
            \le C_\varepsilon n^2 e^{-\gamma n s}.           \tag{4}
\]
In this use of Mecke retain only unions with \(\mu(B)\le(\theta_0-\gamma)s\); no random geometric information about the remaining process is conditioned on. Anchors need not be imposed as constraints once the upper bound is taken. For \(V_2(Q_n)\le 1/n\) and at least two samples, the same tube argument directly encloses all wall patches in the above rectangles of total mass \(O(1/n)\), without a grid. Then the compensated moment contribution is \(O(n^2)\); zero and one samples contribute exactly \(1+n\). For the remaining bins use \(s=(1+\eta)^j/n\): the sum of \(\exp[-\gamma(1+\eta)^j]\) is bounded uniformly in \(n\). Finally a sample with exactly two points has \(V_2=0\) and contributes exactly \(n^2/2\) to (3). This proves the \(n^2\) two-sided bound.

## 2. Interior macroscopic hulls have strict positive slack

On nonempty compact convex subsets of \(K\), \(a(P)\) is upper semicontinuous in Hausdorff distance: for any \(x\notin P\), eventually \(x\notin P_j\) when \(P_j\to P\), so apply reverse Fatou to bounded wall-membership indicators. The continuous intrinsic volume gives lower semicontinuity of the slack
\[
     U(P)-\theta_0 D(P)=(2V_2(P)-a(P))/A.
\]
This is strictly positive on any compact band \(V_2(P)\in[\delta_1,A/2-\delta_2]\) with \(\delta_1,\delta_2>0\). Indeed for planar \(P\) it is at least \(V_2(P)/A>0\). A full-dimensional proper \(P\subsetneq K\) has positive new boundary area inside \(\operatorname{int}K\): the segment from an interior point of \(P\) to a point of \(\operatorname{int}K\setminus P\) gives a boundary point in \(\operatorname{int}K\), and a neighborhood of a boundary point of a full-dimensional compact convex set has positive surface measure. Thus \(2V_2(P)-a(P)>0\). Blaschke compactness consequently gives a uniform positive lower bound \(\tau\) on this band.

The [vacancy grid](random-polytope-wall-surface-tails.md) has at most \(\exp(C_\epsilon\log n)\) possible inner vacant wall unions \(E\) with \(\mu(E)\ge (1-\epsilon)U(Q_n)-C_\epsilon n^{-2}\), for each configuration. On the compact band the chosen set therefore satisfies
\[
 \theta_0 D(Q_n)\le
          \frac{\mu(E)+C_\epsilon n^{-2}}{1-\epsilon}-\tau.
\]
Sum the exponential weight over all such grid choices and use the Poisson vacancy probability \(e^{-n\mu(E)}\). Since \(\mu(E)\le1\), choosing fixed \(\epsilon\) with \(\epsilon/(1-\epsilon)<\tau/2\) makes the whole band contribution \(e^{-\Omega(n)}\). No uniqueness of a minimizing hull or continuity of the strict-tail rate is used.

## 3. Near-full hulls give the ordinary ideal pressure

For small \(U\), the strict small-loss flux inequality of the moment-domain proposition yields \(D(P)\le \rho_0 U(P)\) for some uniform \(\rho_0<A/2\). The same vector field as in §1 gives this directly, by subtracting flux on \(P\) from flux on \(K\): the removed old area is \(A U(P)\), the new area is subtracted at most with unit coefficient, and \(\operatorname{Vol}_3(K\setminus P)=O(U(P)^{3/2})\) by the earlier wall-mass geometry. Equivalently, \(2D(P)\le (1-b)A U(P)+O(U(P)^{3/2})\). Small \(U\) forces full dimension by that geometry. Reducing the fixed \(\delta_2\) if necessary, \(D(P)\le\rho_0 U(P)\) also holds when \(D(P)\le\delta_2\) and \(U\) is not small, simply by the positive lower bound on that \(U\)-range.

For configurations satisfying \(D(Q_n)\le\delta_2\), the same vacancy grid gives \(\Pr(X_n>t,\ D(Q_n)\le\delta_2)\le \exp(C\log n-\theta_1 t)\) for some \(\theta_1=(1-\epsilon)/\rho_0>\theta_0\), uniformly in \(t\). Hence if \(T_n/\log n\to\infty\), \(T_n=o(n)\), the critical moment contribution of \(T_n<X_n\le n\delta_2\) is bounded by \(\exp(C\log n-(\theta_1-\theta_0)T_n)\) times a fixed constant. By the strict small-loss gap, \(\kappa_*>\theta_0\). The [truncated theorem](random-polytope-wall-surface-mean-arbitrary-upper.md) is therefore valid at \(\theta=\theta_0\) and yields \(\lim (\log n)^{-1}\log\mathbb E[e^{\theta_0X_n};X_n\le T_n]=\Lambda(\theta_0)\). Combine it with §§1–2 and the negligible intermediate contributions to obtain (1).

In the unit cube, the [cube mean calculation](random-polytope-wall-surface-cube-cutoff.md) gives \(m=12(2-\sqrt2\log(1+\sqrt2))>6\) (since \(\log(1+\sqrt2)=\operatorname{arsinh}(1)<1\)). Jensen on the ideal block implies \(\Lambda(1/3)\ge m/3>2\). This only identifies the critical pressure with the ideal pressure, not an explicit closed form for that coupled-angle function. \(\square\)

**Literature check.** The closest boundary-polytope sampling paper found is Reitzner, Schütt and Werner, [The Convex Hull of Random Points on the Boundary of a Simple Polytope](https://doi.org/10.1007/s00454-022-00460-2), about expected face counts and missing volume, not the critical Laplace transform here. Grote and Thäle [study concentration and moderate deviations for Poisson polytopes](https://arxiv.org/abs/1508.04994) in the interior-ball and spherical models; that is a different regime. The novelty of the \(\max\{\Lambda,2\}\) endpoint assertion is subject to further search rather than a literature-exhaustion claim.
