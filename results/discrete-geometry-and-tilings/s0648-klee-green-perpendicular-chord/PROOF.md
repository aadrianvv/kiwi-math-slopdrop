# The sharp perpendicular-support chord bound in Klee’s K19

Research draft, 18 December 2026. Let \(D(K)\) be the Euclidean diameter of a planar convex body, and \(C(K)\) the greatest distance between two points lying on support lines whose outward normals are perpendicular. In terms of support faces \(F_K(u)\),
\[
C(K)=\max_{\substack{u,v\in S^1\\u\cdot v=0}}\max_{x\in F_K(u),\,y\in F_K(v)}|x-y|.
\]
This agrees with \(D_{\pi/2}\) for the rays of support: issuing from the intersection of the lines, the two rays into the containing right-angle wedge contain the two support faces. Face endpoints are permitted, as in the literal chord definition.

**Theorem.** The greatest universal lower bound for \(C(K)/D(K)\) is
\[
\boxed{\frac1{2a_*}=0.6765120518997\ldots,\qquad a_*=\cos a_*=0.7390851332151\ldots,\quad 0<a_*<1.}
\]
It is attained, and the extremizer is unique up to Euclidean similarities. The construction is an explicit piecewise smooth strictly convex body; no smoothness or strict convexity is assumed in the inequality or equality case.

This answers the main extremal question of [Klee's 1960 K19, printed p.52](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=56). That problem credits John W. Green, *Portugaliae Math.* **11** (1952), 51–55, with the earlier lower bound \((\sqrt7-1)/3\). [Santaló 1955](https://inmabb.criba.edu.ar/revuma/pdf/v17/p217-222.pdf) confirms the same literal support-ray definition and studies minimum curvature radius/mean chord in terms of perimeter, area or minimum width; it does not give the sharp diameter-normalized value. [Jerónimo-Castro–Yee-Romero 2016](https://doi.org/10.4169/amer.math.monthly.123.8.817) and [2019](https://doi.org/10.1007/s00010-018-0611-2) concern maximum chords normalized by **minimum width**, not diameter. I did not find the constant or rigidity in focused literature and public research-repository searches. Klee's other K19 question (intersections of translations/reflections) is unrelated.

## 1. Reflection symmetrization and an exact support integral

For each normal, support faces add under Minkowski addition. Thus \(C\) is subadditive under Minkowski addition by the triangle inequality, and positively homogeneous. Pick a diameter of \(K\), translate its midpoint to the origin and align it with the horizontal axis. The width in direction \(e_1\) equals \(D(K)\). Average the four reflections in the two axes by Minkowski addition and divide by four, obtaining an unconditional body \(\bar K\). The horizontal width stays \(D(K)\), and \(C(\bar K)\le C(K)\). Indeed the horizontal width is preserved by each reflection; the ordinary diameter also does not grow under averaging, so \(D(\bar K)=D(K)\).

It suffices to bound the horizontal half-width \(a\) of any unconditional \(K\) after scaling to \(C(K)=1\). This normalization is possible: for example the unconditional body has positive chord length between its horizontal and vertical supporting axial points. Write \(b=h_K(\pi/2)>0\) for its vertical half-width. The support faces at angles \(0,\pi/2\) contain \((a,0),(0,b)\) by reflection and convexity. In particular
\[
a^2+b^2\le1.
\]
For a.e. \(t\in[0,\pi/2]\), the support function \(h(t)\) is differentiable, with unique support point
\[
(x(t),y(t))=(h(t)\cos t-h'(t)\sin t,\ h(t)\sin t+h'(t)\cos t).
\]
For \(0<t<\pi/2\) these coordinates are nonnegative by unconditionality. For \(0<t<\pi/4\), put \(s=\pi/2-t\), and for the a.e. values where both support points are determined put
\[
X(t)=x(t)+x(s),\qquad Y(t)=y(s)-y(t).
\]
The horizontal-crossing quarter chord (from normal \(t\) to normal \(t+\pi/2\)) has displacement \((-X(t),Y(t))\), by reflection in the vertical axis. Thus \(X^2+Y^2\le1\) and \(Y\le b\le\sqrt{1-a^2}\). No positivity assumption on \(Y\) is needed.

The key exact identity uses absolute continuity of the Lipschitz support function:
\[
\begin{split}
\int_0^{\pi/4}(\sin(2t)X(t)+\cos(2t)Y(t))\,dt
&=\int_0^{\pi/2}(\sin(2t)x(t)-\cos(2t)y(t))\,dt\\
&=-\int_0^{\pi/2}(h(t)\cos t)'\,dt=a. \tag{1}
\end{split}
\]
The first equality substitutes \(s=\pi/2-t\) for the reflected terms; the second is the support point formula. This handles nonsmooth bodies directly.

## 2. The sharp upper bound on diameter

Let \(B_a=\sqrt{1-a^2}\) and \(t_a=\frac12\arcsin a\). For a fixed \(t\in[0,\pi/4]\), maximize \(\sin(2t)X+\cos(2t)Y\) over the unit disk restricted by \(Y\le B_a\). The unconstrained maximizer is \((\sin(2t),\cos(2t))\). If \(t<t_a\) it is cut off and the maximizer is \((a,B_a)\), since at fixed \(Y\) one takes the largest available \(X\) and the resulting objective increases up to \(Y=\cos(2t)\). Apart from possible endpoints these maximizers are unique. Hence (1) gives
\[
a\le\int_0^{t_a}\big(a\sin(2t)+B_a\cos(2t)\big)\,dt+\int_{t_a}^{\pi/4}1\,dt
=\frac a2+\frac\pi4-\frac12\arcsin a.
\]
Thus \(a+\arcsin a\le\pi/2\), or \(a\le a_*\). Returning to the original body and scaling yields \(D(K)\le2a_*C(K)\).

## 3. Construction attaining the bound

Put \(t_0=\frac12\arcsin a_*\) and \(b_*=\cos(2t_0)\); then \(a_*=\pi/2-2t_0=\sin(2t_0)\). In the first quadrant define
\[
q(t)=(x(t),y(t))=(a_*,0)+\int_0^t r(v)(-\sin v,\cos v)\,dv,\qquad
r(v)=2\sin v\,{\bf1}_{[t_0,\pi/2-t_0]}(v).
\]
Indeed \(x(\pi/2)=a_*-(\pi/2-2t_0)=0\) and \(y(\pi/2)=\cos(2t_0)=b_*\) by direct integration. Reflect this arc in both axes to obtain a continuous closed curve \(q(t)\) with period \(2\pi\) and outward-normal indexing. Its a.e. derivative is a nonnegative multiple of \((-\sin t,\cos t)\), by the reflected construction. For any angle \(t\) the scalar projection \(q(v)\cdot(\cos t,\sin t)\) decreases as \(v\) runs from \(t\) to \(t+\pi\) and increases to its same starting value by \(t+2\pi\). Wherever another point of the curve gives the same maximum, the corresponding intervening monotone half-arc (or terminal part of the increasing half-arc) had radius zero a.e. and so is a constant location. Therefore the convex hull \(K_*\) has unique support point \(q(t)\) at every normal, and the arc is precisely its boundary under this indexing. The four axial points give nonempty interior.

For \(0\le t\le\pi/4\) again write \(s=\pi/2-t\). When \(t\le t_0\), the two quadrant points are \((a_*,0)\) and \((0,b_*)\); both types of quarter chord discussed below have length \(1\). When \(t_0\le t\le\pi/4\), direct integration gives
\[
\begin{array}{ll}
x(t)+x(s)=\sin(2t),& y(s)-y(t)=\cos(2t),\\
x(t)-x(s)=\pi/2-2t,& y(s)+y(t)=b_*.
\end{array} \tag{2}
\]
Indeed \(y(t)=\sin^2t-\sin^2 t_0\) in the active interval, and \(x(t)=a_*-(t-t_0)+(\sin(2t)-\sin(2t_0))/2\). Thus the horizontal-crossing chord has length exactly \(1\) and the vertical-crossing chord has length \(\sqrt{(\pi/2-2t)^2+b_*^2}\le1\). These exhaust all perpendicular-support chords: by the axis reflections the first normal may be in the first quadrant, its other normal is then its positive or negative quarter-turn, and interchanging \(t\) and \(\pi/2-t\) preserves both norms. Therefore \(C(K_*)=1\). The width \(2a_*\) realizes the diameter by the universal bound.

## 4. Equality for every extremizer

We first record a support-function identity. If two bodies have equal **vectors** of horizontal-crossing chords from normal \(t\) to \(t+\pi/2\) for a.e. \(t\in(0,\pi/2)\), set \(f=h_1-h_2\). Their support point difference at \(t\) is \(f(t)u(t)+f'(t)u'(t)\). Since \(u(t+\pi/2)=u'(t)\) and \(u'(t+\pi/2)=-u(t)\), equality of the chord vectors is precisely
\[
f(t+\pi/2)=f'(t),\qquad f'(t+\pi/2)=-f(t)\qquad\hbox{a.e.}
\]
Thus \(f''=-f\) in distributions in the first quadrant, and the solutions are \(A\cos t+B\sin t\). For instance \(f'\) has an absolutely continuous representative from this identity, and the elementary ODE yields the formula. The first displayed identity extends the same form to the second quadrant, with endpoints given by continuity. The argument applies identically with \(t\) shifted by \(\pi\), when chord equality is given there too.

If an unconditional body normalized by \(C=1\) has \(a=a_*\), the nonnegative pointwise deficits in §2 vanish a.e. in (1). Thus its horizontal chord vectors coincide with (2) for a.e. \(t\in(0,\pi/4)\), also for a.e. \(t\in(\pi/4,\pi/2)\) by reflection and swapping the two quadrant points. Moreover \(b=b_*\) since \(Y=b_*\) a.e. in the nonempty early interval and \(Y\le b\le b_*\). The preceding support identity applied to \(K_*\) gives a translation-linear difference on the upper half-circle. It is zero at \(0,\pi/2\), hence zero throughout; reflection makes it zero everywhere. So the unconditional extremizer is exactly \(K_*\).

Now align any extremizer's diameter horizontally, scale to \(C(K)=1\), and use its reflection average \(\bar K\). The width and bound imply \(C(\bar K)=1\), hence \(\bar K=K_*\). At a.e. \(t\) in the first quadrant and its \(\pi\)-translate, the horizontal chord vector of \(K_*\) is the average of the four corresponding vectors of the reflected copies of \(K\). Each has norm at most \(1\), and the average has norm \(1\). Strict convexity of the Euclidean disk forces all four vectors to equal this average. In particular the original \(K\) has the needed vector equality. The support identity shows that \(h_K-h_{K_*}\) is a translation-linear form on each open half-circle. Every support face of \(K\) must be a point: a nontrivial support segment would survive the Minkowski average at the same normal, contrary to the construction. Hence \(h_K\) is \(C^1\), as the unique support point varies continuously with the normal by compactness; the same holds for \(h_{K_*}\). Matching the value and derivative at angle zero makes the two translation-linear forms agree. Thus \(K\) is a translate of \(K_*\) in this normalization. This proves the equality characterization.