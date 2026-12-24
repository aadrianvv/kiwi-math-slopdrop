# Linear tests for the Dubiner distance and the sharp gap to intrinsic distance

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r258.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

This addresses conjecture (3.9) of Bos–Levenberg–Waldron and Levenberg's Problem 6.

Let $K=-K$ be a convex body in $\mathbb R^d$, with polar $K^\circ=\{w: |w\cdot x|\le1\text{ for all }x\in K\}$. For $a,b\in K$ the Dubiner distance is
$$
d_D(a,b)=\sup_{\deg p\ge1,\ \|p\|_K\le1}
 \frac{|\arccos p(a)-\arccos p(b)|}{\deg p},
$$
using real polynomials. Write $d_M$ for the inner distance on $\operatorname{int}K$ obtained by integrating the Markov metric
$$
\delta_M(x;v)=\sup_{\deg p\ge1,\ \|p\|_K\le1,\ |p(x)|<1}
 \frac{|D_vp(x)|}{\deg p\sqrt{1-p(x)^2}}.
$$
That is, take the infimum of $\int\delta_M(\gamma(t);\gamma'(t))\,dt$ over piecewise $C^1$ curves in the interior with the given endpoints. Write $d_B$ for the length distance obtained in the same way from the normal derivative of the Siciak–Zaharjuta extremal function (the Baran metric).

Bos, Levenberg and Waldron [1, Proposition 3.6] proved in this setting that $d_M$ is both the inner distance associated to $d_D$ and the Baran distance $d_B$. They conjectured [1, (3.9)] that $d_D=d_M$, as holds for ellipsoids and boxes. They already distinguish the nonsymmetric example of a simplex [1, p. 7]. Our counterexample is centrally symmetric. Levenberg [2, Problem 6] asked the same question.

**Theorem.** For all $a,b\in K$ the supremum defining $d_D$ is already achieved using linear polynomials:
$$
d_D(a,b)=
\max_{w\in K^\circ}|\arccos(w\cdot a)-\arccos(w\cdot b)|. \tag{1}
$$
In the interior the sharp comparison is
$$
d_D(a,b)\ \le\ d_M(a,b)=d_B(a,b)\
 \le\ \pi\sin\left(\frac{d_D(a,b)}2\right). \tag{2}
$$
For each $0<D<\pi$ the supremum of $d_M(a,b)$ subject to $d_D(a,b)\le D$, even over smooth planar centrally symmetric bodies of positive curvature and interior points, is $\pi\sin(D/2)$. In particular the conjecture is false, and the sharp supremum of $d_M/d_D$ over distinct points is $\pi/2$.

## 1. The clipped ellipse

Put $2r$ equal to the right side of (1). The cases $2r=0$ and $2r=\pi$ in (1) are immediate since linear functionals separate points and all Dubiner terms are at most $\pi$. Suppose $0<r<\pi/2$ and set $c=\cos r$, $s=\sin r$. Define
$$
T(x,y)=x\frac{a+b}{2}+y\frac{a-b}{2},\qquad
K_r=\{(x,y): |x|\le1,\ c^2x^2+s^2y^2\le1\}.
$$
We claim $T(K_r)\subset K$. Indeed, for $w\in K^\circ$ write
$$
\arccos(w\cdot a)=\phi-h,\qquad
\arccos(w\cdot b)=\phi+h,\qquad |h|\le r .
$$
Then $w\cdot T(x,y)=ux+vy$, where $u=\cos\phi\cos h$, $v=\sin\phi\sin h$. Consequently
$$
|w\cdot T(x,y)|^2\le x^2\cos^2h+y^2\sin^2h
 \le\max\{x^2,c^2x^2+s^2y^2\}.
$$
This proves the claim by polarity.

## 2. Alternation across a missing arc

For $p$ of degree $n$ and norm at most one on $K$, let
$$
q(\theta)=p\big(T(\cos\theta/c,\sin\theta/s)\big).
$$
This is a real trigonometric polynomial of degree at most $n$, with $q(r)=p(a)$ and $q(-r)=p(b)$. Section 1 shows that $|q(\theta)|\le1$ whenever $\operatorname{dist}(\theta,\pi\mathbb Z)\ge r$. We do not assume any estimate in the two gaps.

Suppose that, after reversing $\theta$ if necessary,
$$
\arccos q(r)-\arccos q(-r)>2nr.
$$
By multiplying $q$ by a constant slightly below one, keep the strict inequality but make the bound strict on the allowed arcs. Choose
$$
\arccos q(-r)+nr<\beta<\arccos q(r)-nr .
$$
Thus $nr<\beta<\pi-nr$. All $2n$ extrema of $g(\theta)=\cos(n\theta+\beta)$ in a period belong to the allowed arcs: their points $(j\pi-\beta)/n$ have distance greater than $r$ from $\pi\mathbb Z$. Hence $q-g$ strictly alternates signs at successive extrema. But between the consecutive extrema $-\beta/n$ and $(\pi-\beta)/n$ the signs of $q-g$ at
$$
-\beta/n,\quad -r,\quad r,\quad (\pi-\beta)/n
$$
are respectively $-,+,-,+$. There are at least three zeros in that interval instead of one, giving more than $2n$ distinct zeros in a period, impossible. This proves the upper bound in (1); the reverse bound uses the linear tests themselves.

## 3. The length comparison

We recall the infinitesimal formula of [1]:
$$
\delta_M(x;v)=\max_{w\in K^\circ}
   \frac{|w\cdot v|}{\sqrt{1-(w\cdot x)^2}} . \tag{3}
$$
For completeness, the right side $\lambda$ is attained and is a lower bound. If $v\ne0$, the ellipse $x\cos t+(v/\lambda)\sin t$ lies in $K$ by testing every $w\in K^\circ$. Restrict any admissible $p$ to this ellipse and apply the trigonometric Bernstein–Szegő inequality at $t=0$ to get the upper bound. The case $v=0$ is trivial.

Integrating (3) and using (1) gives $d_D\le d_M$. For the reverse comparison take distinct interior points, so $0<r<\pi/2$. Follow the segment $\gamma(t)=T(1,\cos t)$, $0\le t\le\pi$. For a fixed $w$ use the corresponding $u,v,\phi,h$ of §1. If $h\ne0$, then
$$
\begin{aligned}
1-(u+v\cos t)^2-\frac{v^2\sin^2 t}{\sin^2h}
 &=\big(\cos\phi\sin h-\sin\phi\cos h\cos t\big)^2\ \ge\ 0.
\end{aligned}
$$
Thus $|(w\cdot\gamma)'|\le s\sqrt{1-(w\cdot\gamma)^2}$; this also holds for $h=0$, when $v=0$. By (3) this entire path has length at most $\pi s$, proving (2).

## 4. Sharpness and the counterexample

Fix $0<r<\pi/2$ and use the planar body $K_r$ of §1 itself. At the two corners $(1,\pm1)$ its Dubiner distance is $2r$: the linear polynomial $s y$ gives this value, and the alternation argument of §2 applies with $T$ the identity. By scaling the points to
$$
a_t=(t,t),\qquad b_t=(t,-t),\qquad 0<t<1,
$$
we thus get $d_D(a_t,b_t)\le2r$ since $tK_r\subset K_r$.

Lift $\operatorname{int}K_r$ to the upper hemisphere by
$$
W(x,y)=\big(cx,sy,\sqrt{1-c^2x^2-s^2y^2}\big).
$$
Every curve has Markov length at least the spherical length of its lift. Indeed all linear tests $w=(c\alpha,s\beta)$ with $\alpha^2+\beta^2=1$ are admissible. Writing $X=(cx,sy)$, their maximum in (3) is
$$
\sup_{|\xi|=1}\frac{|\xi\cdot X'|}{\sqrt{1-(\xi\cdot X)^2}}
=\sqrt{|X'|^2+\frac{(X\cdot X')^2}{1-|X|^2}}=|W'|.
$$
The middle identity follows from Cauchy–Schwarz in the positive definite form $I-XX^\top$, whose inverse is $I+XX^\top/(1-|X|^2)$.

Throughout this lift, the last two components have radius $\sqrt{1-c^2x^2}\ge s$. Their polar angle in $(0,\pi)$ must go from $\theta_t$ to $\pi-\theta_t$, where
$$
\theta_t=\arctan\frac{\sqrt{1-t^2}}{s t}.
$$
Thus
$$
s(\pi-2\theta_t)\ \le\ d_M(a_t,b_t)\ \le\ \pi s,
\qquad d_M(a_t,b_t)\to\pi s\quad(t\uparrow1).
$$
The segment bound is therefore sharp as a supremum at $D=2r$. Since $\pi\sin r>2r$ for $0<r<\pi/2$, this disproves the conjecture using interior points. For a concrete example take $r=\pi/4$ and $t=10/\sqrt{101}$: then $\theta_t=\arctan(\sqrt2/10)<\sqrt2/10$, so $d_M\ge\pi/\sqrt2-1/5>\pi/2\ge d_D$.

Finally one can impose smoothness and positive curvature. For integers $j\ge1$ put
$$
K_{r,j}=\{(x,y):x^{2j}+(c^2x^2+s^2y^2)^j\le1\},
\qquad t_j=2^{-1/j}.
$$
The defining function has nonzero gradient and positive definite Hessian on the boundary. Since $t_j K_r\subset\operatorname{int}K_{r,j}\subset K_r$, the same scaled points $a_{t_j},b_{t_j}$ are interior. Their Dubiner distance on $K_{r,j}$ is at most $2r$ by restriction to $t_j K_r$, and the hemisphere lower bound is unchanged. This proves the sharp profile claimed in the theorem. Letting $r\downarrow0$ gives the sharp ratio. $\square$

## Sources

1. L. Bos, N. Levenberg and S. Waldron, [Pseudometrics, distances and multivariate polynomial inequalities](https://doi.org/10.1016/j.jat.2008.02.002), *J. Approx. Theory* **153** (2008), 80–96. See the [authors' preprint, Proposition 3.6 and conjecture (3.9)](https://www.math.auckland.ac.nz/~waldron/Preprints/PseudoMetric/pseudometric.pdf#page=17). The conjecture concerns **distances**, not the already established equality of infinitesimal metrics.
2. N. Levenberg, [Questions on multivariate polynomials, distances and pseudo-metrics](https://www.renyi.hu/~revesz/OpenProblems.pdf#page=5), Problem 6, in the Bonami–Révész–Saffari working group's open problems, June 2007.
