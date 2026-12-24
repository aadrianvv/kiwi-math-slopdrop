# Sharp first two coefficients in a lattice-point bound by intrinsic volumes

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r203.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## Statement and source

M. Henk, [*Bounds on the lattice point enumerator of convex bodies*, Oberwolfach Report 39/2004, p. 2089](https://ems.press/content/serial-article-files/45962#page=23), asks whether the leading two coefficients in Wills' proposed upper bound can be retained in every dimension with a dimension-dependent constant on the lower intrinsic volumes. The answer is yes.

Use the intrinsic volumes normalized by
$$
 |K+rB|=\sum_{j=0}^n\kappa_{n-j}r^{n-j}V_j(K)
$$
where $B$ is the Euclidean unit ball, $|\cdot|$ denotes volume and $\kappa_i$ the volume of the Euclidean $i$-ball. Thus $V_n(K)=|K|$ and $V_{n-1}(K)$ is half the surface area of a full-dimensional body. Put $G(K)=\#(K\cap\mathbb Z^n)$, counting boundary points.

**Theorem.** For each $n\ge2$ there is $C_n<\infty$ such that every nonempty compact convex set $K\subset\mathbb R^n$ satisfies
$$
 \boxed{\quad
 \bigl|G(K)-|K|\bigr|\ \le\ \frac n2 V(K[n-1],B_1)+C_n\sum_{j=0}^{n-2}V_j(K)
 \ \le\ V_{n-1}(K)+C_n\sum_{j=0}^{n-2}V_j(K).
 \quad} \tag{1}
$$
Here $B_1=\{x:\sum_i|x_i|\le1\}$, and $V$ is mixed volume in the convention that $nV(K[n-1],L)$ is the coefficient of $t$ in $|K+tL|$. The second inequality follows from $B_1\subseteq B$ and mixed-volume monotonicity. For a polytope of full dimension, the first main term is
$$
 \frac12\sum_{F\ {\rm facet}} |F|_{n-1}\,\|\nu_F\|_\infty
$$
by the mixed-volume facet formula, where $\nu_F$ is the outer unit normal. We use only standard mixed-volume facts (polynomiality, monotonicity and the facet formula; see R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Chapter 5).

Both leading coefficients in the upper bound are sharp: for integers $N\to\infty$ and $K=[0,N]^n$ one has $G(K)=(N+1)^n$, both surface terms equal $nN^{n-1}$, and the sum of the lower intrinsic volumes is $O_n(N^{n-2})$. In dimension one the corresponding estimate is the elementary interval bound $\bigl|G(K)-|K|\bigr|\le1$.

The independent [coordinate-box theorem](ENCLOSING-BOX.md) gives a second proof of the requested upper bound with explicit coefficients and proves the enclosing-box conjecture attributed to Ehrhart by Henk. That proof uses a different surface term and does not assert the two-sided estimate (1).

## Prior work and what is new

* The unmodified claim $G(K)\le\sum_j V_j(K)$ is false. See [Betke and Henk, *Intrinsic volumes and lattice points of crosspolytopes*](https://page.math.tu-berlin.de/~henk/preprints/betke%20henk%26intrinsic%20volumes%20and%20lattice%20points%20of%20crosspolytopes.pdf#page=2), who also recall the classical lower bound $G(K)\ge V_n(K)-V_{n-1}(K)$ of Bokowski, Hadwiger and Wills. The latter needs no lower-order remainder. The point of the lower side of (1) is the smaller anisotropic surface term, not the isotropic lower bound.
* [Betke and Böröczky, *Asymptotic Formulae for the Lattice Point Enumerator*, Theorem D, p. 228](https://doi.org/10.4153/CJM-1999-012-9) already give, on $\mathbb Z^n$, the two-sided main term $nV(K[n-1],H)$ with error $o(\operatorname{area}(\partial K))$ as the inradius tends to infinity, whenever $h_H(v)\ge1/2$ for every primitive integer vector $v$. Here $h_H(v)=\max_{x\in H}\langle v,x\rangle$. Taking $H=\tfrac12 B_1$ gives exactly the anisotropic main term in (1). The difference is the **uniform bound by lower intrinsic volumes** for every $K$, with no inradius condition. For example, on dilates $tK$ of a fixed full-dimensional body this is an $O_K(t^{n-2})$ remainder instead of $o_K(t^{n-1})$.
* [Henk and Wills, *A Blichfeldt-type inequality for the surface area*, Theorem 1.1](https://arxiv.org/pdf/0705.2088#page=1) give the upper bound $G(K)<|K|+\tfrac{\sqrt n+1}{2}(n-1)!\operatorname{area}(\partial K)$ when $K\cap\mathbb Z^n$ affinely spans. It has no lower-order terms but a larger surface coefficient.
* The separate manuscript *Universal lattice-point enlargements*, §§3–4, generalizes the upper-side crossing argument to more support functions. Its estimate (3) with $H=\tfrac12 B_1$ recovers the upper side of (1) with error $C V_{n-2}(K+\rho B)$, a fixed positive linear combination of the same lower intrinsic volumes by Steiner's formula. That is shared content, not a second answer to Henk's question. The proof below does not rely on that manuscript.

See the [literature assessment](../../../review/reports/r203.md#5-prior-work) for the distinction between the asymptotic lattice surface area and the continuous anisotropic term in (1).

## 1. An oscillation estimate

Write $m=n-1$. Split the coordinates as $(y,s)\in\mathbb R^m\times\mathbb R$, allowing any signed coordinate permutation, and let $D$ be the projection of $K$ onto $y$-space. Put $Q_a=a+[-1/2,1/2]^m$ for $a\in\mathbb Z^m$. For a concave globally $L$-Lipschitz function $F$ on $\mathbb R^m$, write
$$
 \omega_a=\operatorname{diam}\bigcup_{y\in Q_a}\partial^+F(y)
$$
with Euclidean diameter and $\partial^+$ the set of slopes of supporting affine majorants at the given point. We claim
$$
 \sum_{a:Q_a\cap D\ne\varnothing}\omega_a
 \ \le\ c_n L\sum_{j=0}^{n-2}V_j(K). \tag{2}
$$
Throughout, $c_n$ denotes a finite positive constant depending only on $n$, not necessarily the same at each occurrence.

Let $g=-F$. Subtract from $g$ a supporting affine function at $a$ to get a nonnegative convex function $g_0$ vanishing at $a$. If $x\in Q_a$ and $p$ is a subgradient of $g_0$ at $x$, then
$$
 \tfrac12|p_i|\le \max_{\pm}g_0(x\pm e_i/2)
 \le \max_{v\in\{-1,1\}^m}g_0(a+v).
$$
The second inequality uses convexity on $a+[-1,1]^m$. Consequently
$$
 \omega_a\le c_n\sum_{v\in\{-1,1\}^m}
 [g(a+v)+g(a-v)-2g(a)].
$$
The terms are nonnegative. For fixed $v$, on each line $a+\mathbb Z v$ the sum of the displayed second differences over any finite set is at most $2L\sqrt m$, by telescoping over a containing integer interval and using the Lipschitz bound.

To count the lines, label them by the integer vectors
$$
 T(y,s)=(y_i-v_i v_m y_m)_{i<m}.
$$
Equal labels of base lattice points mean precisely that they differ by an integer multiple of $v$. For the lines needed in (2) these labels lie in $TK+[-1,1]^{m-1}$. Placing disjoint-interior unit cubes at the labels bounds their number by
$$
 |T(K+2\sqrt n\,B)|_{n-2},
$$
because $T$ acts as the identity on the first $m-1$ coordinates. For $n=2$ this count is simply one. Otherwise, writing $H=(\ker T)^\perp$, this last volume is $\sqrt m$ times the $(n-2)$-volume of the orthogonal projection of $K+2\sqrt n B$ onto $H$, by $\det(TT^T)=m$.

For any compact convex $A$ and orthonormal basis $e,f$ of $H^\perp$, the volume of the projection of $A$ onto $H$ is the coefficient of $st$ in $|A+s[0,e]+t[0,f]|$, by successive extrusion. By mixed-volume monotonicity it is at most the coefficient of $st$ in $|A+(s+t)B|$, namely $2\kappa_2 V_{n-2}(A)$. Taking $A=K+2\sqrt n B$ and comparing the coefficient of $r^2$ in $|K+(2\sqrt n+r)B|$ gives the bound $c_n\sum_{j=0}^{n-2}V_j(K)$. This proves (2).

## 2. Split the discrepancy at boundary crossings

For now let $K$ be a full-dimensional polytope with **no boundary lattice points**. For each lattice point $z$ integrate
$$
 {\bf1}_K(z)-{\bf1}_K(x)
$$
over its unit cube $z+[-1/2,1/2]^n$ and sum over $z$. This gives $G(K)-|K|$. For almost all $x$ in each cube the integrand is the sum of the signed crossings of $\partial K$ by the segment from $z$ to $x$, counting exits as $+1$ and entries as $-1$. There are at most two crossings. The exceptional $x$ on the boundary or with a segment hitting a lower-dimensional face form a null set: the cone from $z$ through each face of dimension $\le n-2$ has dimension at most $n-1$. A tangency in a facet interior requires the line to lie in its hyperplane, again a null set. All nonzero contributions come from finitely many cubes.

For each signed axis $e\in\{\pm e_i:1\le i\le n\}$ put
$$
 w_e(\nu)=\frac{(\nu\cdot e-b)_+}{\sum_{e'}(\nu\cdot e'-b)_+},
 \qquad b=\frac1{2\sqrt n}.
$$
On the unit sphere these are nonnegative Lipschitz functions summing to one, since the denominator is at least $b$. Allocate each signed crossing to the axes with these weights evaluated at its outer unit normal. Crucially, a segment with two crossings is split at the two points **separately**, even if they are very close together.

Fix $e$, taking $s$ to increase in direction $e$. All crossings with positive weight for this axis are on the upper graph
$$
 f(y)=\max\{s:(y,s)\in K\},\qquad y\in D.
$$
Write $w(y)$ for $w_e$ of the outer unit normal on this graph, defined almost everywhere on $D$. Let $A_a$ be the integrated signed contribution allocated to $e$ from all centers $(a,k)$, $k\in\mathbb Z$. We will show
$$
 |A_a|\ \le\ \frac12\int_{Q_a\cap D} w(y)\,dy+c_n\omega_a \tag{3}
$$
for the oscillations of a single globally Lipschitz function depending on $K$ and $e$, with Lipschitz constant bounded just in terms of $n$.

## 3. Truncating steep graph slopes

Write $h_K(v)=\max_{x\in K}\langle v,x\rangle$. Set $M=2\sqrt n+2$ and let
$$
 F(y)=\min_{\|p\|_\infty\le M}
       \big(h_K((-p,1))+p\cdot y\big).
$$
This infimum of affine functions is concave, globally $M\sqrt m$-Lipschitz, and majorizes $f$ on $D$. If $p$ is a supporting slope for $f$ at $y\in D$ (the majorization need only hold on $D$) and $\|p\|_\infty\le M$, then $F(y)=f(y)$ and $p\in\partial^+F(y)$, directly from the defining plane. In particular at an upper facet with positive weight the slope $p$ satisfies $|p|<2\sqrt n$ since the normal is $(-p,1)/\sqrt{1+|p|^2}$.

If there is no positively weighted upper facet point over $Q_a$ in a facet's relative interior, $A_a=0$. Otherwise choose such a point over $y_0\in Q_a\cap\operatorname{int}D$ with slope $p_0$. All crossings counted with positive weight for this column lie on the graph of $F$ over $Q_a$, whose heights range over an interval of bounded length depending only on $n$. Thus at most $c_n$ integer centers in the column can contribute; each contributes at most two in absolute value after integration. In particular (3) follows at once if $\omega_a\ge1$.

Suppose now that $\omega_a<1$. Then
$$
 Q_a\subset\operatorname{int}D,\qquad F=f\text{ on }Q_a,
 \qquad\text{all upper facet slopes there belong to }\partial^+F
 \text{ at their points of contact}. \tag{4}
$$
Here is the detail that handles both steep edges and the edge of the projection. On $D$ the graph is the minimum of the finitely many upper facet planes, by the inequality representation of $K$. Along a segment from $y_0$ in $D\cap Q_a$, one can follow active slopes successively, interpolating linearly between slopes wherever active planes tie. Indeed the restrictions are finitely many affine functions of one variable, and at a switch every convex combination of the two slopes supports at the switching point. The same interpolation allows any chosen active slope at the end. At a point $y$ on $\partial D$ a supporting slope $p$ can also be continued without bound along $p-t u$, $t\ge0$, with $u$ an outer normal to $D$ there, since $-u\cdot(y'-y)\ge0$ on $D$. Thus if $Q_a$ reached $\partial D$ or any active slope of sup norm at least $M$, some supporting slope of sup norm exactly $M$ would occur along such a segment. It would belong to $\partial^+F$ there and have distance at least $M-\|p_0\|_\infty>1$ from $p_0$, a contradiction. This proves (4).

## 4. One column and the surface coefficient

Under (4), freeze the weight at $w_0=w_e((-p_0,1)/\sqrt{1+|p_0|^2})$. Every upper graph crossing in the column, including those with zero weight, has weight differing from $w_0$ by at most $c_n\omega_a$, by (4) and Lipschitz continuity. All such crossings are now in a bounded number of cubes as above. Thus replacing the weights on **all upper crossings** by $w_0$ costs at most $c_n\omega_a$.

The unweighted signed count of upper crossings equals the indicator difference for the hypograph $s\le f(y)$: throughout the segment the horizontal coordinates stay inside $D$, and locally at each upper facet the sign for $K$ is the same as the hypograph sign. The null exceptional cases are as in Section 2; no center on the upper graph is possible by the boundary assumption. Consequently its integral summed over $k$ equals
$$
 \begin{aligned}
 &\sum_{k\in\mathbb Z}\left({\bf1}_{k\le f(a)}
  -\int_{Q_a}\int_{k-1/2}^{k+1/2}{\bf1}_{s\le f(y)}\,ds\,dy\right)\\
 &\hspace{15mm}=\lfloor f(a)\rfloor+\tfrac12-\int_{Q_a} f(y)\,dy .
 \end{aligned}
$$
For instance, truncate symmetrically at $|k|\le N$ with $N$ larger than all absolute heights plus one; all other summands vanish. Since $f=F$ on $Q_a$, comparison with supporting slopes at $a$ and $y$ gives
$$
 |f(y)-f(a)-p_a\cdot(y-a)|\le \omega_a |y-a|
 \qquad(p_a\in\partial^+F(a)).
$$
The linear term integrates to zero. Hence the absolute value of the column integral is at most $1/2+c_n\omega_a$. Multiplying by $w_0$ and using $|w(y)-w_0|\le c_n\omega_a$ almost everywhere on the unit cube proves (3).

Sum (3) over columns meeting $D$, applying (2), and then over signed axes. An upper facet projects with area factor $\nu_F\cdot e$. The total main term is therefore
$$
 \frac12\sum_F |F|_{n-1}\sum_e w_e(\nu_F)(\nu_F\cdot e)
 \ \le\ \frac12\sum_F |F|_{n-1}\|\nu_F\|_\infty.
$$
This proves (1) under the temporary polytope assumption.

## 5. Removing the temporary assumptions

Choose outer polytopes $P_\varepsilon$ with $K\subset\operatorname{int}P_\varepsilon$ and $P_\varepsilon\subset K+\varepsilon B$, for example by taking the convex hull of all closed cubes of a sufficiently fine cubic mesh meeting $K$. Only finitely many lattice points lie in $K+B$, and each of those not in $K$ has strictly positive distance from $K$. For all sufficiently small $\varepsilon$, the polytopes therefore have no boundary lattice points and $G(P_\varepsilon)=G(K)$ exactly. Their intrinsic volumes and anisotropic main terms converge to those for $K$ by Hausdorff continuity: for either $L=B$ or $B_1$, $|P_\varepsilon+tL|\to|K+tL|$ for each fixed $t\ge0$ by the outer inclusions, and polynomial interpolation at $n+1$ distinct $t$ gives convergence of every coefficient. This proves (1), including for lower-dimensional $K$.

## Reproducibility

This proof is analytic. It uses no computational estimates, enumeration or limiting assignment of weights to lattice points on the boundary.
