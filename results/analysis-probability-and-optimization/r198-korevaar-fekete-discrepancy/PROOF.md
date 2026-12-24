# Fekete points on the square and regular polygons: optimal arc discrepancy

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r198.md)

## Prior work and what is new

J. Korevaar's [Problem 9.12 in Hayman and Lingham, *Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200#page=202) asks for $O(1/n)$ approximation of the logarithmic equilibrium potential by Fekete points on a square, uniformly away from its boundary. See also Korevaar's [1996 paper, pp. 58, 61 and 64](https://www.numdam.org/article/AFST_1996_6_S5__57_0.pdf#page=3) on the smooth case, electrostatic fields, and the loss of a logarithm in the general planar estimate. We obtain the stronger optimal order for **arc counts**, without smoothness at the corners.

## Result

Let $\Gamma$ be the boundary of a regular $m$-gon, $m\ge4$, and $\mu$ its logarithmic equilibrium measure. Let $z_1,\ldots,z_n$ be any configuration on $\Gamma$ maximizing $\prod_{i<j}|z_i-z_j|$. For every subarc $I$,
$$
\left|\#\{j:z_j\in I\}-n\mu(I)\right|\le C, \tag{1}
$$
where $C$ is an absolute constant, independent even of $m$. The order cannot be improved, by shrinking an arc around a point of the configuration.

For capacity one let $\phi$ map the exterior to the exterior disk, fixing infinity, and let $G=\log|\phi|$ outside and $G=0$ inside. Then, on $\operatorname{dist}(z,\Gamma)\ge\epsilon>0$,
$$
\left|\frac1n\sum_{j=1}^n\log|z-z_j|-G(z)\right|
 \le\frac{C'\operatorname{length}(\Gamma)}{n\epsilon}.
\tag{2}
$$
The corresponding gradient error is at most $C'\operatorname{length}(\Gamma)/(n\epsilon^2)$. Indeed $G(z)=\int\log|z-u|\,d\mu(u)$; integrate by parts using (1) and the tangential derivative bounds for the potential kernel and its gradient. Other capacities reduce to this by similarity.

The proof uses an order property of maximizers, and comparison with the equally spaced harmonic-angle grid anchored at the point of largest displacement. No particular number of points on each side, inclusion of vertices, uniqueness or exact symmetry of the maximizer is assumed.

## 1. Harmonic angles and the sign of a mixed derivative

Use normalized harmonic angle $t\in\mathbb R/\mathbb Z$ so that $\gamma(t)=\phi^{-1}(e^{2\pi it})$ and $d\mu$ corresponds to $dt$. Rotate and translate so that the corner parameters are $c\in m^{-1}\mathbb Z$. The exterior Schwarz–Christoffel formula gives, for capacity one,
$$
 \Psi'(w)=(1-w^{-m})^{2/m},\quad \Psi=\phi^{-1},
 \qquad v(t):=|\gamma'(t)|=2\pi(2|\sin\pi mt|)^{2/m}. \tag{3}
$$
Here the branch is one at infinity. Equivalently, integrate this derivative with $\Psi(w)=w+O(w^{1-m})$: on the unit circle its image has constant tangent on each indicated interval, turning $2\pi/m$ at the endpoints, with equal lengths. This gives a simple regular polygon, hence the exterior map by the argument principle. Reflection about any line through a corner and the center acts by $t\mapsto 2c-t$.

Write
$$
 L(t,s)=\log|\gamma(t)-\gamma(s)|,\qquad
 F(t,s)=\partial_tL(t,s).
$$
On $0<s-t<1$,
$$
 \partial_s F(t,s)
 =\operatorname{Re}\frac{\gamma'(t)\gamma'(s)}
                       {(\gamma(t)-\gamma(s))^2}\ge0,
 \tag{4}
$$
strictly if neither parameter is a corner. Indeed, on the same side the sign is immediate. Otherwise take the two oriented sides from vertices $p$ and $p+k$, $1\le k<m$, numbered counterclockwise. If $\beta$ is the direction from vertex $p$ to vertex $p+k$ and $\alpha=2\pi/m$, the four chords from the endpoints of the first side to those of the second, omitting any zero chord, have directions $\beta,\beta+\alpha/2,\beta+\alpha$ (with possible repetitions). Their convex combinations giving chords between interior points have directions strictly between $\beta$ and $\beta+\alpha$. The sum of the two tangent directions is $2\beta+\alpha$ modulo $2\pi$. Thus the cosine in (4) is positive since $\alpha\le\pi/2$. The derivative in (4) is continuous off the diagonal, including across corners, by (3).

## 2. Interlacing

For a maximizing configuration take increasing lifts $t_j$ with $t_{j+n}=t_j+1$ for every integer $j$. For any two maximizing configurations and **any** choices of index origins, their lifts $a_j,b_j$ are comparable in the coordinatewise order.

In fact the coordinatewise minima and maxima are again strictly increasing lifts with the same periodic increment. For each pair $i<j$ in one period, sorting the two lists coordinatewise does not decrease the sum of the two pair energies. In the only nontrivial case, say $a_i<b_i$ and $b_j<a_j$, it increases it by
$$
 L(a_i,b_j)+L(b_i,a_j)-L(a_i,a_j)-L(b_i,b_j)
  =\int_{a_i}^{b_i}\int_{b_j}^{a_j}\partial_s F(t,s)\,ds\,dt>0.
$$
The rectangle lies in $0<s-t<1$ since $b_i<b_j$ and $a_j-a_i<1$. Formula (4) yields strictness even if endpoints are vertices. If opposite strict coordinate inequalities existed they would occur within a period. The sum of the two maximal energies would then increase, impossible.

Let $N_t(s)=j$ on $[t_j,t_{j+1})$, and let $D(s)$ be $N_t(s)-ns$ with its mean subtracted. The difference of the two counting functions of any maximizers has oscillation at most one: if it attained two integers differing by at least two, reindexing one list by an integer would give both signs strictly, contradicting comparability. For reflection about any corner $c$ the centered discrepancy of the reflected configuration equals $-D(2c-s)$ almost everywhere. Consequently
$$
 |D(s)+D(2c-s)|\le 1\quad\text{for a.e. }s,
 \tag{5}
$$
since the sum has mean zero and essential oscillation at most one.

## 3. Two estimates with absolute constants

Let $t$ not be a vertex parameter, $c$ a nearest corner, and $d=|t-c|\le 1/(2m)$ using appropriate lifts. Then
$$
 \left|\sum_{j=1}^{n-1}F(t,t+j/n)\right|\le C_0/d. \tag{6}
$$
To see this, subtract $\pi\cot\pi(t-s)$ from $F(t,s)$ and denote the continuous remainder, including its removable value at $s=t$, by $R(t,s)$. Its mean in $s$ is zero: differentiate the mean of $L(t,s)-\log|2\sin\pi(t-s)|$, constant by the equilibrium potential formula. Differentiation is legitimate by smooth local cancellation on the side containing $t$.

On $|s-t|\le d/2$, the speed is comparable to $v(t)$ and $|v^{(j)}(s)|\le C_j v(t)d^{-j}$ for $j=1,2$ by (3). There
$$
 F(t,s)=\frac{1}{t-s}
  \frac{v(t)}{\int_0^1v(t+\lambda(s-t))\,d\lambda}.
$$
The quotient following $1/(t-s)$ equals one at the diagonal and has first and second derivatives in $s$ bounded by $C/d$ and $C/d^2$. Thus $|R|\le C/d$, $|\partial_sR|\le C/d^2$ on this interval. On its circular complement both $F$ and the cotangent term are increasing in $s$ by (4) and direct differentiation, with endpoint values $O(1/d)$. Hence the total variation of $R$ is $O(1/d)$. The grid sum of a mean-zero function is bounded by its variation, by integrating the error on each cell. Remove the diagonal term $O(1/d)$ and use cancellation of the remaining cotangents to get (6).

The second estimate is
$$
 \partial_s F(t,c\pm r)\ \ge b/d^2,\qquad d/4\le r\le d/2,\tag{7}
$$
for an absolute $b>0$. By (3), $v(c\pm r)\asymp v(t)$, the distances of these points and $\gamma(t)$ to $\gamma(c)$ are comparable to $dv(t)$, and the intervening chords have length at most $C d v(t)$. These comparisons are uniform since $\sin\pi mx$ is comparable to $mx$ for $0\le x\le 1/(2m)$ and the exponent $2/m$ is at most $1/2$. On the same side the cosine in (4) is one; across adjacent sides it is at least $\cos(2\pi/5)$ for $m\ge5$. For a square the cosine for adjacent sides is $2xy/(x^2+y^2)$ where $x,y$ are the respective distances from their common corner, so again it is bounded below.

## 4. A single extremal displacement controls every arc

Choose $i$ minimizing $D(t_i)$, equivalently maximizing $t_i-i/n$, and write $t=t_i$. If $t$ is a vertex parameter, taking one-sided limits at $s=t$ in (5) with $c=t$ gives $|2D(t)-1|\le1$. Otherwise use the nearest corner and $d$ as above. Put
$$
 s_j=t+(j-i)/n .
$$
We have $t_j\le s_j$ for every $j$ and equality at the anchor. On $(t,t+1)$ the gap of the counting functions is
$$
 \Delta(s)=N_t(s)-i-\lfloor n(s-t)\rfloor
          =D(s)-D(t)+\{n(s-t)\}\ge0,
$$
extended periodically. The derivative of the actual energy in $t_i$ vanishes because $\gamma(t_i)$ is in an open side. Therefore
$$
 \frac{C_0}d\ \ge\ \sum_{j=i+1}^{i+n-1}F(t,s_j)
 =\sum_{j=i+1}^{i+n-1}\big(F(t,s_j)-F(t,t_j)\big)
 =\int_t^{t+1}\partial_s F(t,s)\Delta(s)\,ds.
$$
Indeed, the counting gap is the sum of the indicators of $[t_j,s_j)$ for the displayed indices there. In particular it vanishes near each endpoint, so there is no improper-integral issue.

By (5), $\Delta(c+r)+\Delta(c-r)\ge-2D(t)-1$ almost everywhere. Restrict the nonnegative integral to the two arcs in (7), taken modulo one. We obtain
$$
 \frac{C_0}d\ge\frac{b}{4d}\big(-2D(t)-1\big).
$$
This bounds $D(t_i)$ below absolutely. Since $D$ decreases linearly between successive points and jumps up by one, the same lower bound minus one holds everywhere. Reflection (5) now also bounds it above. Differences of $D$ give the arc count errors, up to endpoint conventions, proving (1) and hence (2). $\square$

## Reproducibility

The proof is analytic. It does not use computer calculations or a finite search.
