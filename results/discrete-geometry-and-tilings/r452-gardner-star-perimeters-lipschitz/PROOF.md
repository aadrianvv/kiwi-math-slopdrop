# A nonsmooth star subbody of the ball with the same central-section perimeters

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r452.md). This is not peer review or formal verification.

**Theorem.** Fix integers $2\le k<n$ and let $B$ be the unit ball of $\mathbb R^n$. For every $\eta>0$ there is a proper star subbody $L\subsetneq B$, symmetric about the origin and invariant under rotations fixing an axis, such that its radial function $\rho_L$ is positive and Lipschitz,
\[
 \|\rho_L-1\|_\infty+\operatorname{Lip}(\rho_L-1)<\eta,
 \qquad
 \mathcal H^{k-1}\bigl(\partial_P(L\cap P)\bigr)
 =
 \mathcal H^{k-1}\bigl(\partial_P(B\cap P)\bigr)
\]
for every $k$-dimensional linear subspace $P$. Here $\partial_P$ is relative boundary in $P$. The body $L$ is not convex and its radial function has a corner along each of two antipodal cap seams. The cap size can be arbitrarily small, and $L$ agrees with $B$ outside the caps. The construction is for a fixed $k$, not for all $k$ simultaneously.

In particular, when $(n,k)=(3,2)$ this answers the **star-body** question in [Gardner's AIM lecture, slide 18](https://aimath.org/pastworkshops/talks/gardner_richard.pdf#page=18) and the [2010 AIM workshop, Problem 20](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=3) negatively, even when one body is a ball. The higher-dimensional star-body version is also discussed explicitly in [Rusu's 2008 thesis, p. 1](https://people.math.sc.edu/howard/Theses/rusu.pdf#page=9). The [book's convex-body problem](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf#page=1) is distinct. The nonsmooth seam matters: [Gardner's 2026 book update, p. 12](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=12) attributes an affirmative result to Howard, Nazarov, Ryabogin and Zvavitch for $C^1$ radial star bodies of revolution in three dimensions, and [Yaskin, p. 1](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf#page=1) specifically reports the one-ball case with $C^1$ regularity. The workshop's shorter attribution does not specify this regularity. The present $L$ is outside the $C^1$ hypotheses of those published reports.

## 1. A height coordinate and a boundary term

Work in $\mathbb R^{n-1}\times\mathbb R$, writing directions in the upper hemisphere as rays through $(x,1)$. On a cap $r=|x|^2\le R$ specify the boundary point by

$$
h(r)(x,1).
$$

Thus the radial function there is $h(r)\sqrt{1+r}$. Use the opposite cap by central symmetry. Two profiles will agree at $R$ and have identical extensions outside the caps. We work with $R>0$ small, $1/2\le h\le 2$, $|h'|\le 2$ on the cap. A prime always denotes differentiation in the **squared** coordinate $r$.

A nonhorizontal $k$-plane through zero cuts the affine slice of height one in an affine $(k-1)$-plane. Its horizontal coordinates are $x=a+b$ with $b$ in a linear $(k-1)$-space, $a$ perpendicular to that space. Put $s=|a|^2$ and $t=|b|$, so $r=s+t^2$. If $s<R$, the part in our cap is parametrized by $0\le t\le\sqrt{R-s}$ and the angular direction of $b$. Angular lengths are scaled by $th$ relative to the unit sphere; the derivative in $t$ is orthogonal to the angular derivatives and has length

$$
D=\sqrt{(h+2t^2 h')^2+4t^2(1+s)h'^2}.
$$

Thus the upper cap area of the section, divided by $|\mathbb S^{k-2}|$ (equal to 2 for $k=2$), is

$$
\int_0^{\sqrt{R-s}} t^{k-2} h^{k-2} D\,dt.
$$

For $R$ small the quantity $A=h+2t^2 h'$ is positive. Replacing $D$ by $A$ gives precisely the integral of the derivative of $(th)^{k-1}/(k-1)$, hence a term depending only on the common seam value. Rationalize $D-A$ and change to $r$. The excess over this boundary term is $2(1+s)E_h(s)$ with

$$
E_h(s)=\int_s^R (r-s)^{\alpha-1}h'(r)^2 Q(s,r,h(r),h'(r))\,dr,
\qquad \alpha=(k+1)/2,
$$

$$
Q(s,r,z,p)=\frac{z^{k-2}}
{\sqrt{(z+2(r-s)p)^2+4(r-s)(1+s)p^2}+z+2(r-s)p}.
$$

In particular $Q(r,r,z,p)=z^{k-3}/2$. On the specified compact ranges and $0\le s\le r\le R\le R_0$ for a small fixed $R_0$, the function $Q$ is smooth with bounded derivatives of each fixed order. Equality of $E_h$ therefore suffices. Horizontal planes and planes with $s\ge R$ need no calculation. Seam sets have zero $(k-1)$-area in each section: in the slice they are given by $|b|^2=R-s$ or are empty.

## 2. Inverting the leading Abel integral

There is a smooth bounded kernel $K(s,r,z,p)$, with bounded derivatives on the same ranges, such that equality of the following expressions for two $C^1$ cap profiles implies equality of their $E_h$:

$$
T_h(s)=\tfrac12 h(s)^{k-3}h'(s)^2+
\int_s^R h'(r)^2 K(s,r,h(r),h'(r))\,dr.
\tag{1}
$$

Here is the full reduction. Set $m=\lceil\alpha\rceil$, $\beta=m-\alpha$. If $\beta=0$ let $J_h=E_h$ and $\widetilde Q=Q$. Otherwise let

$$
J_h(s)=\frac{1}{\mathrm B(\beta,\alpha)}
\int_s^R (x-s)^{\beta-1}E_h(x)\,dx
$$

where $\mathrm B$ is the beta integral. By Fubini, in both cases

$$
J_h(s)=\int_s^R (r-s)^{m-1} h'(r)^2
 \widetilde Q(s,r,h(r),h'(r))\,dr,
$$

where for $\beta>0$ the tilde means averaging $Q(s+v(r-s),r,z,p)$ over $0<v<1$ with the beta $(\beta,\alpha)$ probability density. This preserves the diagonal value and smoothness. Now

$$
T_h=\frac{(-1)^m}{(m-1)!}J_h^{(m)},\qquad
K(s,r,z,p)=\frac{(-1)^m}{(m-1)!}
\partial_s^m\left((r-s)^{m-1}\widetilde Q(s,r,z,p)\right).
$$

Indeed the first $m-1$ differentiations generate no boundary terms and the last gives precisely the diagonal in (1). All derivatives of $J_h$ of order less than $m$ vanish at $R$, so equality of $T_h$ implies equality of $J_h$. For $\beta>0$ the averaging integral defining $J_h$ is injective: apply the analogous unnormalized integral with exponent $1-\beta$ in place of $\beta$ and use Fubini to obtain a nonzero constant times $\int_s^R E_h(x)\,dx$. This proves the reduction.

## 3. Matching the sphere while reversing the cap slope

For the sphere the cap height is
\[
 f(r)=(1+r)^{-1/2},\qquad c=f(R),\qquad
 w(r)=-f'(r)=\tfrac12(1+r)^{-3/2}.
\]
Thus $f(r)=c+\int_r^R w(x)\,dx$. In particular $w$ is positive and nonincreasing, including at $R$. Seek the other cap height in the form
\[
 g_u(r)=c-\int_r^R w(x)u(x)\,dx
\]
with $u\in\mathcal U=\{u\in C[0,R]: 1/2\le u\le 3/2\}$. Then $g_u'=wu>0$ and $g_u(R)=f(R)$. Uniformly for $u\in\mathcal U$ and small $R$, all profiles and derivatives stay inside the compact ranges used above. In (1) write $K_h(s,r)=K(s,r,h(r),h'(r))$. After dividing the equation $T_{g_u}=T_f$ by $w(s)^2/2$, the positive branch is precisely
\[
 \Phi(u)(s)=
 \left[
 \frac{ f(s)^{k-3}
  +2\displaystyle\int_s^R(w(r)/w(s))^2
          \bigl(K_f(s,r)-u(r)^2K_{g_u}(s,r)\bigr)\,dr}
 {g_u(s)^{k-3}}
 \right]^{1/2}.
 \tag{2}
\]
There is no degeneracy at the seam: $w(R)>0$ and (2) gives $\Phi(u)(R)=1$.

To see that $\Phi$ is a contraction, all its constants can be taken to depend only on $k$ on the fixed compact kernel ranges. The ratio $w(r)/w(s)$ is at most one on $s\le r\le R$, and the integral is $O(R)$ uniformly. The fraction is $1+O(R)$ since $f$ and $g_u$ both differ from $c$ by $O(R)$, with $c$ bounded below. This gives a continuous output in $\mathcal U$ for small enough $R$. If $u,v\in\mathcal U$ and $e=\|u-v\|_\infty$, then
\[
 \|g_u-g_v\|_\infty\le Re,\qquad
 \|g_u'-g_v'\|_\infty\le e.
\]
The kernel and its first derivatives in the profile arguments are uniformly bounded, so the integrand changes by at most $Ce$; its integral changes by at most $CRe$. The denominator changes by at most $CRe$ and is bounded away from zero. Since the square-root input stays bounded away from zero, $\|\Phi(u)-\Phi(v)\|_\infty\le CRe$. Choose $R$ with $CR<1$. The fixed point $u$ exists by completeness of $\mathcal U$, so $g=g_u$ is $C^1$ on the closed cap in the one-sided endpoint sense and satisfies $T_g=T_f$. The Abel reduction gives $E_g=E_f$.

## 4. The resulting body and the size of the defect

Use the radial boundary $g(r)(x,1)$ on the indicated upper cap and its centrally reflected copy on the lower cap; outside those caps use the sphere. Equality of seam values makes this a continuous positive radial boundary. The two cap integrals match the sphere by the preceding sections, and everything outside their interiors is unchanged up to the null seam sets. This proves the claimed equality of the ordinary section surface measures.

On each open cap $g(r)<c<f(r)$, so $L$ is a proper subbody of $B$. The inside derivative of the radial profile at the seam is
\[
 \frac{d}{dr}\bigl(\sqrt{1+r}\,g(r)\bigr)\big|_{r=R-}
   =\sqrt{1+R}\,g'(R)+\frac{g(R)}{2\sqrt{1+R}}>0 .
\]
The outside derivative is zero. The coordinate $r$ changes with nonzero first derivative in the meridian direction at $r=R>0$, proving a genuine angular corner.

On the cap, the radial displacement is $O(R)$ and its angular gradient is $O(\sqrt R)$: the scalar derivatives in $r$ of both radial profiles are uniformly bounded, and the squared coordinate $r=|x|^2$ has gradient $O(\sqrt R)$ in the uniformly regular spherical chart. Outside the caps the displacement is zero, and the values agree at the seams. The same $O(\sqrt R)$ Lipschitz bound therefore holds globally by integration along spherical geodesics; the angular and chord distance versions of the bound differ only by an absolute factor. Letting $R\downarrow0$ gives the arbitrary $\eta$.

Finally, at any $0<r<R$ the opposite horizontal points $g(r)(x,1)$ and $g(r)(-x,1)$ in the upper cap, with $|x|^2=r$, have midpoint at axial height $g(r)>g(0)$. This midpoint is outside $L$, proving nonconvexity.
