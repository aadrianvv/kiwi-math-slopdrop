# Symmetric smooth star bodies with identical central-section perimeters

Research draft. The result is about **star bodies**, not two convex bodies.

## Question and conclusions

Gardner's [AIM lecture, slide 18](https://aimath.org/pastworkshops/talks/gardner_richard.pdf#page=18) asks, with the attribution “R.J.G., 1995; G, Problem 7.6”, whether origin-symmetric star bodies in $\mathbb R^3$ are determined by the perimeters of all their central plane sections. See also [AIM, Problem 20](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=3). Here a star body has a continuous, strictly positive radial function on the sphere. Perimeter means ordinary boundary length, not a dual mixed volume.

**We propose a negative answer to this formulation.** More generally, fix $2\le k<n$. For a $k$-dimensional linear subspace $P$ put

$$
S_P(K)=\mathcal H^{k-1}(\partial_P(K\cap P)).
$$

1. There are two noncongruent origin-symmetric star bodies of revolution in $\mathbb R^n$ with smooth ($C^\infty$) radial functions, having equal $S_P$ for every $P$. They can agree off arbitrarily small antipodal caps.
2. There is also a proper star subbody of the unit ball with Lipschitz radial function, origin-symmetric and of revolution, having exactly the ball's $S_P$ for every $P$. These examples can be taken arbitrarily close to the ball in Lipschitz norm. They have a corner at the cap seam.

In each case $k$ is fixed, not varied with $P$.

**Scope of earlier results.** [Yaskin, p. 1](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf#page=1) presents the book problem (1995, Problem 7.5; 2006, Problem 7.6) for **convex** bodies, proves uniqueness for convex polytopes, and attributes to Howard, Nazarov, Ryabogin and Zvavitch the **one-ball** special case for $C^1$ star bodies of revolution. Neither example here conflicts with that special case. The convex-pair question is not answered here.

**A conflict in the reported scope.** The note appended to [AIM Problem 20](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=3) mentions bodies of revolution without qualification. [Gardner's book update, p. 10](https://faculty.gardner.wwu.edu/Update%20Version%202_0.pdf#page=10) explicitly reports an affirmative result for star bodies of revolution in three dimensions with $C^1$ radial functions, as does [Ryabogin, Yaskin and Zvavitch, §3](https://www.math.kent.edu/~ryabogin/RYZ.pdf#page=6). Gardner's [reference 111, p. 48](https://faculty.gardner.wwu.edu/Update%20Version%202_0.pdf#page=48) is R. Howard, F. Nazarov, D. Ryabogin and A. Zvavitch, *Determining starlike bodies by the perimeters of their central sections*, listed as a preprint. We have not located the preprint itself and cannot verify its exact hypotheses. The unrestricted two-$C^1$-star-body reading of those reports is in **direct conflict** with conclusion 1. In contrast, the narrower one-ball attribution in Yaskin is compatible with both conclusions: neither smooth example is a ball, and the proper subbody in conclusion 2 is not $C^1$. The argument below is independent of the reported result.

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

A separate check on the sign ambiguity is instructive for $k=2$. In the actual section plane use the angle $\theta$ from the ray $(a,1)$, so $t=\sqrt{1+s}\tan\theta$ and $r=s+(1+s)\tan^2\theta$. The polar radius and angular derivative are

$
\rho=\sqrt{1+r}\,h,\qquad
\rho_\theta=\sqrt{1+r}\tan\theta\,\big(h+2(1+r)h'\big).
$

For $h=1+\epsilon H$ with $H(R)=0$, direct expansion of $\sqrt{\rho^2+\rho_\theta^2}\,d\theta$ gives, on the positive half of the upper cap,

$
\left[1+\epsilon\frac{d}{dt}\big(t H(s+t^2)\big)
+2\epsilon^2(1+s)t^2 H'(s+t^2)^2+O(\epsilon^3)\right]dt .
$

Indeed $d\theta/dt=\sqrt{1+s}/(1+r)$; the quadratic term is half the square of the component of the velocity perturbation perpendicular to the unperturbed unit velocity. The linear term integrates to zero, and the quadratic one does not see the sign of the perturbation. The next steps give exact equality, not just this infinitesimal test.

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

## 3. Two signs for the same data

Take a smooth nonincreasing weight $w$ on $[0,R]$ with $0<w\le 1$ on $[0,R)$, allowing $w(R)=0$, and $3/4\le c\le 5/4$. Prescribe

$$
f(r)=c+\int_r^R w(x)\,dx,\qquad
g(r)=c-\int_r^R w(x)u(x)\,dx.
$$

Thus $f'=-w$, $g'=wu$; we will find a continuous $1/2\le u\le 3/2$ making $T_f=T_g$. Write $K_h(s,r)=K(s,r,h(r),h'(r))$. For $s<R$, (1) is equivalent, on this positive branch for $u$, to the fixed point equation

$$
u(s)=
\left[
\frac{ f(s)^{k-3}
 +2\displaystyle\int_s^R\left(\frac{w(r)}{w(s)}\right)^2
 \big(K_f(s,r)-u(r)^2K_g(s,r)\big)\,dr}
 {g(s)^{k-3}}
\right]^{1/2}.
\tag{2}
$$

Define the right side at $R$ to be 1. This is a contraction on the stated closed subset of $C[0,R]$ for all sufficiently small $R$, uniformly in the weight. Indeed $w(r)/w(s)\le1$ throughout the integral, $f,g=c+O(R)$, and the kernels are bounded, so the fraction is $1+O(R)$, tends to 1 at the right endpoint, and the square root stays in the required interval. Changing $u$ by at most $\delta$ in sup norm changes $g$ by at most $R\delta$, $g'$ by at most $\delta$, and the integrand by at most $C\delta$ by bounded first derivatives. This changes the whole right side by at most $CR\delta$. All constants can depend on $k$ but not on derivatives of $w$.

The contraction theorem gives the profiles with identical data and $f(r)>g(r)$ for every $r<R$. The fixed point is smooth on $[0,R)$: differentiation of (2) uses the integrands at the lower endpoint and derivatives in their first variable; if $u$ has $j$ continuous derivatives locally there, the right side has $j+1$. If $w(R)>0$ this works up to $R$ as well.

## 4. Joining the caps

For the **smooth pair**, take $c=1$ and

$$
w(r)=\exp(-1/(R-r))\quad (r<R),\qquad w(R)=0.
$$

We check that $wu$ is smooth and flat at $R$. Every derivative of $u$ is bounded near $R$ by a power of $(R-s)^{-1}$, by induction. For detail, put $H(s,r)=K_f(s,r)-u(r)^2 K_g(s,r)$. For $j\ge0$ the quantities

$$
I_j(s)=\int_s^R (w(r)/w(s))^2 \partial_s^j H(s,r)\,dr
$$

are $O_j(R-s)$ and satisfy

$$
I_j'=I_{j+1}-\partial_s^j H(s,s)-2(w'/w) I_j,
$$

with the partial derivative taken before setting $r=s$. All derivatives of $w'/w$ have at most polynomial growth in $(R-s)^{-1}$. If derivatives of $u$ up to order $l$ have that property, the diagonal terms have it through order $l$ by the chain rule, since $g'=wu$. The recurrence gives it for all $I_j$ through order $l+1$, and (2) then gives it for $u$ through order $l+1$. The induction starts with bounded $u$. Multiplication by the flat $w$ proves the assertion, so both profiles have the same infinite jet as the constant 1 at $R$.

Continue both by the constant 1 just beyond $R$ and then smoothly interpolate to $(1+r)^{-1/2}$ before the equator, using a cutoff supported in a bounded $r$-interval. Near the equator the boundary is thus the sphere. The profiles are smooth at the poles because they are smooth in $|x|^2$. Reflecting gives two origin-symmetric smooth star bodies of revolution. The strict containment on the open caps gives different volumes, hence noncongruence.

For the **one-ball example** take $c=(1+R)^{-1/2}$ and $w(r)=\tfrac12(1+r)^{-3/2}$. Then $f(r)=(1+r)^{-1/2}$ and we continue both with this same spherical profile beyond the seam. The $g$-body is strictly smaller on the cap interior and has a Lipschitz radial function, with a genuine derivative jump at $r=R$ because $g'>0>f'$ there on the respective sides. The radial functions differ by $O(R)$ and their angular first derivatives differ almost everywhere by $O(\sqrt R)$, by the bounded profile derivatives and $|\nabla_x r|\le 2\sqrt R$ in the caps (the sphere chart is uniformly regular there). This proves the claimed Lipschitz approximation.

In both constructions the $g$-body is not convex: opposite horizontal displacements on the upper cap at any fixed $0<r<R$ have midpoint at height $g(r)>g(0)$ on the vertical axis. This is exactly where the star-body scope matters.
