# Sharp nonsimplex rates and failure of unweighted integrability

Companion to [the volume proof](PROOF.md), 14 December 2026.
Research draft, not peer reviewed.

Use its notation, in particular $m=d+1$ and
$g(v)=v,\ v\log(e/v),\ v^{2/(d-1)}$ for $d=2,\ d=3,\ d\ge4$,
respectively. We prove
$$
 \Pr(V\le v,N=d+2)\asymp
 \Pr(V\le v,N>m)\asymp v^m g(v),\qquad v\downarrow0 .              \tag{A}
$$
Thus the conditional error in replacing the small typical cell by a
simplex has exactly order $g(v)$. Likewise the marked-process total
variation rate in part 2 of the main theorem is sharp, for instance in
the unit cube at cutoff one. This does **not** assert a sharp remainder
for the unmarked minimum or the total volume density.

## 1. A family at each length scale

Fix $R\ge1$ and $\epsilon=R^{-1/(d-1)}$, so that
$R\epsilon^{d-1}=1$. We work with configurations in the scaled units
where the volume cutoff is one. Each site $2a_i u_i$ gives the inequality
$p\cdot u_i\le a_i$. We construct sets $E_R\subset G_{d+2}$ of ordered
tuples satisfying
$$
 |E_R|\ \ge\ c R^{d(d-3)/(d-1)},\qquad
 h(K)\le C R,\qquad 2R\le\max_i |z_i|\le 2(1+\delta)R               \tag{B}
$$
with fixed $0<\delta<1/4$. Constants depend only on $d$.

Choose $u_1,\ldots,u_{d-1}$ in small fixed $\delta$-neighborhoods of
the first $d-1$ standard coordinate vectors. They span a hyperplane $H$;
let $f_1,\ldots,f_{d-1}$ be their orthonormalization and $n$ a unit
normal with positive last coordinate. Choose
$$
 u_d=\sqrt{1-s^2}\,w+s n,\qquad
 |s|\le\delta\epsilon/R,
$$
with $w$ a unit vector in $H$ within $\delta$ of
$-\sum_i f_i/\sqrt{d-1}$. This has directional measure at least
$c\epsilon/R$, also for $d=2$ where one of the two directions in $H$
is used. Take the last two directions within $\delta$ of $n$ and
$-n$, respectively. Choose the first $d$ supports $a_i$ in
$[a\epsilon,(1+\delta)a\epsilon]$ and the last two in
$[R,(1+\delta)R]$.

Here $a\in(0,1/4)$ is fixed sufficiently small first, and $\delta$
sufficiently small afterwards. Indeed, put $p=\epsilon\sum_i y_i f_i+Rt n$.
This change has absolute determinant one. Divide the transverse
inequalities by $\epsilon$ and the last two by $R$. Uniformly in $R$
the inequalities are small perturbations, with coefficient errors
$O_d(\delta)$, of the prism
$$
 y_i\le a\ (1\le i\le d-1),\qquad
 -\sum_i y_i/\sqrt{d-1}\le a,\qquad -1\le t\le1 .
$$
The prism has volume less than $1/2$ for small enough $a$. Its normals
positively span, hence all the perturbed bodies are uniformly bounded
(the maximum of their normal products in each unit direction stays
bounded below by a positive constant). Each facet persists: a relative
interior point can be projected onto the perturbed plane while keeping
all other inequalities strict. Volume is continuous by bounded convergence
off the boundary hyperplanes. Thus all the resulting cells have exactly
$d+2$ facets and volume less than one. They have radius at most $CR$ in
the original $p$ coordinates.

The polar volume for the site choices is at least
$$
 c(\epsilon^d)^d(\epsilon/R)(R^d)^2
       = cR^{d(d-3)/(d-1)}.
$$
Here the first $d-1$ directions range over sets of fixed positive
measure, while only the last transverse direction pays the extra belt
factor. This proves (B). For dyadic $R\ge1$ the sets are disjoint by
maximum site distance.

## 2. Consequences for the typical cell

By (11) of the main proof, $F(K)\le C'R^d$ on $E_R$, and therefore
$$
 \Pr(V\le v,N=d+2)\ge c'v^{d+2}
       \sum_{\substack{R=2^j,\ j\ge0\\R\le v^{-1/d}}}
           R^{d(d-3)/(d-1)} .
$$
The sum is bounded below by a constant for $d=2$, has logarithmic
order for $d=3$ and has order $v^{-(d-3)/(d-1)}$ for $d\ge4$.
This and (10) prove (A).

For $d\ge3$, summing (B) over **all** dyadic scales gives
$|G_{d+2}|=\infty$. To see exactly which inverse moment this concerns,
write $A=|K|/F(K)$, homogeneous of degree zero. For any bounded
nonnegative test function $\phi$ let $\eta_k$ be specified by
$\int\phi\,d\eta_k=\int_{G_k}\phi(A)\,dz$.
Scaling shows that Lebesgue measure on the effective $k$-tuples,
pushed to $(|K|,A)$, has form $k t^{k-1}\,dt\,\eta_k(dA)$.
This identity holds first on intervals of positive $A$ bounded away
from zero, where the measures up to bounded volume are finite: the
flower contains a ball of radius $h(K)$ and every site is within
$2h(K)$. Then exhaust. Formula (11), with the cutoff sent to infinity
and the mark retained, gives
$$
 \mathbb E[(F(C)/V)^k;N=k]
 =\frac1{k!}\int A^{-k}\int_0^\infty k t^{k-1}e^{-t/A}\,dt\,\eta_k(dA)
 =|G_k|.
$$
Consequently [Shi–Xia, Proposition 5, condition (39)](https://arxiv.org/pdf/2607.20680#page=21)
fails for every $d\ge3$ already at $k=d+2$. This does not contradict
their conditional result. It explains why one cannot use that
unweighted summability argument in higher dimensions. In the plane
the [separate bound on all $I_k$](PLANAR.md) gives much more than
the summability required there.

## 3. Sharpness for the full marked process

Take $W=[0,1]^d$ and $v=\rho^{-1/m}$. Tile inside the observation
window by disjoint cubes of a sufficiently large fixed side $B$, using
at least $c_B\rho$ of them for large $\rho$. In one such cube require a
nucleus $x$ in its central unit cube and exactly $d+2$ other points in
the whole $B$-cube, satisfying
$$
 (v^{-1/d}(x_i-x))_{i=1}^{d+2}\in E_R
$$
in some order for one of the dyadic scales $1\le R\le v^{-1/d}$.
All these sites, and the entire flower of the resulting cell, are
inside the $B$-cube by (B) if $B$ is fixed large enough. Thus no points
outside it can change the cell.

The expected number of such ordered lists including the nucleus is
$e^{-B^d} v^{d+2}\sum_R |E_R|$, by Poisson insertion and the unit
volume of the central cube. There are at most $(d+3)!$ such lists per
successful cube, so its success probability is at least
$c_B' v^m g(v)$ by the same scale sum. Independence across cubes gives
probability at least $c''g(v)$ that some observed cell has volume at
most $v$ and is not a simplex. The limiting marked Poisson process
assigns probability zero to this event in scaled coordinates, proving
the claimed lower bound.
