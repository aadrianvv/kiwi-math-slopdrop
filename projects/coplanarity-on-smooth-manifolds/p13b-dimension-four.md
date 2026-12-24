# Four is sharp in dimension four

**Research draft, 12 December 2026.** This is the lower-dimensional part of
the proposed sharp threshold for [Ben Green's Problem 73](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=35).
In Green's notation we obtain $f(4,2)=4$. We count **distinct** points,
with no prescribed shape. In particular, excluding affinely regular
pentagons alone would be insufficient.

## Four points on every continuous graph

Take a graph $(x,F(x),G(x))$ on an open disc in the plane centred at 0.
Fix a small $s>0$. For a unit vector $u$, form a matrix with four rows

$$
(1,t,F(tu),G(tu)),\qquad t=-3s,-s,s,3s.
$$

Replacing $u$ by $-u$ reverses the rows (an even permutation) and
negates the second column. The continuous determinant therefore vanishes
somewhere on the unit circle. This is affine dependence inside the
three-space over the line $\mathbb R u$, giving four coplanar points.
Every smooth surface admits such a chart locally.

## A surface with no five coplanar points

Identify $\mathbb R^4$ with $\mathbb C^2$. For all sufficiently small
$\rho>0$ the graph

$$
(z,H(z)),\qquad H(z)=z^2(1+i|z|^2),\qquad |z|<\rho,
$$

meets every real affine two-plane in at most four points. The quartic
term matters. Without it the points over any line through zero lie in
a plane.

Suppose otherwise. There are affine planes $P_j$ containing five
distinct graph points with input norms below $1/j$ for arbitrarily large
$j$. Pass to a subsequence so their directions converge in the compact
Grassmannian. Since they approach the origin, the planes converge to a
linear two-plane $P$. Write $X$ for the horizontal plane. Use any two
independent real linear equations for $P$ and convergent affine
equations for $P_j$ (project the limiting normals to the nearby normal
spaces and set the constants using one graph point). Restricting to the
graph gives convergence with all derivatives on compact sets.

**Transverse case.** If $P\cap X=0$, the restricted equations have
invertible derivative at zero. The implicit function theorem with the
equation coefficients as parameters gives local uniqueness uniformly
for all large $j$.

**One common direction.** Rotate the input by an angle and the output
by twice that angle. This preserves the graph and lets us assume that
$P\cap X$ is the real input axis. Write $z=x+iy$, $H=U+iV$. Row reduction
gives equations for $P$ of the form

$$
y=aU+bV,\qquad cU+dV=0,\qquad (c,d)\ne(0,0).
$$

On the graph the first equation solves for $y=Y(x)$ with $Y=O(x^2)$.
The nearby first equations similarly give $Y_j$ on a common interval
with convergence in $C^4$, by the parameterized implicit function theorem.
Now

$$
U=x^2-y^2-2xy(x^2+y^2),\qquad V=2xy+x^4-y^4.
$$

Along $Y$, the second equation has leading term $cx^2$ if $c\ne0$.
If $c=0$ and $a\ne0$, then $Y=ax^2+O(x^3)$ and the leading term
is $2dax^3$. Finally if $c=a=0$, the first equation becomes
$Y=b(2xY+x^4-Y^4)$, so $Y=O(x^4)$ and the leading term is $dx^4$.
In all cases some derivative of order at most four is bounded away
from zero on a fixed small interval, also for the nearby second
equations after substitution. Repeated Rolle excludes five distinct
roots there.

**Horizontal limit.** Here $P=X$ and $P_j$ is eventually a graph
$H=A_j z+B_j\bar z+C_j$ with all three complex coefficients tending
to zero. Complexify by replacing $\bar z$ with an independent variable $w$.
The two equations are

$$
\begin{aligned}
p_j(z,w)&=z^2(1+izw)-A_jz-B_jw-C_j=0,\\
q_j(z,w)&=w^2(1-izw)-\bar A_jw-\bar B_jz-\bar C_j=0.
\end{aligned}
$$

Here is a direct local count. Fix $0<r<1/2$. For $|w|\le r$ and
$|z|=r$, we have $|p_j-z^2|<r^2$ for large $j$. Thus exactly two
roots $z_1,z_2$ lie inside, counted with multiplicity, by Rouché.
The product $Q_j(w)=q_j(z_1,w)q_j(z_2,w)$ is holomorphic on a
neighbourhood of the closed disc. Indeed, the power sums of the two
roots for exponents $l=1,2$ are the holomorphic functions

$$
\frac{1}{2\pi i}\int_{|z|=r} z^l\frac{\partial_z p_j(z,w)}{p_j(z,w)}\,dz,
$$

and their elementary symmetric functions determine the product.
On $|w|=r$ each factor differs from $w^2$ by at most
$r^4+o(1)<r^2/3$, so $|Q_j-w^4|<(2/3+1/9)r^4$. Another application
of Rouché gives exactly four zeros of $Q_j$ inside, counted with
multiplicity. Each real graph intersection near zero gives such a
zero with $w=\bar z$. Distinct real intersections give distinct $w$.
This contradicts the choice of five points and finishes the proof.

## Context

[Sarkar, Proposition 1.2](https://arxiv.org/abs/2610.14032) gives a
different obstruction in dimension five for **affinely regular**
pentagons and explicitly notes the straight lines in that example.
[Chaperon and Meyer](https://doi.org/10.4171/LEM/55-3-6) establish a
general finiteness theorem for intersection counts. The argument here
gives the specific local bound four by controlling each limiting plane.
