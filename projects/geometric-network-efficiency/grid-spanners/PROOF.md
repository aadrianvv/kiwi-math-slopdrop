# Sharp weight of grid spanners in higher dimensions

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r248.md)

Proposed proof. The review is internal, not peer review or formal verification.

Tóth's [*Minimum Weight Euclidean $(1+\epsilon)$-Spanners*](https://arxiv.org/pdf/2206.14911#page=3), following Theorem 2 and Corollary 3, leaves the higher-dimensional integer grid for further work. [Its Lemma 5](https://arxiv.org/pdf/2206.14911#page=5) already gives the planar graph lower exponent $3/4$ when $n\ge2\epsilon^{-1/4}$, hence the whole planar graph lower bound by monotonicity at $\epsilon'=\max\{\epsilon,(2/n)^4\}$. We determine its optimal weight, even allowing auxiliary vertices for the lower bound. Unlike the [two-dimensional construction](GRID.md), the upper bound here does not use a Farey fan. It uses projected lattices, two scales of possible splits, and a sparse set of direct steps for the vectors that have no balanced split.

Let $G_{n,d}=\{0,\ldots,n-1\}^d$, $n\ge2$. For a graph on these vertices use Euclidean edge lengths, and let $W_0$ be the minimum total edge length subject to route length at most $(1+\epsilon)|x-y|$ for each pair. A route may change edges only at vertices. Write $W$ for the infimum allowing arbitrary additional Steiner vertices and straight segments.

**Theorem.** For each fixed $d\ge3$, uniformly for $0<\epsilon\le1$,
$$
W\asymp_d W_0\asymp_d
 n^d\min\left\{n^{d+1},\epsilon^{-(d^2-1)/(2d)}\right\}.
\tag{1}
$$
This also holds for $d=2$ by the companion upper bound and §6 below. Constants in what follows depend only on the dimension unless explicitly indicated. Use $\lesssim$ for the corresponding inequalities.

## 1. Lattice facts

We record some elementary estimates. In its linear span, a rank-$k$ Euclidean lattice $\Lambda$ has a basis $b_1,\ldots,b_k$ satisfying
$$
\prod_i|b_i|\lesssim_k\det\Lambda,\qquad |b_i^*|\lesssim_k 1/|b_i|
\tag{2}
$$
for the dual basis. Indeed take a shortest nonzero vector, which is primitive, and project the lattice orthogonally to its complement. The projection is a lattice by completing the primitive vector to a basis. Apply induction there and lift the projected basis with parallel components at most half the first length in absolute value. Each nonzero projected vector has length at least $\sqrt3/2$ times that first length, by the same lifting and minimality. Thus the lifts cost bounded factors in the product of lengths, and the determinant is the first length times the projected determinant. The dual bounds follow by the cofactor formula.

In particular, for a rank-$k$ integer sublattice of determinant $D\lesssim L$, $L\ge1$, the number of points of any translate in a ball of radius $O(L)$ is $O(L^k/D)$. Indeed each basis vector in (2) has length $O(L)$ since all others have length at least one, so disjoint fundamental cells at these points fit inside an enlarged ball in the affine span.

For a primitive integer row $h$, the integer kernel has determinant $|h|$. For two integer rows $h,g$ inducing a surjective map $\mathbb Z^d\to\mathbb Z^2$, the common integer kernel has determinant $|h\wedge g|$, the area of their parallelogram. For either assertion take a basis of the kernel and append preimages of the standard basis vectors. This gives a unimodular basis. In the orthogonal complement of the kernel, the projections of the appended vectors are dual to the rows, so have joint volume reciprocal to the row volume. In the two-row case surjectivity holds if $g$ is primitive and there exists $v\in\mathbb Z^d$ with $h\cdot v=1$, $g\cdot v=0$: take $v$ and adjust a preimage of 1 under $g$ by a multiple of $v$.

We will use two counting bounds, always for $|z|\le3L$.
* For $P\lesssim L$ the number of integer $z$ with $|h\cdot z|\le C_d$ for **some** primitive integer $h$ with $|h|\le P$ is
$$
O(L^{d-1}P^{d-1}).
\tag{3}
$$
Sum the preceding translated-kernel bound over the boundedly many integer right sides and over $h$, using $\sum_{0<|h|\le P}1/|h|\lesssim P^{d-1}$.
* For $1\le P\le Q$, $PQ\lesssim L$ and $d\ge3$, the number with
$$
h\cdot z=1,\quad g\cdot z=0,\quad |h|\le P,\quad 0<|g|\le Q
$$
for some integer $h$ and primitive integer $g$ is
$$
O(L^{d-2}(PQ)^{d-1}).
\tag{4}
$$
Indeed, the two rows are independent, their kernel determinant is $|h\wedge g|\le PQ$, and it remains to sum its reciprocal. For fixed $h$ of length $u$, the number of $g$ of length at most $Q$ within distance $t$ of the line of $h$ is $O(Q\max\{1,t^{d-1}\})$, by enclosing unit cubes. Below distance 1 use $|h\wedge g|\ge1$ by integrality, costing $O(Q)$. Above distance 1, dyadic summation with weight at most $1/(ut)$ for a band $[t,2t)$ costs $O(Q^{d-1}/u)$ since $d\ge3$. This absorbs $O(Q)$ as $u\le Q$. Summing over $h$ proves (4).

## 2. A projected lattice character

For nonzero primitive $v\in\mathbb Z^d$ let $D=|v|$ and let $\Lambda$ be the orthogonal projection of $\mathbb Z^d$ onto $v^\perp$. Its determinant is $1/D$, by completing $v$ to a unimodular basis. The kernel of the projection on integer vectors is $\mathbb Z v$, so
$$
\chi(y)=\frac{z\cdot v}{D^2}\pmod 1,\qquad
y=\operatorname{proj}_{v^\perp}z,\quad z\in\mathbb Z^d,
$$
defines a character of $\Lambda$. Write $\|\chi(y)\|$ for distance to the nearest integer. By choosing a lift modulo $v$ and possibly reversing sign, a point with $\|\chi(y)\|\ge\gamma$ gives an integer vector whose longitudinal component is $\theta v$ with $\gamma\le\theta\le1/2$ and transverse length $|y|$.

Suppose for $0<\gamma\le1/8$ and $\rho>0$ that
$$
\|\chi(y)\|<\gamma\quad\text{for all }y\in\Lambda,\quad |y|\le\rho .
\tag{5}
$$
Choose a basis as in (2), and lift the character values of the basis to $t_i\in[-1/2,1/2]$. If $|b_i|\le\rho$, then
$$
|t_i|\le 2\gamma |b_i|/\rho .
$$
Indeed all multiples through $\lfloor\rho/|b_i|\rfloor$ have distance less than $\gamma$ from an integer. Starting from $|t_i|<\gamma$, these multiples cannot jump from the interval $(-\gamma,\gamma)$ to another such interval modulo one. Define
$$
h=\frac{v}{D^2}-\sum_i t_i b_i^* .
$$
Its dot product with every integer vector is an integer by the definition of the character, so $h$ is integral and $h\cdot v=1$. The short basis bounds and $|t_i|\le1/2$ on the remaining vectors show
$$
|h|\le D^{-1}+C_d/\rho.
\tag{6}
$$
Moreover **either** all basis vectors are short and the improved bound $|h|\le D^{-1}+C_d\gamma/\rho$ holds, **or** some dual basis vector has length at most $C_d/\rho$ and is a nonzero integer vector perpendicular to $v$. The latter integrality holds because its scalar products with projections of all integer vectors are integral. We may divide it by its coordinate gcd.

## 3. Steps and scales

Choose $\delta=c_d\sqrt\epsilon$ with a sufficiently small constant $c_d>0$ and put
$$
H=\delta^{-(d-1)/d},\qquad a=\frac1{8(d-1)},\qquad b=\frac3{d-1}.
$$
We will choose integer steps whose total length is $O(H^{d+1})$. Include all nonzero steps of length below $2H$. Thereafter work in shells
$$
L\le D=|v|<2L,\qquad L=\kappa H,\qquad \kappa=2,4,8,\ldots .
$$

Call $v$ balanced if it can be split as $z+(v-z)$ with
$$
z=\theta v+y,\qquad y\perp v,\quad
1/8\le\theta\le1/2,\quad |y|\le\rho_0=\delta L\kappa^{-a},
\quad z\in\mathbb Z^d .
$$
All nonprimitive $v$ are balanced, using a multiple of the primitive direction nearest the half displacement. For a balanced split both lengths are at most $0.9D$ when $c_d$ is small, and
$$
|z|+|v-z|\le D(1+C\delta^2\kappa^{-2a}).
\tag{7}
$$
This follows by bounding $\sqrt{u^2+|y|^2}-u$ by $|y|^2/(2u)$ for each positive longitudinal length $u$.

For an unbalanced $v$, (5) holds at $(\gamma,\rho)=(1/8,\rho_0)$, so there is a primitive $h$ with $h\cdot v=1$ and
$$
|h|\le P=C_d/\rho_0 .
$$
Fix a sufficiently large dimensional constant in $P$. Form a pool of candidate direct steps: all nonzero integer vectors of length at most $3L$ satisfying $|h\cdot z|\le C'_d$ for some such short primitive $h$, with the bound $C'_d$ chosen large enough below. It contains every unbalanced vector. Since $P\lesssim L$, (3) bounds its size by
$$
O(L^{d-1}P^{d-1})=O(H^d\kappa^{1/8}).
\tag{8}
$$

For a second, narrower test set
$$
\rho=\delta L\kappa^{-b/2}\le\rho_0,\qquad
\gamma=\kappa^{-b}/8.
$$
Call the unbalanced vector exceptional if (5) also holds for this test. By §2 either there is a certificate $h\cdot v=1$ with $|h|\le D^{-1}+C_d\gamma/\rho$, or there is a second primitive certificate $g\cdot v=0$ with $0<|g|\le Q=C_d/\rho$. In the first case $D\ge2$ and $|h|\ge1$ allow the bound $|h|\le 2C_d\gamma/\rho$. By (3) this case accounts for at most
$$
O(L^{d-1}(\gamma/\rho)^{d-1})
 =O(H^d\kappa^{-3/2})
$$
vectors. In the second case use the original $h$ of length at most $P$. Take $Q\ge P$ by increasing its constant. If $P<1$ there are no unbalanced vectors. Otherwise we may apply (4), because
$$
PQ\lesssim H^{2/(d-1)}\kappa^{-2+a+b/2}\lesssim L
$$
for $d\ge3$. This second case accounts for at most
$$
O(L^{d-2}(PQ)^{d-1})
 = O(H^d\kappa^{-d+13/8}).
\tag{9}
$$
Include every exceptional vector as a direct step. Their total length over the shells is $O(H^{d+1})$ since both powers of $\kappa$ are strictly below $-1$.

## 4. Sparse direct links for all other unbalanced vectors

If an unbalanced vector is not exceptional, there is $y_0\in\Lambda$ with $|y_0|\le\rho$ and $\|\chi(y_0)\|\ge\gamma$. For every $y\in\Lambda$ of length at most $\rho$, either $y$ or $y+y_0$ has character distance at least $\gamma/2$. This gives
$$
\gtrsim D\rho^{d-1}\gtrsim \kappa^{d-3/2}
\tag{10}
$$
distinct integer vectors $z=\theta v+y'$ with $\gamma/2\le\theta\le1/2$, $y'\perp v$ and $|y'|\le2\rho$. Indeed, the projected lattice has at least $c_d\rho^{d-1}/\det\Lambda$ points in its centered radius-$\rho$ ball: average over translates of the half-radius ball and subtract one point from the resulting set. Translation by $y_0$ and sign choices combined lose at most a factor four, and $\det\Lambda=1/D$.

For every such $z$ the step $v-z$ is in the pool (8). Its length is below $3L$ and the original $h$ satisfies
$$
|h\cdot(v-z)|\le 1+2P\rho\le C'_d .
$$
Also $|z|\le0.6D$ for small $c_d$, and the same projection estimate as in (7) gives
$$
|z|+|v-z|\le D(1+C\delta^2),
\tag{11}
$$
since $\rho^2/(\gamma D^2)\le8\delta^2$. Thus each remaining unbalanced vector admits at least the number (10) of different direct-step candidates, leaving a short residual $z$.

Select each pool member independently with probability
$$
p=\min\{1,C_d''(\log\kappa)\kappa^{-(d-3/2)}\}.
$$
For each remaining unbalanced $v$ whose candidates were all missed, add $v$ itself. With $C_d''$ sufficiently large the probability of this last event is at most $\kappa^{-4}$ by (10) (and zero for $p=1$). The expected weight selected or added in this shell is at most
$$
C L H^d\kappa^{1/8}
\left(C_d''(\log\kappa)\kappa^{-(d-3/2)}+\kappa^{-4}\right).
$$
This sums to $O(H^{d+1})$, since $1+1/8-(d-3/2)\le-3/8$ for $d\ge3$. Each shell may be fixed separately with cost no larger than this estimate. In fact (6) makes the unbalanced pool unnecessary once $\rho_0$ is large. Allowing opposite signs of the selected steps costs at most a factor two.

## 5. Stretch and restriction to the finite grid

To keep slack in balanced recursion, define
$$
F(D)=1-\tfrac12\min\{1,(H/D)^{2a}\}\qquad (D>0).
$$
We claim that every nonzero integer displacement $v$ can be walked with the selected steps at cost at most $D(1+\epsilon F(D))$. Use induction in increasing squared length. Direct steps and the initial range are immediate. For a balanced split, $D\ge2H$ and
$$
F(D)-F(0.9D)\ge c'_d\kappa^{-2a}
$$
for a constant $c'_d>0$. By (7) and induction the stretch is at most
$$
(1+\epsilon F(0.9D))(1+C\delta^2\kappa^{-2a})
 \le 1+\epsilon F(D)
$$
by choosing $c_d$ small. For an unbalanced vector not selected directly, the step $v-z$ is available and only the residual $z$ needs recursion. By (11) and $|z|\le0.6D$, the stretch is at most $1+C\delta^2+0.6\epsilon F(D)\le1+\epsilon F(D)$ since $F(D)\ge1/2$. These choices involve only dimensional constants.

For endpoints in $G_{n,d}$ all vertices of the chosen walks lie inside a common enlarged integer box of side $O_d(n)$ since the total walk length is at most $2\sqrt d\,n$. Include the translations of each allowed step with both endpoints in this box. Clamp each vertex coordinate to $[0,n-1]$, replacing every edge by the direct edge between the clamped integer vertices and discarding loops or duplicates. Clamping is nonexpansive and fixes the original endpoints. Hence the result is a graph on the required grid, with stretch at most $1+\epsilon$ and total weight $O_d(n^d H^{d+1})$. The complete graph supplies the other upper bound in (1).

## 6. Lower bound, including Steiner networks

This proof works for all $d\ge2$. For the near-parallel path principle used below, compare [Bhore and Tóth, *On Euclidean Steiner (1+ε)-Spanners*, Lemma 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol187-stacs2021/LIPIcs.STACS.2021.13/LIPIcs.STACS.2021.13.pdf#page=4). We first count rank-two integer lattices of the form $\Gamma=E\cap\mathbb Z^d$ for two-dimensional linear spaces $E$ spanned by integer vectors. The number with determinant at most $T$ is $O_d(T^d)$ for $T\ge1$. Indeed a shortest vector $x$ has length $O(\sqrt T)$ by the basis argument (2), and it extends to a basis with second vector $y$ having parallel component of magnitude at most $|x|/2$ and orthogonal component of length at most $T/|x|$. In a dyadic range $r\le|x|<2r$ there are $O(r^d)$ choices of $x$ and, by enclosing unit cubes, $O(r(T/r)^{d-1})$ choices for $y$. Summing $O(r^2 T^{d-1})$ over dyadic $1\le r\lesssim\sqrt T$ proves the count.

Let
$$
m=\left\lfloor c\,\min\{n,\epsilon^{-(d-1)/(2d)}\}\right\rfloor
$$
with $c>0$ a sufficiently small dimensional constant. For $m\ge1$ there are $\gtrsim m^d$ positive primitive vectors with entries at most $m$ and maximum entry at least $m/4$. The nonprimitive fraction is at most $\sum_{j\ge2}j^{-d}\le3/4$, and the fraction discarded at the small end is at most $4^{-d}$.

Take $T=10d\sqrt\epsilon\,m^2$. Delete any of these vectors belonging to a rank-two lattice as above of determinant at most $T$. If $T<1$ none are deleted. Otherwise $T\lesssim m$ by the choice of $m$, so each such lattice of determinant $D'$ contains $O(m^2/D')$ vectors of length at most $\sqrt d\,m$ by (2). Summing dyadically, at most
$$
O(m^2 T^{d-1})=O(m^d\epsilon^{(d-1)/2}m^d)
$$
are deleted. This leaves $\gtrsim m^d$ vectors for small $c$. For each retained $v$ and any integer vector $w$ not parallel to it, $|v\wedge w|>T$: the lattice in their span has determinant at most that area.

Each retained displacement has $\gtrsim n^d$ translations with endpoints on the grid. For each take a simple stretch-$(1+\epsilon)$ route in any admissible Steiner network, subdividing edges at intersections and merging overlaps. The route lies in the ellipsoid with the two endpoints as foci and semiminor length $\frac12\sqrt{2\epsilon+\epsilon^2}|v|$. Also, writing $e$ for the oriented unit tangent and $\hat v=v/|v|$,
$$
\int |e-\hat v|^2\,d\ell
 =2(\text{route length}-|v|)\le2\epsilon|v|.
$$
Charge only the length with $|e-\hat v|\le2\sqrt\epsilon$, at least $|v|/2\gtrsim m$.

If the same elementary segment is charged by two different retained directions, the unit vectors agree up to sign within $4\sqrt\epsilon$. The corresponding parallelogram area is at most $4d\sqrt\epsilon\,m^2<T$, impossible unless they are parallel, hence identical by primitivity and positivity. For a single retained direction, if routes from two starts charge a common point, the difference of the starts has perpendicular component at most $\sqrt{2\epsilon+\epsilon^2}|v|$ by the ellipsoid bound. Its wedge with $v$ again has area below $T$. The starts therefore differ by an integer multiple of $v$. Only boundedly many such starts can use the same point since each route has length at most $2|v|$. This bounds the reuse of almost every unit of network length by a constant. The required length is at least a constant times $n^d m^{d+1}$, proving (1). When $\min(n,\epsilon^{-(d-1)/(2d)})$ is bounded, a connected network must already spend $\gtrsim n^d$ length inside the disjoint radius-$1/3$ balls about the terminals.
