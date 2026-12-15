# Arithmetic dominance and the typical lattice width at fixed area

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Use the notation of [*The logarithmic constant for inequivalent convex lattice polygons*](PROOF.md). Write $c_{\rm pl}$ and $c_{\rm row}$ for the two suprema in (3) there, with the plane and row reference measures respectively. Recall that $\mathfrak c=\max(c_{\rm pl},c_{\rm row})$, $T=A^{1/3}$, and $H(A)$ counts affine lattice classes of area exactly $A$.

**Theorem.** With natural logarithms,
$$
\boxed{\displaystyle
\mathfrak c=c_{\rm row}>c_{\rm pl}
=3\left(\frac{2\pi^2\zeta(3)}{\zeta(2)}\right)^{1/3}.}
\tag{A1}
$$
In particular the continuum approximation alone gives a strictly wrong leading constant. There exist absolute constants $0<c<C$ and $\delta>0$ such that a uniformly chosen class of area $A$ satisfies
$$
\mathbb P\{cA^{1/3}\le w(P)\le C A^{1/3}\}
\ge 1-\exp(-\delta A^{1/3})
\tag{A2}
$$
for all sufficiently large $A$ with $2A$ integral. Here $w(P)$ is the least width measured by a nonzero integral linear form, an affine lattice invariant. The same assertion holds for uniform classes of area at most $A$, allowing different constants.

The related arithmetic oscillation for the **fixed-box** counting constant is attributed to Halász in [Bárány's survey, §10, p. 15](https://www.renyi.hu/~barany/cikkek/psurveyAMS.pdf#page=15). We need an oscillation for a different weight and must retain it after minimization in a Lagrange multiplier. The argument below proves that directly. We do not assume the Riemann hypothesis.

## 1. Sharp plane upper bound

Put $F(q)=-\log(1-e^{-q})$ for $q>0$ and $Z=\zeta(3)/\zeta(2)$. The entropy integrand of (3) satisfies
$$
\mathcal E(r)\le qr+F(q)\quad(r\ge 0),
\qquad \text{with equality at }r=(e^q-1)^{-1}.
\tag{A3}
$$
This follows by differentiation. To use it for the plane problem one needs a weight adapted to the shape, since Euclidean perimeter is not bounded above by area.

Fix an admissible closed measure $M$ in the plane problem, write $L=\int |z|\,dM(z)$, and partition directions into sectors $I$ of mesh $\eta<1$. Use $v_I=\int_I z\,dM(z)$ as edges, omitting zeros. They are in angular order and sum to zero. By the sector estimate of the main proof the resulting polygon has area $B=\mathcal A(M)+O(\eta L^2)$, positive for small $\eta$. Translate it to put its Santaló point at zero and call it $P$. The [Blaschke–Santaló inequality](https://arxiv.org/pdf/math/0609553#page=2) gives $B|P^\circ|\le\pi^2$, where $P^\circ$ is the polar body.

Let $J$ be clockwise rotation by $\pi/2$, and put $h(z)=\sup_{p\in P}\langle p,Jz\rangle$. This is positively homogeneous, positive off zero, and $L$-Lipschitz since the diameter of $P$ is at most $L$ and the origin is in $P$. Therefore
$$
\int h\,dM=\sum_I h(v_I)+O(\eta L^2)=2B+O(\eta L^2).
$$
For the error, replace every vector in a sector by the vector of the same length pointing along one common ray in it. The resulting total change in the integral and in the sum is at most $2\eta L^2$ combined. The last identity for the sum follows from the triangles joining the origin to the edges of $P$.

Take $q=th(z)$ in (A3). The atoms in $M$ can only increase the upper bound. Since $\{h\le u\}$ has area $u^2|P^\circ|$, expanding $F$ into exponentials gives
$$
\int\mathcal E(\rho)\,d\omega_{\rm plane}
\le t(2B+O(\eta L^2))+\frac{2 Z |P^\circ|}{t^2}
\le t(2B+O(\eta L^2))+\frac{2\pi^2 Z}{Bt^2}.
$$
Let $\eta$ tend to zero at fixed $t>0$, then minimize in $t$. The result is at most $3(2\pi^2 Z)^{1/3}\mathcal A(M)^{1/3}$, proving the upper bound in (A1).

## 2. Elliptical lower tests

For $a>0$ let
$$
h_a(x,y)=\sqrt{(x/a)^2+(ay)^2},\qquad
\Phi_{\omega,a}(t)=2\sqrt\pi\,t+\int F(t h_a(z))\,d\omega(z).
$$
For either reference measure $\omega$ in the main proof,
$$
c_\omega\ \ge\ \min_{t>0}\Phi_{\omega,a}(t).
\tag{A4}
$$
Indeed, the linear map in $h_a$ has determinant one. Thus $\int h_a\,dM\le2\sqrt\pi$ for a closed $M$ implies $\mathcal A(M)\le1$ by the Euclidean isoperimetric inequality, first for polygons, then by grouping sectors into total vectors and taking the limit.

Use the symmetric density $\rho_t(z)=(e^{t h_a(z)}-1)^{-1}$. Its weighted length $\int h_a\rho_t\,d\omega$ decreases continuously from infinity to zero, so it equals $2\sqrt\pi$ at a unique $t$. This is precisely where the derivative of $\Phi_{\omega,a}$ vanishes. The integrals and differentiation on compact positive $t$-intervals are justified by exponential decay at infinity and, for the plane at the origin, at worst an integrable logarithm for $F$ and boundedness of $h_a\rho_t$. The row measure stays away from zero. By (A3) the entropy at this $t$ equals the minimum in (A4).

To fit (3), approximate $\rho_t$ from below by centrally symmetric step functions on boxes truncated away from both axes, with null boundaries and increasing ranges, using cell infima and meshes tending to zero. The excluded axes are null for both reference measures. The approximations converge almost everywhere, their weighted lengths do not exceed the target, and their entropies converge by domination by $\mathcal E(\rho_t)$. They are closed by symmetry and have positive area once their support spans two independent directions of positive angular mass. For example, group opposite sectors together into pairs of opposite total vectors. The polygon from these vectors is the Minkowski sum, up to translation, of the segments given by one vector from each pair: its supporting vertex in any generic direction is the sum of the corresponding support endpoints, which change one at a time in angular order. Hence its area is the sum of absolute pairwise determinants among one representative per pair (adding a segment increases area by its length times perpendicular width). Two separated families of directions with positive length on a common half-circle give a positive lower bound as the sectors shrink. This proves (A4).

For the plane the objective is independent of $a$ and equals
$$
\Phi_0(t)=2\sqrt\pi\, t +\frac{2\pi Z}{t^2}.
$$
Its minimum, at $t_0=(2\sqrt\pi\,Z)^{1/3}$, is the upper bound in §1. It remains to beat this minimum using the row measure.

## 3. The row correction

Write $\Phi_a=\Phi_{\omega_{\rm rows},a}$ and define
$$
f(v)=\int_{\mathbb R}\exp(-\sqrt{x^2+v^2})\,dx,\quad
b_n=\frac1{n^2}\sum_{d\mid n}d\varphi(d),\quad
D(u)=\sum_{n\ge1} b_n f(nu)-\frac{\pi Z}{u}.
$$
Expand $F(q)=\sum_{j\ge1}e^{-jq}/j$. On row $s\ge1$ the integral in the horizontal direction for term $j$ contributes $(a/t) j^{-2}f(jsta)$ before multiplying by $\varphi(s)/s$. Combining $n=js$ and both signs of $s$ gives
$$
\Phi_a(t)=\Phi_0(t)+\frac{2a}{t}D(at).
\tag{A5}
$$
We will use
$$
|D(u)|+|uD'(u)|=O(\log(2/u))\quad(0<u\le1),
\qquad D(u)>u^{3/4}\quad\text{for arbitrarily small }u>0 .
\tag{A6}
$$

For the first assertion, Möbius inversion gives
$\sum_{s\le R}\varphi(s)/s=R/\zeta(2)+O(\log(2+R))$ by summing $\sum_{d\mid s}\mu(d)/d$. Summing this bound with $R$ replaced by $R/j$ and weights $j^{-2}$ proves
$$
\sum_{n\le R} b_n=ZR+O(\log(2+R)).
$$
The functions $k(v)=f(v)$ and $k(v)=v f'(v)$ decay exponentially at infinity together with their derivatives, and their derivatives are bounded near zero. In fact $|f'(v)|\le 2$, and differentiating twice bounds $|f''(v)|$ near zero by the integral of $(1+1/r)e^{-r}$ over $x\in\mathbb R$ with $r=\sqrt{x^2+v^2}$, which is $O(\log(2/v))$. Also $\int_0^\infty f(v)\,dv=\pi$ by polar coordinates, and $\int_0^\infty v f'(v)\,dv=-\pi$. Partial summation gives
$$
\sum_{n\ge1} b_n k(nu)=\frac{Z}{u}\int_0^\infty k(v)\,dv+
O\left(\int_0^\infty |k'(v)|\log(2+v/u)\,dv\right),
$$
which proves both bounds.

For the oscillation use the Mellin transform $B(s)=\int_0^1 D(u)u^{s-1}du$, initially holomorphic for $\Re s>0$. For $\Re s>1$,
$$
\begin{aligned}
B(s)={}&
\frac{\sqrt\pi\,\Gamma(s+1)\Gamma(s/2)}{\Gamma((s+1)/2)}
\frac{\zeta(s)\zeta(s+2)}{\zeta(s+1)}
-\frac{\pi Z}{s-1}\\
&-\int_1^\infty\sum_{n\ge1}b_n f(nu)u^{s-1}du.
\end{aligned}
\tag{A7}
$$
The gamma factor is $\int_0^\infty f(v)v^{s-1}dv$ by polar coordinates in the upper half-plane. The zeta quotient is $\sum b_n n^{-s}$ by the divisor formula. The last integral is entire by exponential decay, so (A7) gives a meromorphic continuation.

There is no singularity on the real interval $(-1,\infty)$. At $1$ the residue cancels, at $0$ the pole of $\Gamma(s/2)$ is canceled by the zero of $1/\zeta(s+1)$, and $\zeta$ does not vanish on the real interval $(0,1)$ by the alternating series. But there is a pole at some nonreal $s_*$ with $-1/2\le\Re s_*<0$. Indeed $\zeta$ has a nonreal zero in the open critical strip with real part at least $1/2$ by its [classical zero distribution and symmetry](https://dlmf.nist.gov/25.10). Subtract one from that zero. Neither $\zeta(s_*)$ nor $\zeta(s_*+2)$ vanishes there, and the gamma factor is finite and nonzero.

Suppose $D(u)\le u^{3/4}$ for $0<u<u_0<1$. The Mellin transform of the nonnegative function $u^{3/4}-D(u)$ on this interval is meromorphic by (A7), with the same nonreal pole, but has no real singularity on $(-3/4,\infty)$. This is impossible by the positivity argument of Landau: the abscissa of convergence is at most zero and at least $\Re s_*$ (absolute convergence farther left would contradict the pole). If the transform extended holomorphically to a neighborhood of the real abscissa, its Taylor series about a nearby real point on the right would converge at some real point to the left of the abscissa. At that point all integrated terms of the expansion of $u^{s-1}$ about the center are nonnegative, since $u<1$. Monotone convergence would give convergence of the defining integral there, a contradiction. This proves (A6).

## 4. Minimizing without losing the oscillation

On $I=[t_0/2,2t_0]$, (A5) and (A6) give
$$
\|\Phi_a-\Phi_0\|_{C^1(I)}=O(a\log(2/a))
$$
as $a\downarrow0$. The convex function $\Phi_a$ attains its minimum in $I$ for small $a$, since its values at both endpoints exceed its value at $t_0$. On $I$, $\Phi_0(t)\ge\Phi_0(t_0)+c_0(t-t_0)^2$ for some $c_0>0$. Thus by completing the square,
$$
\min_{t>0}\Phi_a(t)\ \ge\
\Phi_0(t_0)+\frac{2a}{t_0}D(at_0)-O(a^2\log^2(2/a)).
$$
Take $a\downarrow0$ along a sequence with $D(at_0)>(at_0)^{3/4}$. The positive term is at least a constant times $a^{7/4}$, dominating the error. This proves strict inequality by (A4).

## 5. From exponential rates to lattice width

Every class has a representative in a box of vertical size $w=w(P)$ and horizontal size at most $7A/w$. Indeed choose a primitive minimizing form as the vertical coordinate and extend it to an integral unimodular basis. Translate a bottom vertex to the origin and use an integral horizontal shear to make the horizontal coordinate of a top vertex at most $w/2$ in absolute value. Every point of the polygon is within horizontal distance $2A/w$ of the segment joining these vertices, at the same height, by the area of their triangle. Thus the horizontal range is at most $4A/w+w/2$. By the planar box lemma in the main proof, $w^2\le 6A$, as claimed.

The upper bound in §5 of the main proof consequently applies to classes of any prescribed width $w$. Along any sequence $w/T\to0$ their normalized logarithmic count has limsup at most zero, and along any sequence $w/T\to\infty$ it has limsup at most $c_{\rm pl}$, using the plane supremum in that proof. There are only polynomially many widths. Fix a number $r$ strictly between $c_{\rm pl}$ and $\mathfrak c$. For some integer $j$ and all sufficiently large $A$ the number of classes with $w/T\notin[1/j,j]$ is at most $\exp(rT)$. Otherwise take examples for $j\to\infty$ and $A\to\infty$, choose the most populated exceptional width, and pass to a subsequence in one of the two regimes, contradicting its upper bound. The exact-area limit now implies (A2).

For cumulative classes the total with area below $A/2$ already has exponentially small proportion by the cumulative limit. For areas in $[A/2,A]$, enlarge the allowed width interval by lowering the constant $c$ by a factor $2^{1/3}$ and combine the exact-area estimates. This proves the cumulative assertion.
