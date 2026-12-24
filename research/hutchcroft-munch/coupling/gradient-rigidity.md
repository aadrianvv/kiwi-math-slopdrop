# Finite-radius control of the Laplacian by transport-gradient dissipation

Research draft, 13 December 2026. This is a local estimate, not the general pointwise diffusion theorem.

Let $G$ be a connected undirected graph of maximum degree $D\ge2$ (loops and multiplicities allowed), with at least two vertices. Write $Q$ for simple random walk, $P=(I+Q)/2$, $\Delta=P-I$, $d$ for graph distance, and $du(x,y)=u(y)-u(x)$ on ordered adjacent *distinct* vertices. Assume $W_1(P_x,P_y)\le1$ on every edge.

For each unoriented edge choose an optimal transportation plan of $P_x$ to $P_y$ in units of $1/(2\deg x\deg y)$ and a shortest path for each transported pair. Such a plan exists by integral min-cost flow. Reverse the plan and paths when reversing the edge. For $e=(x,y)$ let $K(e,e')$ be the sum of masses whose path traverses $e'$ in its specified orientation. Its row sum is at most one; assign the residual to an absorbing cemetery state $\dagger$. Set $du(\dagger)=0$. Then
$$
Kdu=dPu.
$$
Define
$$
E_u(e)=\sum_{e'}K(e,e')\big(du(e')-du(e)\big)^2,
$$
including the cemetery. The choices of routings and plans need not be consistent between different edges, apart from reversal.

**Proposition.** There are finite $L=L(D)$ and $C=C(D)$ such that at every vertex $o$, for every function $u$,
$$
|\Delta u(o)|^2\le C\sum_{e\subset B(o,L)} E_u(e). \tag{1}
$$
The sum runs over both orientations. Neither doubling nor a relative volume estimate is needed.

**Proof.** Suppose first that all the defects on the right vanish. Along every positive $K$ transition out of these edges the gradient is unchanged, and hence $d\Delta u=0$ on the edges of the ball. Thus $\Delta u$ is a constant $b$ there.

List the root gradients $r_i=u(y_i)-u(o)$ over the distinct neighbors $y_i\ne o$. Label layers by distance to $o$. Every outward radial edge $x\to y$ from layer $k$ to layer $k+1\le L$ has gradient equal to a root gradient. For $k=0$ this is tautological. Otherwise choose a predecessor $z$ of $x$ on layer $k-1$. Its positive $P_x$ mass is sent in part to some $w$ in the support of $P_y$, necessarily on layer at least $k$. The routed path contains a step from layer $k-1$ to $k$. This step has the original gradient, proving the assertion inductively.

Every horizontal edge $x\to y$ in layer $k\le L$ has gradient of the form $\pm r_i$ or $r_i-r_j$. Again take a predecessor $z$ of $x$, and a positive pairing $z\to w$ with $w$ in the support of $P_y$. If $z=w$, it is also a predecessor of $y$ and the gradient is a difference of two outward radial gradients. Otherwise the first step of the routed path starts at $z$ and has the gradient of $x\to y$. It is radial in one direction or horizontal on layer $k-1$. This proves the assertion by induction since layer zero has no horizontal edges.

Suppose $b\ne0$. Fix one such representation on each unoriented edge of the ball and use its negative for the reverse. Write $a_e$ for its integral coefficient row, padded to $D$ columns, with $\|a_e\|_1\le2$. Put $a_e=0$ on loops. The equations
$$
\left(\sum_{y\sim x}a_{xy}\right)v=\deg x,\qquad x\in B(o,L-1)
$$
(counting multiplicities) are feasible by taking $v=r/(2b)$. There are finitely many possible rows and right-hand sides, depending only on $D$. Thus every feasible subsystem admits a solution with $\|v\|_\infty\le M_D$ for a uniform finite $M_D\ge1$: discard repeated equations and take the maximum of the minimum norms over feasible subsystems. The antisymmetric function $a_e v$ on edges now has absolute value at most $2M_D$ and divergence $\deg x$ at every interior vertex. Summation over $B(o,j)$ for $0\le j<L$ gives
$$
\pi(B(o,j))\le 2M_D|\partial_E B(o,j)|\le 2M_D\,\pi(S(o,j+1)),
\qquad \pi(x)=\deg x.
$$
Consequently $\pi(B(o,L))\ge (1+1/(2M_D))^L$. This contradicts $\pi(B(o,L))\le D(1+L)^{2D-2}$ for sufficiently large fixed $L=L(D)$ by [Ding, Liu and Zhou, Theorem 2.1](https://arxiv.org/abs/2612.15157), applied to $Q$ with positive off-diagonal entries at least $1/D$ and half-lazy version $P$. The two-vertex case obeys the same numerical upper bound directly.

This proves that the nullspace of the right-hand quadratic form is contained in the nullspace of the left. Both forms use only a bounded neighborhood of $o$ (radius $L+4$ suffices). There are finitely many possible such forms up to relabeling, by the degree bound, the denominators and the path length bound of three. On each, finite-dimensional norm equivalence on the quotient by the nullspace gives (1); take the largest constant. $\square$

For context, [Münch's reverse Poincaré inequality](https://arxiv.org/abs/1907.13514) bounds heat-flow gradients using the pair-coupling meeting probability. The estimate here instead compares a local Laplacian to dissipation on routed edges; it does not identify a parabolic averaging procedure that sums this local estimate.

**Parabolic form.** Put $T=(I+P)/2$ and $H=(I+K)/2$, including the cemetery; then $Hdu=dTu$. Let $V_u=H((du)^2)-(dTu)^2$. Since $H$ retains the original edge with mass at least $1/2$, the independent-copy variance identity implies $V_u(e)\ge E_u(e)/4$. Thus (1) also holds with $4C\sum V_u$ on the right. Moreover for a 1-Lipschitz $f$,
$$
\sum_{j=0}^{t-1} H^{t-1-j}V_{T^j f}
=H^t((df)^2)-(dT^t f)^2\le1. \tag{2}
$$
The unresolved issue is the mismatch between the all-directions neighborhood in (1) and the edge process in (2). For example coordinate translations on the square lattice give an allowed edge process preserving each oriented coordinate direction separately.

