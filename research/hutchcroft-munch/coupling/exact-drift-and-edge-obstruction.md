# Two facts about the local drift problem

Research draft, 13 December 2026. Neither fact proves or disproves the pointwise diffusion conjecture.

## 1. Exact constant drift

Let $P$ be the half-lazy walk, preserving 1-Lipschitz functions, and $\Delta=P-I$. On a finite ball $B$, write
$$
\lambda_B=\max_{\operatorname{Lip}(u)\le1}\min_{x\in B}\Delta u(x).
$$
Then the same value is attained with **exact equality** $\Delta v(x)=\lambda_B$ at every $x\in B$, with $v$ bounded and globally 1-Lipschitz. In fact one can also require $\Delta v\le\lambda_B$ everywhere.

Choose an optimizer $u$ (pinning its value at one point gives compactness on the finite one-step neighborhood; extend by the Lipschitz extension formula). Clamp it above and below to the range on that neighborhood. Since $\lambda_B\ge0$, the iterates
$$
v_0=u,\qquad v_{n+1}=\max\{u,Pv_n-\lambda_B\}
$$
are increasing, bounded above by $\sup u$, and 1-Lipschitz. Their limit solves $v=\max\{u,Pv-\lambda_B\}$. This implies $\Delta v\le\lambda_B$, with equality where $v>u$. At any remaining $x\in B$ we have $v(x)=u(x)$ and $Pv(x)\ge Pu(x)$, so equality again holds. Thus for the transport-gradient kernel of the [companion note](gradient-rigidity.md), $Kdv=dv$ exactly on all edges in $B$.

## 2. Even nonuniform positive edge weights can fail

Let $G=C_7\square P_3$, with coordinates $(i,j)$, $i$ cyclic modulo seven and $j\in\{0,1,2\}$. Call the edges changing $i$ horizontal, and write $H$ for all their orientations. For every choice of optimal one-step plans and shortest path routings used to define $K$, **no strictly positive edge weights** $m$ satisfy $mK\le m$ on the ordinary directed edges (cemetery excluded).

For a horizontal edge, translation by one step on the cycle provides a cost-one coupling. After a cyclic relabeling and possibly reversing the cycle, the two supports project into $\{-1,0,1,2\}$. The lifted first coordinate on this set is 1-Lipschitz for the ambient distance since the cycle length is seven. Extending it by a function of the cycle coordinate alone gives a dual witness for cost one. Every optimal transport must have equality along every step in every routed path. The witness is constant on vertical edges, so all steps are horizontal. Therefore $K(e,H)=1$ for every $e\in H$.

For a vertical edge $x=(i,0)\to y=(i,1)$, write $z=(i,2)$ and $x_\pm,y_\pm$ for horizontal neighbors. The following plan couples $P_x$ to $P_y$:

| Pair | Mass | Distance |
|---|---:|---:|
| $x\to x$ | $1/8$ | 0 |
| $y\to y$ | $1/6$ | 0 |
| $x_\pm\to y_\pm$ | $1/8$ each | 1 |
| $x\to y$ | $1/4$ | 1 |
| $x\to z$ | $1/8$ | 2 |
| $x_\pm\to y$ | $1/24$ each | 2 |

The cost is $11/12<1$, proving the curvature condition also on vertical edges by symmetry. In every coupling the projected masses at $i\pm1$ differ ($1/6$ versus $1/8$), so a positive mass must change first coordinate. Thus $K(e,H)>0$ for every vertical $e$. If $m$ is positive, finiteness now gives
$$
(mK)(H)=m(H)+\sum_{e\notin H}m(e)K(e,H)>m(H).
$$
This contradicts column subinvariance. The obstruction also applies after replacing $K$ by any nontrivial lazy version. It concerns a specific way to sum gradient dissipation, not the underlying walk, which is on a finite graph of maximum degree four.

