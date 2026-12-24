# The surface-loss flux constant need not be sharp at nonsimple vertices

In dimension three consider the rectangular bipyramid
$$
 K=\{(x,y,z):h(x,y)+|z|\le1\},\qquad h(x,y)=\max(3|x|,2|y|).
$$
Use uniform surface probability measure, of density $g=1/\mathcal H^2(\partial K)$. For any nonempty compact convex $P\subset K$ write $U(P)=\mu(\partial K\setminus P)$ and $\Delta(P)=V_2(K)-V_2(P)$. Let $\rho$ be the vertex flux constant (2) in the [surface large-loss companion](random-polytope-wall-surface-tails.md).

**Proposition.** Here $\rho=(1-1/\sqrt{10})/(2g)$, but
$$
                 \limsup_{0<U(P)\to0}\frac{\Delta(P)}{U(P)}<\rho.
 \tag{1}
$$
In particular $\liminf_{s\downarrow0} I(s)/s>\rho^{-1}$ for its finite-threshold cost $I(s)$ in the surface companion. Thus the simple-polytope constant cannot be extrapolated to all polytopes even with constant density; this does not evaluate the true constant or assert a limit for this nonsimple example.

## 1. The flux directions and the equality conditions

At the upper apex the four unit normals are $(\pm3,0,1)/\sqrt{10}$ and $(0,\pm2,1)/\sqrt5$. The nearest point to the origin of their convex hull is $(0,0,1)/\sqrt{10}$: every point has third coordinate at least $1/\sqrt{10}$, and the midpoint of the first pair attains it. At the lower apex apply reflection. At a base vertex the normals have horizontal magnitudes $3/\sqrt{10}$ and $2/\sqrt5$ in the two distinct coordinate-axis directions, each accompanied by both signs of the vertical component. For fixed aggregate weights in these directions the vertical component can be set to zero by equalizing its pair. The squared-norm minimization between the two orthogonal horizontal vectors gives distance $(10/9+5/4)^{-1/2}=6/\sqrt{85}$, larger than $1/\sqrt{10}$. This proves the claimed value of $\rho$.

Let $\zeta_+=(0,0,1)$ and $\zeta_-=(0,0,-1)$ at the apices. The inequalities for the calibrating field in §3 of the surface companion are $z_v\cdot\nu_H\ge1-2\rho g=1/\sqrt{10}$. They hold at the two apices for $z_v=\zeta_\pm$, with strict inequality on the two wall normals in the $y$ direction there. At each base vertex the unit vector in the direction of the nearest point of its normal hull has dot product at least $6/\sqrt{85}$ with all its incident unit normals, by the first-order nearest-point inequality. Shrink this unit vector slightly, preserving strict inequalities and giving norm strictly less than one. Interpolate these choices in a face-compatible vertex triangulation of $K$, obtaining the Lipschitz field $z$. Its norm satisfies $|z|<1$ except at the two apices: any interpolation involving a base vertex has strict norm slack, and the two apex vectors are opposite. On each old wall the dot-product inequality is strict except possibly at its apex, and it is strict everywhere on the walls in the $y$ direction.

For full-dimensional $P$, let $A=\partial K\setminus P$ and $B=\partial P\setminus\partial K$, ignoring boundary-null sets. The divergence identity, canceling the shared wall portions, gives
$$
 \int_A [z\cdot\nu_K-(1-2\rho g)]\,dS+
 \int_B [1-z\cdot\nu_P]\,dS
 = 2(\rho U(P)-\Delta(P))+\int_{K\setminus P}\operatorname{div}z\,dx.
 \tag{2}
$$
The two terms on the left are nonnegative. By the deterministic volume estimate in §3 of the surface companion, the last integral on the right is $O(U^{3/2})$ and $U\to0$ implies $P\to K$ in Hausdorff distance, forcing full dimension. In addition $\mathcal H^2(B)\le\mathcal H^2(A)=U/g$ by monotonicity of $V_2$.

Suppose along a sequence $U\to0$ that $\Delta/U\to\rho$. Then (2) says both nonnegative slack integrals are $o(U)$. By compactness, old losses have area $o(U)$ outside any fixed neighborhoods of the apices, and old losses on all $y$ walls have area $o(U)$. Likewise replacement area is $o(U)$ outside any fixed neighborhoods of the apices, from the strict norm slack there. In a fixed chart near either apex the integral over its replacement faces of $1-\zeta_\pm\cdot\nu_P$ is also $o(U)$: within distance $\eta$ of that apex replace $z$ by $\zeta_\pm$ at cost $O(\eta)U$ using Lipschitz continuity and the replacement-area bound; outside that small neighborhood the relevant replacement area is $o(U)$. Then send $\eta\downarrow0$.

## 2. A local graph obstruction

Choose a small fixed horizontal disk about the origin. At the upper apex, using inward depth $t=1-z$, the old upper boundary is the graph $t=h(x,y)$. Over a slightly larger disk, every vertical fiber of $P$ is nonempty for sufficiently small $U$, since $P\supset(1-e)K$ for some $e\to0$ by the Hausdorff–homothetic argument in the surface companion. Let the smallest inward depth on a fiber be $f(x,y)$. It is a convex function with $h\le f\le h+e$ (the upper graph of $(1-e)K$ is at depth $h+e$ by homogeneity). In the smaller disk its Lipschitz norm is bounded by a fixed constant, by convexity and uniform bounds on the larger disk. The same holds in the reflected lower chart.

Let $D=\{f>h\}$ in the smaller disk in the chosen chart. Its old area is comparable to its planar area. For points of $D$, the graph of $f$ belongs to the replacement boundary; the corresponding quantity $1-\zeta_\pm\cdot\nu_P$ equals $1-(1+|\nabla f|^2)^{-1/2}$ at almost every point and is bounded below by $c|\nabla f|^2$ using the uniform Lipschitz bound. The graph area is at least planar area. From §1 we therefore have
$$
 |D\cap\{2|y|>3|x|\}|=o(U),\qquad \int_D|\nabla f|^2=o(U)
 \tag{3}
$$
in either chart. Yet the old-loss concentration implies that, in at least one chart after passage to a subsequence, $|D|\ge c_0 U$. Fix this chart.

Put $H=f(0)\ge0$. At an almost-everywhere differentiability point $p=(x,y)\in D$, convexity gives $p\cdot\nabla f(p)\ge f(p)-H\ge c_1|p|-H$, where $h(p)\ge c_1|p|$ for a fixed $c_1>0$. Thus $|\nabla f|\ge c_1/2$ on the portion of $D$ with $|p|\ge 2H/c_1$. The second estimate of (3) makes the area there $o(U)$. Since $|D|\ge c_0U$, the area of the remaining disk forces $H^2\ge c_2 U$. In particular $H>0$. It tends to zero by $f\le h+e$. With $C$ bounding the Lipschitz norms of $f$ and $h$, the ball $|p|\le H/(3C)$ lies in $D$, because there $f(p)\ge 2H/3>h(p)$. A fixed positive angular fraction of that ball is in $\{2|y|>3|x|\}$. It follows that its intersection with $D$ has area $\gtrsim H^2\gtrsim U$, contradicting the first part of (3).

The surface companion's upper bound is $\Delta/U\le\rho+O(U^{1/2})$; if (1) failed, a sequence as just ruled out would exist. Hence there is a uniform positive gap for all sufficiently small $U$. Since $I(s)=O(s)$, taking nearly minimizing $P$ with $\Delta>s$ proves the assertion for $\liminf I(s)/s$.