# Exact surface-loss rate for all three-dimensional polytopes

Let $K\subset\mathbb R^3$ be any full-dimensional polytope. Sample on its boundary either $n$ iid points or Poisson size of mean $n$, with a positive constant density $g_H$ in surface measure on each wall $H$ (the constants may differ). Use $Q_n$, $U(P)=\mu(\partial K\setminus P)$ and $\Delta(P)=V_2(K)-V_2(P)$ as in the [surface tail theorem](random-polytope-wall-surface-tails.md). Here $P$ ranges over nonempty compact convex subsets of $K$. Write $I(s)=\inf_{\Delta(P)>s}U(P)$.

**Theorem.** The limit $s^{-1}I(s)$ exists and equals $\mathcal R^{-1}$, with $\mathcal R>0$ the maximum of the edge and vertex constants below. Consequently in both sampling models, for $s\to0$ and $ns/\log n\to\infty$,
$$
                \frac{\log\mathbb P(\Delta(Q_n)>s)}{ns}
                          \longrightarrow -\mathcal R^{-1}.
 \tag{1}
$$
The vertex constants are variational over bounded deletions from tangent cones. They need not equal the simpler flux bound: the [rectangular-bipyramid example](random-polytope-wall-surface-nonsimple-barrier.md) shows that the flux formula genuinely fails in general.

## 1. The local constants and lower constructions

For an edge $E$ let $H_1,H_2$ be its two incident walls with outward unit normals $\nu_1,\nu_2$, and write
$$
 \rho_E=\max_{\substack{a_i\ge0\\a_1+a_2=1}}
   \frac{a_1+a_2-|a_1\nu_1+a_2\nu_2|}
        {2(g_{H_1}a_1+g_{H_2}a_2)} .
 \tag{2}
$$
For a vertex $v$ let $C$ be its translated tangent cone. Choose a unit vector $e$ in the interiors of both $C$ and its positive dual $C^*=\{\ell:\ell\cdot x\ge0\ (x\in C)\}$. Such a vector exists: the closest point of the convex hull of the unit extreme rays to zero is nonzero and has strictly positive dot product with every ray by projection optimality; it lies in $C$ and can be perturbed into its interior. In orthogonal coordinates $p+te$, $p\in e^\perp$, write
$$
 C=\{p+te:t\ge h(p)\}.
$$
The convex piecewise linear $h$ is positively homogeneous, Lipschitz, and $h(p)\ge c|p|$, by the strict positivity of $e$ on cone rays. Define $w_f(p)=\sqrt{1+|\nabla f(p)|^2}$. For a convex finite function $f\ge h$ that equals $h$ off a bounded set, let $D=\{f>h\}$ and set
$$
 U_v(f)=\int_D g(p)w_h(p)\,dp,\qquad
 J_v(f)=\tfrac12\int_D [w_h(p)-w_f(p)]\,dp.
 \tag{3}
$$
Here $g(p)$ is the constant density of the cone wall containing $p+h(p)e$, disregarding their null intersection sets. Define $\rho_v=\sup_{U_v(f)>0} J_v(f)/U_v(f)$, and
$$
                 \mathcal R=\max\big(\max_E\rho_E,\max_v\rho_v\big).
 \tag{4}
$$
The functions in (3) describe convex upper parts of the cone, and all their old and new graph-area changes occur in a bounded window. Thus the quotient is geometric and does not depend on the choice of axis. It is finite, bounded by $1/(2\min_H g_H)$.

To realize a vertex quotient, intersect $K$ with the translated and dilated upper graph $v+t\{p+ue:u\ge f(p)\}$, with $t>0$ tending to zero. Since $K\subset v+C$, the loss is contained in the bounded dilated deletion from the cone. For small $t$ the whole deletion neighborhood is exactly conical in $K$, so the changes are $t^2 U_v(f),t^2J_v(f)$, and densities are constant there. This also proves $J_v(f)\ge0$ by surface monotonicity.

To realize (2), cut narrowly along an edge using a direction supported exactly at $E$, with its transverse inward linear functional strictly positive on the two rays of the cross-sectional wedge. In each incident wall use the unit direction perpendicular to $E$ toward the wall interior. Write $\alpha_i>0$ for the functional on that ray. At small cap depth $t$, the missing area on wall $i$ is $t|E|/\alpha_i+o(t)$: in that wall, the length of the section parallel to $E$ at transverse distance $r$ tends to $|E|$ as $r\downarrow0$, and one integrates to $r=t/\alpha_i$. The two $\alpha_i$ can be chosen independently since the rays are linearly independent, so every positive pair of leading area ratios is possible. The old losses on all other walls are $O(t^2)$: such a wall has at most one vertex on $E$, and the cap's strict positive gap at all its other vertices bounds the cut by a dilation of size $O(t)$ about that vertex (or gives no cut if there is none). The replacement face area is the norm of the sum of the old area-normal vectors by the constant-vector flux identity on the cap. This attains each strictly positive pair in (2) as a limit, with zero weights approached by approximation. An edge gives a positive ratio since its two unit normals are distinct. These constructions, choosing $t$ so that $\Delta$ is just above a given $s$, show
$$
                 \limsup_{s\downarrow0} I(s)/s\le\mathcal R^{-1}.
 \tag{5}
$$
For the edge construction, if $\Delta(t)=c t+o(t)$ with $c>0$, take $t=(1+\delta)s/c$ and let $\delta\downarrow0$; for a vertex one uses the exact $t^2$ scaling.

## 2. A flux bound away from vertex-scale windows

Put $\rho_{\rm ed}=\max_E\rho_E$. There exists a field $z$ on $K$ away from its vertices such that $|z|\le1$, $z(x)\cdot\nu_H\ge1-2\rho_{\rm ed}g_H$ at points of any wall away from vertices, and
$$
                   |\nabla z(x)|\le C/\operatorname{dist}(x,\operatorname{vert}K).
 \tag{6}
$$
Here is a construction. For one or two walls incident to a nonvertex point, feasible vectors in the unit ball follow by finite-dimensional separation, exactly as (5) in the surface companion, using (2) for the two-wall case. A wall by itself needs only its outward normal; in the interior there are no constraints. A neighborhood of the point can be chosen to avoid walls not incident to it, and finite partitions of unity give a smooth field in compact regions away from vertices. Near a vertex use a fixed conical neighborhood. On its compact spherical link, every direction lies in at most two incident walls: the extreme rays correspond to edges of the three-dimensional polytope. Choose a finite angular cover whose elements each meet only the walls through their center and the corresponding feasible vectors. A smooth angular partition of unity gives a field of norm at most one and with the required wall constraints. Pulling it back by $(x-v)/|x-v|$ costs derivative $C/|x-v|$. Patch near and away fields by fixed smooth radial cutoffs; the norm and wall constraints are convex conditions. This proves (6).

Write $A=\partial K\setminus P$ and $B=\partial P\setminus\partial K$ for a full-dimensional $P$ close to $K$. Set $U=U(P)$ and $b=\sqrt U$. The deterministic estimates in §3 of the surface tail theorem give
$$
               d_H(K,P)\le C b,\qquad
               \operatorname{Vol}_3(K\setminus P)\le C b U.
 \tag{7}
$$
Fix $R\ge1$ and a smooth radial cutoff $\psi$ of radius two, equal to one up to radius one and valued in $[0,1]$. Put
$$
 \psi_v(x)=\psi(|x-v|/(Rb)),\qquad \chi(x)=1-\sum_v\psi_v(x).
$$
For $U$ small at fixed $R$, the supports of the vertex cutoffs are disjoint. The field $\chi z$, extended by zero inside the radius-$Rb$ vertex balls, has divergence bounded by $C/(Rb)$. Cancel the shared boundary contribution in the divergence theorem on $K$ and $P$, and apply the wall constraints to obtain
$$
 \tfrac12\Big(\int_A\chi\,dS-\int_B\chi\,dS\Big)
      \le \rho_{\rm ed}\int_A\chi\,d\mu+ C U/R.
 \tag{8}
$$

## 3. Blow-ups at vertices and closure of the variational class

Take any sequence $P_j$ with $U_j=U(P_j)\to0$ positive, and write $b_j=\sqrt{U_j}$. It is enough to bound its limsup efficiency, so take a subsequence realizing it. In the axis coordinates of §1 at a vertex, the nearer boundary of $P_j$ is a convex graph $f_j(p)$ over a fixed small disk, with
$$
                    h(p)\le f_j(p)\le h(p)+C b_j .
 \tag{9}
$$
To justify the chart, $P_j$ contains fixed interior slabs at a positive distance up the vertex axis for a small transverse disk, by (7) and the homothetic inclusion from the support-function argument of the surface companion. Thus the lower endpoints of its vertical intervals form the only boundary near the vertex in that disk. The included homothetic copy $(1-\epsilon)K+\epsilon o$ with $\epsilon=O(b_j)$ and fixed $o\in\operatorname{int}K$ has lower graph there equal to a vertical shift of $h$ with a transverse shift $O(b_j)$, by the homogeneity of $h$ and the exact conical chart. This proves (9). The functions $f_j$ have a uniform Lipschitz bound in a yet smaller fixed disk, by boundedness and convexity on the larger one.

Define $F_j(p)=f_j(b_j p)/b_j$ on the expanding disks. Passing to further subsequences simultaneously for the finitely many vertices gives local uniform convergence to a Lipschitz convex $F$ with $h\le F\le h+C$. At almost every $p$, $\nabla F_j(p)\to\nabla F(p)$: bound directional derivatives of convex functions between their two secant slopes at fixed nearby points and then let the increments decrease at differentiability points. All functions are locally Lipschitz; one excludes the null nondifferentiability sets of the countable family. On $\{F=h\}$ their limiting area integrands coincide almost everywhere, because where $F,h$ are differentiable their gradient difference vanishes at a minimum of the nonnegative function $F-h$.

At fixed $R$, the vertex-local part of $\Delta(P_j)/U_j$ converges to
$$
 J_{v,R}(F)
  =\tfrac12\int_{\{F>h\}}\!
     [\psi(|p+h(p)e|/R)w_h(p)-\psi(|p+F(p)e|/R)w_F(p)]\,dp .
 \tag{10}
$$
Indeed, the pre-limit graph formula has the same integral with $F_j$ and set $\{F_j>h\}$, by $U_j=b_j^2$. The support in $p$ is bounded at fixed $R$. On the equality set $F=h$ the bracket converges to zero almost everywhere regardless of whether the indicators oscillate, and elsewhere it converges by the local graph and gradient limits. Bounded convergence proves (10). The normalized old mass under the same cutoff has lower limit at least
$$
 U_{v,R}(F)
  =\int_{\{F>h\}}\psi(|p+h(p)e|/R)g(p)w_h(p)\,dp
 \tag{11}
$$
by Fatou. The sum of the cut-off pre-limit masses is at most one. Taking $R\to\infty$ shows that the uncut masses $U_v(F)$ in (3) are finite with $\sum_v U_v(F)\le1$. All uncut area-integral differences are absolutely integrable since the graphs are uniformly Lipschitz and the old costs dominate the planar areas of their strict-loss sets. Thus (10) converges to $J_v(F)$ by domination.

The variational bound still applies even though $F=h$ may fail on an unbounded set. Namely, set $F_\theta=\max(h,(1-\theta)F)$ with $0<\theta<1$. Since $0\le h\le F\le h+C$ and $h(p)\ge c|p|$, $F_\theta$ equals $h$ outside a ball. Its strict-loss set is contained in $\{F>h\}$. As $\theta\downarrow0$, local uniform convex convergence, convergence of gradients almost everywhere along a sequence, and this finite-area domination imply $U_v(F_\theta)\to U_v(F)$ and $J_v(F_\theta)\to J_v(F)$. Therefore $J_v(F)\le\rho_v U_v(F)$.

## 4. Combine bounds

Use (8) and the decomposition into the vertex cutoff terms and their complement. Since the latter's old mass is $U_j$ minus the sum of the cut-off masses,
$$
 \limsup_j\frac{\Delta(P_j)}{U_j}
     \le \rho_{\rm ed}
       +\sum_v \big[J_{v,R}(F)-\rho_{\rm ed}U_{v,R}(F)\big]+C/R .
$$
Let $R\to\infty$ and use $J_v(F)\le\rho_v U_v(F)$, $\sum_v U_v(F)\le1$. The upper bound is at most $\mathcal R$. This rules out any sequence with larger limiting efficiency. In particular, near minimizers of $I(s)=O(s)$ satisfy $s<\Delta(P)\le(\mathcal R+o(1))U(P)$, proving the reverse to (5). The finite-threshold asymptotic (1a) of the surface tail theorem then gives (1). $\square$

The restriction to dimension three is used in the two-wall angular calibration (6). In higher dimensions, positive-dimensional faces can also have nonsimple transverse cones. We do not obtain their sharp rates from this argument.