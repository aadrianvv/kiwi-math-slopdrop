# Exact surface-loss rate in dimension three with arbitrary continuous facet densities

Let $K$ be a full-dimensional convex polytope in $\mathbb R^3$. Give each wall a continuous positive density $g_H$ in surface measure, possibly different across walls, for a probability $\mu$ on $\partial K$. Use the fixed-size or Poisson boundary sampling model, the surface deficit $\Delta(P)=V_2(K)-V_2(P)$, wall cost $U(P)=\mu(\partial K\setminus P)$ and deterministic cost $I(s)=\inf_{\Delta(P)>s}U(P)$ of the [surface tail theorem](random-polytope-wall-surface-tails.md). No concavity of the densities and no simplicity of the polytope is assumed.

**Theorem.** For the vertex and edge profile constants below, let
$$
                  \rho_*=\max(\max_v\rho_v,\max_E\rho_E^{\rm prof}).
$$
Then $\rho_*>0$ and $I(s)/s\to\rho_*^{-1}$ as $s\downarrow0$. Consequently in either sampling model,
$$
            \log\mathbb P(\Delta(Q_n)>s)\sim -n s/\rho_*
        \quad\text{if }s\to0,\quad ns/\log n\to\infty .
$$
The edge test is longitudinal, so it accounts for density variation over the entire edge instead of substituting an unattainable local optimum at an interior density trough. The vertex test still cannot in general be reduced to the flux constant or to one cap, as shown by the [nonsimple example](random-polytope-wall-surface-nonsimple-barrier.md).

## 1. Variational constants and their realization

At a vertex $v$, use the tangent-cone graph quotient (3) of the [constant-density d3 result](random-polytope-wall-surface-3d-rate.md), with density $g_H(v)$ on each cone wall, and call its supremum $\rho_v$. Thus the tests are finite convex graphs $f\ge h$ equal to the conical graph $h$ outside a bounded set. Every such deletion can be translated and dilated into $K$ about $v$. Its area deficit scales exactly quadratically and its scaled wall cost tends to the quotient denominator by the facet limits. It can therefore be realized at all sufficiently small thresholds with efficiency approaching its vertex ratio.

For an edge $E$, use axial coordinate $u\in[0,L]$ and orthogonal coordinates $(v,t)$ in its transverse plane, with $t$ along a unit vector in the interiors of both its tangent wedge and its positive dual. The transverse wedge is $t\ge h(v)$ with $h(v)=b_+v$ for $v\ge0$, $h(v)=-b_-v$ for $v\le0$, and $b_\pm>0$. Write $\lambda_\pm(u)=g_{H_\pm}(u)$ on the edge at the corresponding walls. An edge test is
$$
 F(u,y)=\max\{h(y), a_i u+c_i+\beta_i y:\ i=1,\ldots,J\},
       \qquad -b_-<\beta_i<b_+ .
 \tag{1}
$$
With $D=\{(u,y):0<u<L,\ F(u,y)>h(y)\}$ put
$$
 \begin{split}
 U_E(F)&=\int_D\lambda_{\operatorname{sgn}y}(u)\sqrt{1+|h'(y)|^2}\,du\,dy,\\
 J_E(F)&=\tfrac12\int_D
       [\sqrt{1+|h'(y)|^2}-\sqrt{1+|\partial_yF(u,y)|^2}]\,du\,dy .
 \end{split}
 \tag{2}
$$
Let $\rho_E^{\rm prof}$ be the supremum of $J_E(F)/U_E(F)$ over positive denominators. These constants are geometric: the transverse terms are exactly the old and new graph lengths in each slice, and the factor $du$ is arclength along the edge. All constants are bounded by $1/(2\inf g_H)$.

To realize an edge test, intersect $K$ with the closed half-spaces
$t\ge \beta_i v+\xi(a_i u+c_i)$, $\xi\downarrow0$. The functional $t-\beta_i v$ is strictly positive on nonzero rays of the transverse wedge, so all losses lie in the tube $|(v,t)|\le C\xi$ around the edge's affine line. Their $u$-coordinates lie in $[-C\xi,L+C\xi]$: for a wall through either endpoint but not containing $E$, its inequality bounds the relevant axial overrun by $C|(v,t)|$. Away from endpoints $K$ is exactly the product wedge in a sufficiently small tube. After $v=\xi y$, the projected graph formula gives (2) as the limit of old mass and half the surface-area difference divided by $\xi$; the longitudinal slope is $\xi\,\partial_uF$ and tends to zero. The same holds for the whole tube. Indeed, restrictions from nonincident walls near the endpoints give old areas $O(\xi^2)$ (eliminate one axial coordinate), and a tangential strip of length $\delta$ from the endpoints contributes $O(\xi\delta+\xi^2)$ to the old and new areas of the incident graph pieces. For new pieces this follows directly by projecting each of the finitely many cutting planes, whose graph slopes are uniformly bounded. Send $\delta\downarrow0$. Thus $U=\xi U_E(F)+o(\xi)$, $\Delta=\xi J_E(F)+o(\xi)$. Every positive efficiency is realized at all sufficiently small thresholds by the appropriate scaling. Any ordinary transverse wedge cut supported near a complete edge gives a positive efficiency, or use a vertex cut, so $\rho_*>0$. These constructions give $\limsup I(s)/s\le\rho_*^{-1}$.

## 2. Scales and graph limits

It suffices for the converse to bound the limiting efficiency of any sequence of convex $P_j$ with $U_j=U(P_j)\to0$ positive. Pass to a subsequence realizing its limsup. The deterministic estimates in §3 of the surface tail theorem give
$$
 d_H(K,P_j)\le C\sqrt{U_j},\qquad \operatorname{Vol}_3(K\setminus P_j)\le C U_j^{3/2}.
 \tag{3}
$$
At each vertex use the graph blow-up of §§2–3 of the constant-density d3 result with scale $\sqrt{U_j}$ in all coordinates. On each fixed scaled window, local uniform convergence of the convex graphs and almost-everywhere gradient convergence give a limiting cutoff deficit and a Fatou lower bound on old cost, with densities frozen at $g_H(v)$. The limiting graph $f_v$ satisfies $h_v\le f_v\le h_v+C$. Its uncut ratio is at most $\rho_v$ whenever its old cost is finite: the compactification $\max(h_v,(1-\theta)f_v)$ has bounded deletion and converges by dominated convergence on the finite-area strict-loss set. These are precisely the vertex arguments of the constant-density result; continuity of $g_H$ in the fixed windows suffices.

At an edge, take any compact axial subinterval $[\delta,L-\delta]$. Over a fixed transverse disk on this subinterval (or a slightly larger one) the closer boundary of $P_j$ is a convex graph $f_j(u,v)$ of depth $t$, and $h(v)\le f_j(u,v)\le h(v)+C_\delta\sqrt{U_j}$. To see this, the product wedge chart contains fixed interior slabs at positive transverse depth, and the homothetic inner copy of $K$ from (3) provides a closer upper graph within $O(\sqrt{U_j})$ by homogeneity and Lipschitz continuity of $h$. Restricting to smaller fixed charts gives uniformly bounded transverse Lipschitz constants. At $v=0$ put $H_j(u)=f_j(u,0)$, a nonnegative convex function. For each $u$ the strict old-loss set contains an interval about $v=0$ of length at least $c_\delta H_j(u)$, by the Lipschitz bounds for $f_j$ and $h$. Hence $\int_{\delta/2}^{L-\delta/2} H_j(u)\,du\le C_\delta U_j$. On $[\delta,L-\delta]$, the midpoint inequality on a fixed-radius subinterval implies $H_j(u)\le C_\delta U_j$. In particular the transverse scale here is $U_j$, not $\sqrt{U_j}$. Convex interpolation on each half-line from $v=0$ to a fixed small transverse coordinate in the larger chart gives the useful uniform bound
$$
               0\le f_j(u,v)-h(v)
                    \le C_\delta U_j+C_\delta\sqrt{U_j}|v| .
 \tag{4}
$$
Indeed $h$ is linear on each half-line and the larger-chart estimate at its fixed endpoint contributes the second term.

Define $F_j(u,y)=f_j(u,U_j y)/U_j$ on expanding transverse windows. By (4) they converge locally uniformly along further subsequences to a finite convex $F$ on $(0,L)\times\mathbb R$, with $h(y)\le F(u,y)\le h(y)+C_\delta$ whenever $\delta\le u\le L-\delta$. This uses compactness of locally bounded convex functions. The graph replacements have area weight $\sqrt{1+|\partial_yF_j|^2+U_j^2|\partial_uF_j|^2}$ in scaled coordinates. By local uniform convex convergence, the gradients converge almost everywhere, and are uniformly bounded on smaller compacts. Thus the limit weight is as in (2). The densities along each wall converge uniformly on compact windows to $\lambda_\pm(u)$. On $\{F=h\}$ the old and new integrands coincide almost everywhere in the limit, because gradients coincide at differentiability points of both functions on the equality set. Therefore fixed-window cutoff deficits converge even where loss indicators oscillate, and the old mass has the Fatou lower bound.

For such a limiting $F$ with finite old cost (deduced jointly below), $J_E(F)\le\rho_E^{\rm prof} U_E(F)$. Indeed approximate $F$ on the open strip by a supremum of its supporting affine planes at countably many dense points, together with $h$. The $y$-slopes lie in $[-b_-,b_+]$ by $F(u,y)\le h(y)+C_\delta$ for fixed $u$. A finite maximum with each of its additional affine planes multiplied by $1-\eta$ is a test (1) with strict slopes, and lies between $h$ and $F$ since $F\ge0$. Let the plane list grow and $\eta\downarrow0$. Pointwise convex convergence is locally uniform; the gradients converge almost everywhere along a sequence. Strict-loss sets remain within the finite-area strict-loss set of $F$, and all transverse slopes stay bounded. Thus dominated convergence gives the required bound from (2).

## 3. Outer flux error and simultaneous exhaustion

Fix a small $\delta>0$ and a relaxed rate $\rho>\rho_*$. Near vertices choose the angular field of the [transversely simple edges argument](random-polytope-wall-surface-simple-edges.md), using the vertex densities and the strict relaxation margin. Indeed every incident positive-dimensional stratum there is an edge or wall, and its flux ratio at the vertex densities is at most $\rho_v$ by the elongated-cap lemma. Continuity then ensures the wall inequalities at $\rho$ in a fixed small vertex neighborhood, chosen to include all edge endpoint charts up to axial distance $4\delta$. This field has derivative $O(1/\operatorname{dist}(x,\operatorname{vert}K))$. Along each compact middle edge chart, use an angular field on the transverse wedge, of norm at most one, equal to $\nu_{H_i}$ near each corresponding wall ray and with derivative $O(1/|z|)$ in the transverse distance $|z|=|(v,t)|$. A smooth angular interpolation on the wedge interval does this and meets every wall inequality there. Away from the vertices and edges choose one-wall fields via a finite partition of unity. Glue these fields by fixed smooth cutoffs; choose the angular middle-edge pieces supported only on axial coordinates $3\delta<u<L-3\delta$. They can patch to the vertex pieces in the axial collars $3\delta<u<4\delta$ and their reflected counterparts, and to one-wall charts off the transverse tubes. All constraints are stable under convex combinations. The only possible derivative singularities are the specified vertex and middle-edge ones. This constructs a field $z$ with $|z|\le1$ and $z\cdot\nu_H\ge1-2\rho g_H$ on the walls where needed.

For fixed large $R_1,R_2$ use vertex cutoffs $\psi_v$ equal to one up to $R_1\sqrt{U_j}$ and zero beyond twice that, and edge cutoffs
$$
 \psi_E(u,z)=\omega_\delta(u)\psi(|z|/(R_2U_j))
$$
where $\psi$ is the same radial profile, and $\omega_\delta$ is one on $[2\delta,L-2\delta]$ and supported in $[\delta,L-\delta]$. For fixed parameters their supports are disjoint for large $j$. Put $\chi_j=1-\sum_v\psi_v-\sum_E\psi_E$. The field $\chi_j z$ vanishes near the singular strata on their active support (notably $\omega_\delta=1$ throughout the angular middle-edge pieces). The divergence theorem gives the weighted outer deficit bound
$$
 \tfrac12\Big(\int_{A_j}\chi_j\,dS-\int_{B_j}\chi_j\,dS\Big)
 \le \rho\int_{A_j}\chi_j\,d\mu+O(U_j/R_1)+O_\delta(U_j/R_2)+o_\delta(U_j),
 \tag{5}
$$
where $A_j$ and $B_j$ are the missing old and replacement boundaries. To verify the error, bounded spatial derivatives cost $O_\delta(U_j^{3/2})$ by (3), and the vertex derivative/cutoff costs $O(U_j/R_1)$. The remaining transverse derivatives (including the edge cutoff) are bounded by $C_\delta/|z|$ where $|z|\gtrsim R_2 U_j$, and zero or uniformly bounded outside the product charts. In each such chart, the only missing volume near the middle edge is between the old and new lower graphs. Bound the derivative there by $C_\delta/(\max(R_2 U_j,|v|))$, and integrate in $t$ over the graph gap. By (4) the resulting bound per projected missing $(u,v)$ is at most $C_\delta/R_2+C_\delta\sqrt{U_j}$. The projected missing area is at most $C U_j$, by positive densities and the fixed graph area factors of the old walls. This proves (5). In the short endpoint transition charts the bounded derivative terms or the already accounted vertex piece apply, and derivatives of $\omega_\delta$ are $O_\delta(1)$.

Take subsequences locally simultaneously at all vertices and all open edges. For fixed cutoffs, normalized inner deficits converge to the corresponding graph integrals. The normalized cutoff old costs have liminf at least the graph cutoff costs. Disjointness gives their total at most one. Let $R_1,R_2\to\infty$ at fixed $\delta$, then $\delta\downarrow0$; Fatou and domination by the resulting total finite old cost give the full graph costs and ratios, with total old cost still at most one. Indeed for any fixed finite cutoff the actual old mass sums to at most $U_j$, and the limit cutoffs exhaust the vertex and edge strict-loss sets. At a fixed $\delta$ only the compact portion of an edge profile is involved, and as $\delta\downarrow0$ these portions exhaust $(0,L)$; finite total mass makes the discarded contributions vanish. Combining (5) with the inner deficit limits yields
$$
 \limsup_j\frac{\Delta(P_j)}{U_j}
   \le \rho+\sum_v[J_v(f_v)-\rho U_v(f_v)]
               +\sum_E[J_E(F_E)-\rho U_E(F_E)]\le\rho .
$$
The two variational bounds in §2 give the last inequality. Now let $\rho\downarrow\rho_*$. This proves the reverse deterministic cost bound for near minimizers, and the probabilistic result follows from (1a) of the surface tail theorem. $\square$

The argument uses the one-dimensional edge stratum and the two-wall transverse wedge in three dimensions. In particular it replaces neither the higher-dimensional transverse-simple result nor the nonsimple-positive-stratum problem.