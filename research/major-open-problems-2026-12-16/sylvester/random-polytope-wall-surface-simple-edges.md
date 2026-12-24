# Exact surface-loss rate when the edges are transversely simple

This upgrades the [three-dimensional variational argument](random-polytope-wall-surface-3d-rate.md) to a condition that allows nonsimple vertices in every dimension. Let $K\subset\mathbb R^d$, $d\ge3$, be a full-dimensional polytope, and assume each edge is contained in exactly $d-1$ facets. Let the positive bounded facet densities $g_H$ be continuous and concave on the individual facets, with no cross-facet compatibility required.

For each vertex define $\rho_v$ by the tangent-cone quotient (3) of the three-dimensional paper, now using $(d-1)$-dimensional base variables, with density $g_H(v)$ on each cone wall. As there, a test graph is a finite convex $f\ge h$ that equals the conical graph $h$ outside a bounded set. Let $\rho_*=\max_v\rho_v$.

**Theorem.** For the deterministic cost $I(s)$ and the two boundary sampling models of the [surface tail theorem](random-polytope-wall-surface-tails.md),
$$
        \lim_{s\downarrow0}\frac{I(s)}s=\rho_*^{-1},
 \qquad
        \lim_{n\to\infty}\frac{\log\mathbb P(\Delta_{d-1}(Q_n)>s)}{ns}
              =-\rho_*^{-1}
$$
if $s\to0$, $ns/(\log n)^{d-2}\to\infty$. The edge hypothesis is automatic in dimension three; it is weaker than simplicity of the polytope. The vertex quotients need not reduce to the flux constant at nonsimple vertices. The novel geometric input beyond the d3 blow-up is the following elongated-cap lemma.

## 1. Positive face efficiencies are controlled by vertex cones

For a proper positive-dimensional face $F$ of $K$ and $y\in F$ let $\rho_F(y)$ denote the flux ratio in (2) of the surface tail theorem, using only normals of facets containing $F$ and their densities evaluated at $y$. For any fixed nonnegative weights on these normals, the numerator is independent of $y$ and nonnegative. Its weighted denominator is concave, so is bounded below by the minimum at a vertex of $F$. Maximizing over the weights gives $\rho_F(y)\le\max_{v\in\operatorname{vert}F}\rho_F(v)$.

For any $v\in F$, we show $\rho_F(v)\le\rho_v$. The supporting normals of the $d-1$ facets at an edge span its $(d-1)$-dimensional normal space, and hence are independent by hypothesis. Every positive-dimensional face contains an edge, so its incident normals are a subset of such an independent family. They span its normal space, giving exactly $r=d-\dim F$ normals. The transverse cone at a relative interior point of $F$ in $S^\perp$, where $S=\operatorname{span}(F-v)$, is therefore a simplicial pointed cone $C_F$ of dimension $r$.

Let $C$ be the vertex tangent cone. Its face in $S$ is the cone over $F-v$; denote it by $G$. Choose a linear functional $\ell_0$ vanishing on $S$ and strictly positive on $C_F\setminus\{0\}$, and $\ell_1$ strictly positive on $C\setminus\{0\}$. In $C$ cut a bounded open cap
$$
                 \ell_0(x)+\epsilon\ell_1(x)<1.
$$
Write $x=u+z$ orthogonally with $u\in S$, $z\in S^\perp$, set $k=\dim F$, and rescale $\tilde u=\epsilon u$. The rescaled caps lie in a fixed bounded set: the projection $z$ satisfies the inequalities of $C_F$, so $\ell_0(z)\ge c|z|$, and $\epsilon\ell_1(x)\ge c\epsilon|x|$. In a wall containing $G$, the transformed wall area form is $\epsilon^{-k}\,d\tilde u\,dz$, with $z$ in the $(r-1)$-dimensional plane of a transverse wall. The other old inequalities are of the form $L(\tilde u)+\epsilon L'(z)\ge0$. At almost every pair $(\tilde u,z)$ their indicators tend to the constraints $\tilde u\in G$; walls containing $G$ give precisely the $C_F$ constraints on $z$. The cap test tends to $\ell_0(z)+\ell_1(\tilde u)<1$. Null boundary sets of these tests do not affect dominated convergence (including the zero-dimensional wall case, using counting measure on the point $z=0$).

Consequently for a wall $H$ containing $G$, if $b_H$ is the transverse wall area of its cap $\ell_0(z)<1$, then its original cut area satisfies
$$
                    \epsilon^k A_H(\epsilon)\ \longrightarrow\ c_* b_H
$$
with $c_*>0$ common to these walls. Indeed the integral in $\tilde u\in G$ gives a common multiple of $(1-\ell_0(z))_+^k$, and the radial distribution of $\ell_0(z)$ on each transverse wall has cumulative $b_H t^{r-1}$, or a point mass at zero if $r=1$. For any wall not containing $G$, its equation eliminates one tangent coordinate, leaving only $k-1$ directions of width $O(\epsilon^{-1})$ and bounded transverse width, so $A_H(\epsilon)=O(\epsilon^{-(k-1)})$.

The replacement top face has area $|\sum_H A_H(\epsilon)\nu_H|$ by the constant-vector flux identity. If $r\ge2$, the $b_H$ ratios can be chosen arbitrarily positive because in a simplicial transverse cone each $b_H$ is a fixed wedge factor times the product of the inverses of $\ell_0$ on all rays except the omitted one. Taking these ratios near an optimizer and letting $\epsilon\downarrow0$ yields $\rho_F(v)\le\rho_v$. For $r=1$ the flux ratio is zero and no cap calculation is needed. The vertex cone graph class contains these caps since each $\ell_\epsilon$ is strictly positive on the cone and has strictly positive value along the graph axis from §1 of the d3 paper. Thus all positive face flux ratios are bounded by $\rho_*$.

## 2. Upper field and blow-up

Fix any $\rho>\rho_*$. Construct the outer calibration field $z$ as in §2 of the d3 argument, using relaxed inequalities
$$
                   z(x)\cdot\nu_H\ge1-2\rho g_H(x)
$$
on the incident walls. Away from the vertices, at any fixed point $y$ in a positive face choose a vector in the unit ball feasible at $\rho_*$ by separation and §1. It is feasible at $\rho$ on a sufficiently small wall neighborhood by continuity and the strictly positive densities. Such a neighborhood is chosen to avoid the other walls. Compactness away from the vertices lets a finite smooth partition of unity combine these local choices. Near a vertex, each direction of its spherical link belongs to a positive-dimensional face of its tangent cone and hence of $K$; use the feasible vector for its incident walls at the vertex densities. The same strict slack gives feasibility uniformly in a sufficiently small radial neighborhood, by continuity on the finitely many walls. A finite angular partition of unity on the link and fixed-radius gluing to the away field give $|z|\le1$ and the derivative bound (6) of the d3 paper.

For any convex $P$ with small $U=\mu(\partial K\setminus P)$ put $b=U^{1/(d-1)}$. The deterministic estimates now give $d_H(K,P)\le Cb$ and missed volume $\le CbU$. Cut off the field on all balls of radius $Rb$ about vertices. The weighted divergence bound is still $O(U/R)$, using $\rho$ instead of $\rho_{\rm ed}$ in (8).

At each vertex, the $b$-rescaled convex graphs converge locally uniformly along subsequences with $h\le F\le h+C$, exactly as §3 of the d3 paper. The normalization of graph areas uses $b^{d-1}=U$. The density tends uniformly to the corresponding $g_H(v)$ in any fixed-radius scaled wall patch, so (10) and the old-mass Fatou lower bound (11) hold with these densities. They still imply finite total limiting cost at most one. For each vertex $F_\theta=\max(h,(1-\theta)F)$ has bounded loss, by the strict coercivity of $h$ obtained by an interior/dual graph axis. Its strict-loss sets are contained in the finite-area strict-loss set of $F$. Almost-everywhere gradient convergence and bounded slopes close the same variational inequality $J_v(F)\le\rho_v U_v(F)$. No slicing of higher-dimensional normal cones is needed beyond the elongated cap argument.

Combining outer and inner deficits, sending $R\to\infty$, and using $\rho_v\le\rho$, gives $\limsup_{U\to0}\Delta_{d-1}(P)/U\le\rho$. Then $\rho\downarrow\rho_*$ gives the upper efficiency bound. Conversely any bounded vertex graph deletion scales at rate $b^{d-1}$ in area, and its scaled old mass converges to the quotient denominator by the facet limits. It can therefore be realized at every sufficiently small threshold with efficiency approaching its vertex ratio; $\rho_*>0$ follows for instance from any strict vertex cut. This proves the deterministic cost limit. The probabilistic conclusion follows from the same exact finite-threshold mass asymptotic. $\square$

The face-concavity condition is used to bound the interior-of-face flux ratios by vertex values; arbitrary continuous density troughs along faces are not handled here. Positive-dimensional faces with nonsimple transverse cones in dimensions four and higher are also outside this argument.