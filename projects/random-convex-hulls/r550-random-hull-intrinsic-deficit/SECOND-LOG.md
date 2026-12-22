# Exact fast intrinsic-volume deficit of index two in every dimension

For index two we can attain the full logarithmic lower bound in every dimension, without an input on sphere packing. The idea is to use arbitrarily thin strips of **small supporting balls** to separate the tangent planes in a Whitney subdivision. The strips are refined recursively. At a projected edge at least one endpoint retains a genuine tangent ball. Its radius is proportional to the parent radius, not to the local angular mesh size.

## 1. Result

Let $d\ge3$, $j=2$, and use the models and relative deficits $D_j(K,n)$ of [FULL-LOG, §1](FULL-LOG.md): every fixed positive moment order $p$ for the hull of $n$ iid samples or a Poisson process of mean size $n$, with sampling law $b$-comparable to uniform on $K$, and the deterministic relative deficit of the floating body at uniform relative mass $1/n$.

**Theorem.** For a single fixed convex body $B\subset K\subset 2B$ in dimension $d$, simultaneously for those models,
$$
                         D_2(K,n)\asymp_{d,b,p} n^{-2/d}\log n .
$$
Consequently the infimum over that sandwich has the same order. For every fixed sandwich the corresponding lower bound is uniform, with constants allowed to depend on the sandwich. No assertion on the leading constant or on unrestricted eccentricity is intended.

The lower bound is [FULL-LOG, (1)](FULL-LOG.md). We construct the fixed example for the upper bound. In three dimensions the [Apollonian construction](APOLLONIAN-SURFACE.md) is an alternative. We build on the normal-space Whitney method and retained-ball integration of [FAST](FAST.md).

Write $S=S^{d-1}$ with chordal metric, $q=d-1$, $\beta=2/d$, $\gamma=1-\beta$, and for any nonempty open $U\subset S$ put
$$
         \delta_U(u)=\min(1,\operatorname{dist}(u,S\setminus U)),\qquad
         I(U)=\int_U\delta_U(u)^{-\beta}\,du .
$$
Take $\delta_S=1$. All constants in the estimates below can depend on $d$, but are independent of the generation and angular scale.

## 2. One replacement

At the beginning of a generation we have a support function on $S$ and disjoint open sets $U$, on each of which it agrees with the support of a ball of center $b_0$ and radius $\rho>0$, namely $b_0\cdot u+\rho$. Initially the support is one everywhere, $U=S$ and $\rho=1$. A region need not be connected. In describing the replacement in $U$, first subtract $b_0\cdot u$ and divide by $\rho$, so that the parent support is one there. All functions on $S$ are extended positively homogeneously to $\mathbb R^d$.

Fix $\eta=10^{-4}$ and write $\delta=\delta_U$. Use a maximal disjoint collection of open spherical balls of radii
$$
                         L_s=\eta\delta(s)
$$
centered at points $s\in U$; let $\mathcal D$ be the center set. It is countable, locally finite on $U$, and for every $u\in U$ some $s$ satisfies $|u-s|\le3\eta\delta(u)$ by maximality and the Lipschitz bound on $\delta$. Also
$$
               \sum_{s\in\mathcal D}L_s^{q-\beta}\le C I(U)
 \tag{1}
$$
by integration on the disjoint balls. Use the planes $p_s(u)=s\cdot u$. For every distinct pair $s,t$ with $\Delta=|s-t|\le 10\max(L_s,L_t)$ put
$$
       c=\frac{s+t}{|s+t|},\qquad a=\frac{|s+t|}2=\sqrt{1-\Delta^2/4}.
$$
Include the ball support
$$
          g_{st}(u)=\epsilon+
                       \big(a-\epsilon(1-\Delta^2)\big)c\cdot u ,
 \tag{2}
$$
where $0<\epsilon\le 10^{-3}$ will be chosen small depending only on $d$. Remove duplicate functions. The new local support $F$ is the supremum of the planes and these balls, together with the planes $v\cdot u$ for $v\in S\setminus U$. This is a convex homogeneous function as a supremum of supports. On $S$ the identities
$$
 \begin{aligned}
 g_{st}(u)-\tfrac12(p_s(u)+p_t(u))
         &=\epsilon[1-(1-\Delta^2)c\cdot u]\ \ge\epsilon\Delta^2,\\
 1-g_{st}(u)&=1-a-\epsilon\Delta^2+
              (a-\epsilon(1-\Delta^2))(1-c\cdot u)
                  \ \ge\ \tfrac1{10}(\Delta^2+|u-c|^2)
 \end{aligned} \tag{3}
$$
show the separation and the containment in the parent ball. The nearest-plane estimate gives
$$
                   0\le1-F(u)\le5\eta^2\delta(u)^2
                                  \qquad(u\in U).
 \tag{4}
$$
Outside $U$ equality $F=1$ holds; there the extension is differentiable away from zero, with the same derivative as the Euclidean norm, by (4).

### 2.1. Local finiteness and ties

Throughout $U$ the extra planes from $S\setminus U$ are strictly below the maximum, since their deficit is at least $\delta(u)^2/2$. Every active center $s$ of a plane satisfies $|s-u|\le3\eta\delta(u)$ by comparison with the nearest plane. Two active planes would have centers so close that (2) was inserted for them, contradicting (3). Thus **at most one active plane** occurs. An active ball has
$$
          \Delta,\ |u-c|\le 8\eta\delta(u)
$$
by (3)–(4); its two centers are within $16\eta\delta(u)$ of $u$. By packing, all active functions on $|u-s|\le10 L_s$ for a fixed $s\in\mathcal D$ therefore come from a list of at most $C_d$ functions: the relevant centers are within $40L_s$ of $s$ and have $L_t$ comparable with $L_s$. These balls stay inside $U$. These bounds also show that the supremum is locally a finite maximum: a sequence of nearly maximizing functions satisfies the same center bounds with a slight constant enlargement. The smaller charts $|u-s|\le4L_s$ cover $U$.

On a small chart, for any active ball, $\Delta\asymp L_s$ by disjointness of the net balls and the bounds just proved. Comparing (2) with the larger of its two defining planes gives
$$
           \left|\frac{s'-t'}{|s'-t'|}\cdot u\right|
                         \le C\epsilon L_s
 \tag{5}
$$
for the centers $s',t'$ of that pair: use the first line of (3) and $1-c\cdot u=|u-c|^2/2=O(L_s^2)$. Thus the ball regions are confined to thin strips.

A child region is the open set in $U$ on which a particular ball is the **unique** maximizer. These are disjoint; on each, undoing the normalization, the new support is that of a ball of radius $\epsilon\rho$. Only these child regions are refined in the next generation. On the tie set in $U$, at least one ball is active. This set is locally contained in the equality loci of pairs of distinct functions on the finite lists, hence in a finite union of affine hyperplane sections of $S$. At every tie on a small chart the active support points have mutual distances $O(\rho L_s)$ in original coordinates. Indeed each active plane has point $s'$ at distance $O(L_s)$ from $u$ in normalized coordinates. For a ball its point is $(a-\epsilon(1-\Delta^2))c+\epsilon u$, also within $O(L_s)$ of $u$ by (3)–(4).

### 2.2. Contraction of the costs

We claim that for the child regions $V$ of $U$,
$$
                         \sum_V I(V)\le C_d\epsilon^\gamma I(U).
 \tag{6}
$$
In a small chart about $s$ their total area is at most $C\epsilon L_s^q$ by (5) and the bounded list. For $0<h\le L_s$ the part within distance $h$ of the complement of its own child region has area at most $C h L_s^{q-1}$. Indeed a nearby boundary of a child must give a pair equality on the larger chart: one may travel on a short geodesic to the nearest complement point. The relevant portion of each equality sphere has an $h$-neighborhood of area at most $C h L_s^{q-1}$ in the chart. To see the bound uniformly even for small spheres, intersect the affine hyperplane with $S$. A sphere of dimension $q-1$ and radius at most a constant times $h$ costs one bounded multiple of a radius-$h$ ball. Otherwise its part in a ball of radius $O(L_s)$ has an $h$-net of size $O((L_s/h)^{q-1})$, by the usual area comparison for a sphere (a cap of chordal radius smaller than its radius has area comparable to that chordal radius to power $q-1$; otherwise use the whole sphere). Degenerate singleton sections cost no more.

For $\delta_V\ge\epsilon L_s$ use the area bound, and below that threshold decompose dyadically using the boundary-neighborhood estimate. Since $\beta<1$, the total integral on the small chart is at most $C\epsilon^{1-\beta}L_s^{q-\beta}$. Sum (1) to prove (6). Fix $\epsilon$ small enough to make this contraction factor at most $1/2$.

## 3. Gluing, convergence and retained contacts

On each $U$ of the current generation replace its former ball support by $b_0\cdot u+\rho F(u)$, leaving the support unchanged elsewhere. This piecewise prescription, rather than adding the generators as unrestricted competitors on other regions, is intentional.

Each resulting function is a support function. For the first generation this follows from the definition of $F$. More generally, restrict the homogeneous function to an affine line not containing zero. The open regions to be modified cut out disjoint intervals. On each such interval the replacement is convex and agrees at the finite endpoints with the old function, with one-sided derivatives from the interval unchanged: the old support on the interval is a ball support, and (4) gives the same first-order behavior there. Thus replacing any finite number of intervals preserves convexity on the line, by the one-sided derivative criterion. Take pointwise limits over the intervals. On lines through zero convexity follows from homogeneity and positivity, since the total loss on the sphere over all generations is at most $5\eta^2/(1-\epsilon)$ by (4). This proves convexity, hence the support assertion by the support representation of finite sublinear functions.

Write $h_n$ for the support after $n$ generations in this construction only, and $h_\infty$ for the uniform limit. Supports decrease and the limiting body $K_*$ satisfies
$$
                   \tfrac12 B\subset K_*\subset B .
$$
For clarity, in a region $U$ with parent support $h_U(u)=b_0\cdot u+\rho$ put $c_*=5\eta^2/(1-\epsilon)$. The following estimates hold:
$$
 \begin{array}{ll}
 h_\infty(x)\ge h_U(x)-c_*\rho\delta_U(x)^2
                        &(x\in U),\\[2mm]
 h_\infty(x)\ge h_U(x)-c_*\rho |x-w|^2
                        &(x\notin U,\ w\in\overline U).
 \end{array} \tag{7}
$$
Here and below the variables in these estimates are unit directions. The first follows by summing (4), since all later regions through $x$ are nested in $U$ and their radii decrease geometrically. The second holds vacuously at the root. To verify it inductively let $V$ be a child, with ball support $g$ of radius $\rho'=\epsilon\rho$, and $w\in\overline V$. If $x\in U\setminus V$, immediately after replacement the support at $x$ is at least $g(x)$. Future losses occur only if $x$ lies in some other child $V'$, and by the first line are at most $c_*\rho'\delta_{V'}(x)^2\le c_*\rho' |x-w|^2$.

If $x\notin U$, observe first that at any point $w\in U$ where this child ball is active, including a tie, we have
$$
                         |w-c|\le 16\Delta .
$$
Indeed $|w-c|\le 8\eta\delta(w)$ above, and $\Delta$ is at least the larger of the two center radii, each at least $(1-16\eta)\eta\delta(w)$. This also holds in the closure. Thus (3) gives, on the whole sphere,
$$
             h_U(x)-g(x)
                    \ge\frac{\rho}{10}(\Delta^2+|x-c|^2)
                    \ge c_*\rho |x-w|^2 ,
 \tag{8}
$$
since $2\cdot16^2 c_*<1/10$. The parent estimate for $x\notin U$ now proves $h_\infty(x)\ge g(x)$, finishing (7).

Consider a tie direction $w\in U$ and **any** ball $g$ active there, with radius $\rho'$; it need not be uniquely active anywhere. Then
$$
                       h_\infty(x)\ge g(x)-c_*\rho'|x-w|^2
                                        \qquad(x\in S).
 \tag{9}
$$
Inside $U$ this is the same loss estimate using that $w$ lies in no open child. Outside $U$ use (8) and the second line of (7). If $p$ is the point of this ball supported at $w$, then $g(x)=p\cdot x+\rho'(1-w\cdot x)$. Thus (9) implies
$$
                            p+(\rho'/2)(B-w)\subset K_* .
 \tag{10}
$$
In particular the support point is retained.

In fact at each tie the whole face is unchanged in the limit. Near that direction the difference between the support immediately after the replacement and $h_\infty$ is bounded by $c_*\rho'|x-w|^2$ as just seen, and vanishes at $w$. Thus the directional derivatives agree. For any convex body $A$, the directional derivative of its support at $w$ in direction $v$ is the maximum of $v\cdot y$ over its support face there (use maximizing points and compactness), so these derivatives determine the face. At the replacement the face is the convex hull of the finitely many active support points by the local maximum representation, and it stays so. Directions of strict plane activity are left unchanged as well.

## 4. Almost every planar projection

Let $E$ be a Haar plane through zero, and write $\pi=\pi_E$. Almost surely the great circle in $E$ meets each of the countably many equality spheres from §2 in at most two points: a nontrivial affine hyperplane section has this property unless the whole great circle lies in the hyperplane, an event of probability zero. The number of regions, centers and lists over all generations is countable. For each support direction in the circle the face of the projection is the projection of the full face.

At every finite generation the projected boundary is covered by the following sets: the projected faces from earlier and current ties, the countably many projected plane points, and the points on circular arcs from the current open ball regions. This follows inductively from the pointwise rule for refinement and the persistence of faces. The tie faces in the plane are segments or points. On the remaining open regions the support point is the projected center plus $\epsilon^n$ times the unit normal after $n$ replacements, so those arcs have total length at most $2\pi\epsilon^n$. It follows that the countably many persistent projected edges cover the limit projected boundary up to arclength zero: perimeters converge by Hausdorff continuity, while the total length of edges already recorded is at least the perimeter at that generation minus $2\pi\epsilon^n$. Distinct edge interiors do not overlap. The radial triangles from zero to the edges therefore cover the projected body up to area zero with disjoint interiors.

At a tie on the small chart about $s$ an edge has length $A\le C\rho L_s$ by §2.1, and has at least one endpoint given by a ball support point, since there is at most one plane among all the active functions. Thus for its endpoint lifts $p_0,p_1$ in the supporting face, with normal $w$, we may take
$$
                p_1+a(B-w)\subset K_*,\qquad
                         a=\epsilon\rho/2,
 \tag{11}
$$
by (10). Each chart produces at most $C_d$ such edges for almost every $E$, by its bounded list of equality spheres. The probability the great circle hits the chart is $O_d(L_s^{d-2})$, since the center must be within $4L_s$ of $E$ (use a uniform sphere point in coordinates of a fixed plane). Charts may overlap; use their counts as upper bounds.

## 5. Integration

Now write $n$ for the sample parameter and $t=1/n$. Consider one projected edge as in (11) with positive length $A$. Use coordinates
$$
          z=(1-\lambda)p_0+\lambda p_1,\qquad y=(1-v)z,
                          \quad 0<\lambda,v<1 .
$$
For $v\le1/2$ the symmetric volume at $y$ satisfies
$$
 |(K_*-y)\cap(y-K_*)|_d\ \gtrsim_d\
       A\min(\lambda,1-\lambda)(a\lambda)^{(d-2)/2} v^{d/2}.
 \tag{12}
$$
Indeed $\lambda$ can vary symmetrically by $\min(\lambda,1-\lambda)/4$, and at every perturbed point $z'$ the translate $z'+(a\lambda/2)(B-w)$ lies in $K_*$ by (11) and convexity. For $v\le a\lambda/2$ one can simultaneously add $-vw/8+\xi$ with $\xi$ perpendicular to $w,p_1-p_0$ and $|\xi|\le\sqrt{a\lambda v}/8$, by squaring the norm. In $(1-v)K_*+vK_*$ use this variation in the first summand, and $vB/2$ from the second to restore the shift and supply a centered normal interval of half-length $v/4$. This gives (12) by orthogonality and $|p_1-p_0|\ge A$. For $v>a\lambda/2$ use the $v/2$-ball directly in the perpendicular directions since $v\gtrsim\sqrt{a\lambda v}$. For $v\ge1/2$ a ball of radius $1/4$ about $y$ lies in $K_*$.

By [FAST, §5](FAST.md), the probability of a projected miss at $\pi y$ is at most $C\exp(-c_b n M)$ where $M$ is the symmetric volume: after a central John normalization, prescribe hits in small balls about an interior simplex enclosing zero, each of sampling mass at least $c_b M$. The floating miss indicator has the same bound with adjusted constants by the cap mass lower bound $M/(2|K_*|_d)$. Taking an $L^p$ norm of the indicator only changes constants.

Use Minkowski for $p\ge1$ and the first moment for $p<1$. In the projected radial triangle the area Jacobian is at most $A$. The part $\lambda<t$ costs at most $At$. Integration in $v\le1/2$ using (12) and then in $\lambda\ge t$ costs at most
$$
 C_{d,p,b}\,t^\beta (A/a)^\gamma
         \int_t^1 \min(\lambda,1-\lambda)^{-\beta}\lambda^{-\gamma}\,d\lambda
                   \lesssim_{d,p,b} t^\beta(A/a)^\gamma\log n .
$$
The first term $At$ is absorbed since $A,a$ are bounded; the part $v\ge1/2$ costs exponentially little on the whole projection. For each edge $(A/a)^\gamma\lesssim\epsilon^{-\gamma}L_s^\gamma$. Averaging over planes with the chart-hit bound gives total multiplicative cost at most
$$
       C_d\epsilon^{-\gamma}\sum_U\sum_{s\in\mathcal D(U)}
                         L_s^{d-2+\gamma}
              \lesssim_d \epsilon^{-\gamma}\sum_U I(U)<\infty ,
$$
since $d-2+\gamma=q-\beta$ and (6) makes the generation sums geometric. The chart-hit bounds are measurable and avoid any need to choose lifts across planes. Cauchy–Kubota now proves the upper bound on the relative deficit. Finally dilate $K_*$ by two, which preserves the relative statements and puts the body in the stated sandwich. $\square$

## Reviewed companion from the December campaign

PASS upgrade R550 fastest/slowest package. New worst exponent for intrinsic-volume deficits j<d is 2/(2d−j+1) for uniform hulls, with dimension-only relative bound and fixed body join of j-ball and (d−j)-ball attaining order. Bárány 1989 p675 conjectured d3 surface area n^-1/2 for all bodies; counterexample double cone n^-2/5. j=1 mean-width exponent prior, smooth/fixed-polytope rates and Groemer volume bound prior. Audit: fiber density >=eps^(d−j)/(2|projection|) on translated (1−eps) shadow, uniform mixture + binomial concentration + Groemer j-volume deficit, optimize eps balancing j eps and (n eps^(d−j))^-2/(j+1). For join, open neighborhood of projection planes yields exact shadow ball and marginal density at most C(depth)^(d−j); cap mass <=C h^{d−j+(j+1)/2}, empty cap gives matching shell deficit, integrate Kubota over neighborhood. No full volume new claim. See [barany-random-polytope-sharp-intrinsic-volume-deficit](supporting/barany-random-polytope-sharp-intrinsic-volume-deficit.md).
