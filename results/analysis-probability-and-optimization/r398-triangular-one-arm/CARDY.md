# A local-scale power estimate for Cardy's formula

Research draft. We need a version whose constants are independent of the domain diameter and of any regularity constants for its boundary. We use the exact [Khristoforov–Smirnov (KS), *Percolation and O(1) loop model*, Definition 3, Corollary 5 and (4)](https://arxiv.org/pdf/2111.15612#page=4). For prior quantitative results see e.g. [Mendelson–Nachmias–Watson](https://arxiv.org/abs/1210.4201), [Binder–Chayes–Lei](https://www.numdam.org/item/AIHPB_2015__51_2_672_0.pdf) and [Binder–Richards, §6, in particular Theorem 6.10](https://arxiv.org/pdf/2407.10243#page=45). We give a direct proof so that dependence of thresholds on the diameter in a shrinking domain is not an issue.

## 1. Statement

Let $U$ be a finite simply connected hexagonal domain, the interior of a connected union of closed hexagons on the standard honeycomb with nearest-neighbor center distance one, with no holes. Work with independent fair colors on its hexagons. Let $\psi:\mathbb D\to U$ be conformal, $m=|\psi'(0)|$, $p=\psi^{-1}$, with continuous boundary extensions. Use positive order on the boundary. A marked point can be a boundary vertex or boundary mid-edge. For boundary vertices, attachment to an arc means attachment via one of its incident boundary **edges** in the arc (with positive-length intersection). For boundary mid-edges use KS's convention. Let $\operatorname{Cardy}(a,b,c,d)$ on the disk boundary denote the equilateral-triangle formula of KS (1), for positively ordered points.

**Theorem.** For $m\ge1$, four marked points with pairwise disk distances at least a fixed $\delta_0>0$ satisfy
$$
 \left|\mathbb P_U([a,b]\leftrightarrow[c,d])-
               \operatorname{Cardy}(p(a),p(b),p(c),p(d))\right|
                   \le C(\delta_0) m^{-\beta}                       \tag{1}
$$
for an absolute $\beta>0$. The crossing uses white hexagons. Translations and rotations are arbitrary. No diameter appears. The power in the proof is not optimized.

We first establish an annular bound in **disk coordinates**. This will also be used independently to control a short boundary target.

## 2. Geometry of the disk coordinates

All constants below are independent of $U$. Koebe distortion gives
$$
  \operatorname{dist}(\psi(w),\partial U)\gtrsim m(1-|w|)^2,\qquad
  |\psi(w)-\psi(0)|\lesssim m(1-|w|)^{-2}.                          \tag{2}
$$
Each closed hexagon in $U$ has disk diameter at most $C m^{-1/4}$. Here and below disk diameter means diameter after $p$. We include details to handle fjords.

First, for any continuum $K$ in the open disk of diameter $b>0$,
$$
                  \mathbb P_0(\tau_K<\tau_{\partial\mathbb D})
                                        \gtrsim b.                  \tag{3}
$$
Indeed take a probability $\sigma$ on it with $\sigma(B(z,l))\le C l/b$, by lifting uniform measure on a diameter projection (or taking a limit of equally spaced lifts). The potential with kernel $G(z,w)/(1-|w|)$, where $G$ is the disk Green function with logarithmic singularity, is at least 1 at zero. It is bounded above by $C/b$: writing $d=1-|z|$, for $l=|z-w|<d/2$ the kernel is $O(d^{-1}\log(Cd/l))$; otherwise it is $O(d/l^2)$ by the formula
$$
         G(z,w)=\tfrac12\log\big(1+
             (1-|z|^2)(1-|w|^2)/|z-w|^2\big).
$$
Sum dyadic shells and stop Brownian motion to get (3), using continuity of the potential for compact $K$ in the open disk.

If a hexagon is farther than $\sqrt m$ from the boundary, the derivative estimate for $p$ gives the stated diameter directly. Otherwise, for large $m$, to hit the hexagon from $\psi(0)$ Brownian motion has to pass from distance $c m$ to $O(\sqrt m)$ avoiding the connected complement entering that neighborhood. The classical Beurling estimate bounds the probability by $C m^{-1/4}$. Apply (3) to interior subcontinua and take limits. In particular all paths in the domain can be followed by a chain of hexagons or by a walk on their half-edges with only $O(m^{-1/4})$ disk error in location. The assertion for following a curve just uses the connected union of closed tiles meeting it. Near a boundary point use the tiles *of the domain*, not a closer tile across a slit.

## 3. Blocking a conformal half-ring

Here RSW includes the usual polynomial upper bound for a one arm in a Euclidean annulus, and positive lower bounds for monochromatic circuits and chains of a bounded number of rectangles of bounded aspect. Distances are Euclidean in this section unless disk coordinates are indicated.

**Lemma.** Let $\zeta\in\partial\mathbb D$, $m^{-1/10}\le h\le 1/100$. In
$$
                 h<|w-\zeta|<8h,\quad w\in\overline{\mathbb D},
$$
there is, with probability at least an absolute $c>0$, a black chain joining the two boundary banks, using only hexagons in this layer in disk coordinates. It blocks white connections from $|w-\zeta|\le h$ to $|w-\zeta|\ge8h$. Thus the probability of a monochromatic connection from disk distance at most $u$ from $\zeta$ to at least $v$, for $m^{-1/10}\le u\le v\le1/100$, is
$$
                                  O((u/v)^\xi)                     \tag{4}
$$
for some absolute $\xi>0$, by independent layers with fixed-factor spacing. Colors can be exchanged.

**Proof.** We take $m$ sufficiently large; (4) costs just an enlarged constant for bounded $m$. Fix a small numerical $\epsilon>0$ to be chosen. Put
$$
    b_\pm=\zeta e^{\pm3ih},\quad w_\pm=(1-\epsilon h)b_\pm,\quad
    z_\pm=\psi(w_\pm),\qquad d_\pm=\operatorname{dist}(z_\pm,\partial U).
$$
Both $d_\pm$ tend uniformly to infinity by (2). We first anchor at one of these points, omitting the subscript. We claim with probability at least $c_1>0$ there is a black circuit around $z$ within the annulus $[d/100,d/50]$ attached by black tiles in $U$ to a boundary edge, all inside the disk neighborhood
$$
                              |w-b|<h/4.                           \tag{5}
$$
The circuit and a connecting path as far as first boundary contact are what is required. Use RSW in the **full plane** for the inner circuit, a second circuit around $z$ at radii $[3d,4d]$, and a connection from inside the first to outside the second, all within $B(z,6d)$. For instance require the circuits in slightly narrower concentric annuli, and a long-direction black crossing of a horizontal rectangle from the vertical through $z$ to distance $5d$ on its right, of height $d/200$ centered on the horizontal through $z$. Its starting hexagon is inside the first circuit and its last one outside the second for large $d$, with room for bounded lattice offsets. In the triangular center graph such a crossing joins both circuits, by planarity. RSW and Harris bound the probability below independently of $\epsilon$. The outer circuit of centers cannot use only tiles of $U$: otherwise its polygonal trace would be inside $U$, and the connected complement running from distance $d$ to infinity would have to cross it. The joined black graph therefore has an adjacency walk from the inner circuit to a tile outside $U$. Stop at the first transition to an outside tile: the last inside tile shares an actual boundary edge with that tile and one can end the path at the midpoint of this edge. The walk up to that point is drawn within the inside tiles using centers and shared-edge midpoints. The path up to this contact is in $\overline U\cap B(z,7d)$.

By Koebe, $B(z,d/40)$ has disk image within $C\epsilon h$ of $b$, for an absolute $C$. The probability of escape from (5) before the indicated contact is uniformly small as $\epsilon\downarrow0$. To see this, for
$C'\epsilon h<l<h/8$ use the crosscuts
$$
        \Gamma_l=\psi(\{w\in\mathbb D: |w-b|=l\}),
$$
where $C'$ is a large fixed constant. They stay outside $B(z,d/10)$ by Koebe. Let $a_l$ be the length of the portion inside $B(z,20d)$. Polar integration and Cauchy–Schwarz give
$$
                   \int a_l^2\,dl/l\le 2\pi\,|B(z,20d)|.
$$
Fix an $l$ with $a_l\le C''d/\sqrt{\log(1/\epsilon)}$. If a path staying in $B(z,7d)$ reaches this crosscut then the **whole** crosscut has this length bound: otherwise it would have to travel from $7d$ to $20d$ inside the larger ball. This avoids any union bound over possible small fragments. If it does not meet the smaller ball at all, escape is impossible. Otherwise a black escape from the inner circuit entails a monochromatic arm from a deterministic set of diameter $O(d/\sqrt{\log(1/\epsilon)})$ to distance at least $c d$. This has probability $O((\log(1/\epsilon))^{-c_2})$ by ordinary RSW. For tile contacts, follow the chain to a point beyond disk distance $h/8$ while remaining in $\overline U$ and inside $B(z,8d)$; the same argument applies using (2) and the tile bound of §2. These estimates use $m$ sufficiently large after $\epsilon$ is fixed. Taking $\epsilon$ small proves (5), with slack in its radius.

Finally, $w_+,w_-$ can be joined inside $2h<|w-\zeta|<5h$ at distance at least $c\epsilon h$ from the unit circle; for instance follow the interior side of the circle of radius about $3h$ around $\zeta$, adjusting radially at the ends. This path is covered by a bounded number depending only on $\epsilon$ of overlapping disks whose radii are small fixed multiples of $\epsilon h$, with fixed-factor buffers inside the layer. Koebe distortion on these disks yields a chain of ordinary Euclidean boxes in $U$ of bounded aspect and number, with uniform overlaps, joining the interiors of the two anchor circuits. More explicitly subdivide the path in steps $\ll\epsilon h$, taking image boxes of side a small constant times $\epsilon h|\psi'(w)|$ at successive points; by taking the step constant smaller, consecutive centers differ by less than a tenth of their side and sizes differ by at most a factor two. The boxes and their bounded enlargements have Euclidean widths tending to infinity by (2). Crossings and connecting circuits in these boxes give a black path between the two inner disks of radius $d_\pm/200$ at probability bounded below in terms of $\epsilon$. Equivalently use overlapping longitudinal and transverse rectangle crossings. This event and the two anchor events **in the layer** are increasing in black, so Harris gives a positive bound for their intersection. The connected set then joins the two banks, and planarity blocks white connections as claimed (opposite-color site paths cannot cross on the triangular lattice). This proves the lemma.

## 4. The loop observable on boundary neighborhoods

Let $a,b,c$ be three boundary mid-edges with prescribed disk separation, and $F$ the KS observable. With $\tau=e^{2\pi i/3}$ it takes the expected value of $\tau^j$ where $j$ is the partner of a fourth mid-edge $x$ among the ordered marks $a,b,c$ in the uniform half-edge configurations with odd points exactly $x,a,b,c$. Paths pair these four points since the honeycomb vertices have degree three and the mid-edges degree two. Each such configuration space has the same size: translate by symmetric difference along paths. By KS (4), at a boundary mid-edge $x$ the value lies on the corresponding side of the equilateral triangle with vertices $\tau,\tau^2,1$, and its position on the side gives the crossing probability. We use the following two continuity estimates, spelling out a version of the injection behind [KS Lemma 9](https://arxiv.org/pdf/2111.15612#page=6).

* If $p(x),p(y)$ are within distance $h$ of the same boundary point $\zeta$, $m^{-1/10}\le h\le 1/100$, then $|F(x)-F(y)|\lesssim_{\delta_0} h^\xi$ after decreasing $\xi>0$ if needed.
* If $x,y$ are within a Euclidean ball of radius $l\ge 2$ centered at distance $d\ge 10l$ from the boundary, then $|F(x)-F(y)|\lesssim (l/d)^\xi$.

Neither $x$ nor $y$ is one of the three marks. In the first case choose a fixed half-edge path $A$ from $x$ to $y$ within the disk neighborhood of radius $2h$, possible by §2. Take the second case similarly in a physical neighborhood of radius $O(l)$. Couple the two observables by toggling $A$ (symmetric difference). If the partner changes, **both** old pairing paths must meet $A$: any unaffected old path would already determine the pairing. Choose two of the three marks far from the neighborhood, say $u_1,u_2$, the other $u_3$. In disk coordinates the first two can be taken at distance at least $\delta_0/3$ from $\zeta$; only sufficiently small $h$ needs consideration. In the interior case take any two.

Trace in the old configuration the prefixes from $u_1,u_2$ up to their first vertices on $A$, including mid-edges as vertices. They are edge-disjoint even if the marks were paired to each other. There exists a path from $x$ to $u_3$ avoiding the **edges** of both prefixes: $A$ itself and the prefix from $u_3$ to $A$ suffice. Choose such a path deterministically from the data of the first two prefixes and $A$. Toggling it leaves just $u_1,u_2$ odd, with their prefixes still recoverable by following from those marks to first contact with $A$. Indeed at every internal vertex of a prefix before contact both of its edges are retained and parity and degree allow no branching. Thus the map is injective. The resulting ordinary two-mark interface visits $A$.

Uniform configurations with only these two boundary marks odd are the boundaries of uniform independent face colors with the two exterior arcs given opposite colors (the elementary bijection of [KS §1.2](https://arxiv.org/pdf/2111.15612#page=2)). In the small disk neighborhood up to distance $\min(\delta_0/10,1/100)$ the exterior color is constant. On the other side of the interface we get a connected path of actual tiles of its opposite color, from near $A$ out of this neighborhood. Consecutive such tiles coincide or share an edge, by the three-face incidence at a vertex. In the interior case either side gives an arm until leaving the ball of radius $d/2$. Apply (4) with fixed-factor buffers, or ordinary RSW in the interior, to bound the probability of the image of the injection. This proves both estimates.

## 5. Interior approximation and the three side lines

By [KS Corollary 5](https://arxiv.org/pdf/2111.15612#page=5) the discrete integral of $F$ around every dual contour vanishes. Consequently on the lattice of face centers there is a complex primitive $G$ with
$$
                  G(v)-G(u)=(v-u)F(e)
$$
for adjacent centers and the crossing mid-edge $e$. Extend $G$ affinely on the elementary center triangles. This defines a continuous function on the interior region at distance greater than a fixed constant from the boundary. Take $b_0>0$ sufficiently small, $\delta=m^{-b_0}$, and work first on $\Omega'=\psi((1-\delta/2)\mathbb D)$. By (2) it lies at distance at least $d_*=c m\delta^2$ from the boundary and in a ball of radius $C m\delta^{-2}$. On each triangle there, the second estimate of §4 at bounded scale gives
$$
        |\overline\partial G|+|\partial G-F(e)|\lesssim d_*^{-\xi}
$$
for any of its three mid-edges: subtract the affine complex-linear map with slope $F(e)$ and compare edge increments. Thus
$$
        G_0(z)=G(z)-\frac1\pi\int_{\Omega'}
                      \frac{\overline\partial G(v)}{z-v}\,d{\rm area}(v)
$$
is holomorphic in $\Omega'$ and differs from $G$ by at most $C m\delta^{-2}d_*^{-\xi}$ there. The weak derivative has no edge terms because the interpolation is continuous.

For $z=\psi(w)$ with $|w|\le1-\delta$, a disk about $z$ of radius $c' m\delta^2$ is contained in $\Omega'$ by Koebe. On the circle of radius $h_*=m^{1-\xi/2}$ around $z$, subtract the linear function of slope $F(e_z)$ for a neighboring mid-edge $e_z$. By the local estimate in §4, increments of $G$ minus this function along the radii are bounded by $C h_*(h_*/d_*)^\xi$. Cauchy's derivative formula then gives
$$
     |G_0'(z)-F(e_z)|\lesssim (h_*/d_*)^\xi+
                 m\delta^{-2}d_*^{-\xi}/h_* \le C m^{-c_4}.        \tag{6}
$$
Here $0<\xi<1$ can be fixed and $0<b_0<\xi/20$ suffices.

Write $H(w)=G_0'(\psi((1-\delta)w))$, holomorphic on a neighborhood of the closed disk, and let $f$ map the disk conformally to the equilateral triangle with vertices as in §4, taking $p(a),p(b),p(c)$ to their prescribed vertices. This map is uniformly $1/3$-Hölder with constant depending only on the separation, by the Schwarz–Christoffel formula. For $w$ on the circle, (6) and the first estimate of §4 show that $H(w)$ is within $O_{\delta_0}(\delta^\xi+m^{-c_4})$ of the corresponding **side segment**. Indeed the mid-edge at $(1-\delta)w$ can be compared with a boundary mid-edge of that arc of disk distance $O(\delta)$ from $w$, by §2; choose it distinct from the marks. At a vertex use either adjacent side, choosing a boundary point at disk arclength $\delta/2$ into that side and then the mid-edge of an edge containing it. Since tile disk diameters are $o(\delta)$ this is genuinely on the chosen side. At points within $\delta$ of a vertex the comparison can likewise be made with both sides, using a larger fixed multiple of $\delta$. Since the three side lines have directions congruent modulo $\pi/3$, for some unit complex number $\lambda$,
$$
           |\operatorname{Im}\{\lambda(H-f)^3\}|
                         \lesssim_{\delta_0} m^{-c_5}
$$
on the circle for an absolute $c_5>0$. Both functions there are bounded. By the maximum principle the same holds inside. At distance at least $s$ from the circle the derivative of $\lambda(H-f)^3$ is thus bounded by $C(\delta_0)m^{-c_5}/s$, by the harmonic gradient estimate.

Take $s=m^{-c_6}$ with $0<c_6<\min(c_5/2,b_0)$. At $(1-s)p(a)$ the estimate (6) and §4 put $H$ within $O_{\delta_0}(s^\xi+m^{-c_4})$ of **both** adjacent sides, so within that order of their vertex; $f$ is also within $O_{\delta_0}(s^{1/3})$ of it. The derivative bound now shows that $(H-f)^3$, and hence $H-f$, are uniformly small by a power of $m$ on $|w|\le1-s$. At $(1-s)p(d)$ apply §4 and (6) once more to compare with the actual value $F(d)$. We obtain (1) by KS (4).

For arc ends at vertices, bracket by boundary mid-edge arcs moved slightly in or out, choosing the mid-edges so that attachment via a positive-length edge of the original arc is bracketed. Each shift is boundedly many boundary edges, of disk length $O(m^{-1/4})$ by §2. The fixed separation gives enough intervening edges for large $m$. Cardy's formula is smooth at separated disk points, so the estimate follows with the same type of power bound. This proves the theorem.
