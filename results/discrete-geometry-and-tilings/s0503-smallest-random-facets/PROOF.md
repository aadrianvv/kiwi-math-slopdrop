# Smallest facets of spherical random hulls: the exact Weibull and spatial Poisson laws

**Scope and priority.** Leroux, Rademacher, Schütt and Werner, [*Expected extremal area of facets of random polytopes* (2025), Theorem 2](https://www.math.ucdavis.edu/~lrademac/extremalarea.pdf#page=3), determine the orders of the expected smallest facet in every fixed dimension, including the transition from $N^{-8/5}$ in $\mathbb R^3$ to $N^{-3/2}$ in $\mathbb R^d$, $d\ge4$. We obtain the limiting process of small facets, the Weibull distribution of the minimum, and an equivalent for its mean. The one-facet spherical shape bias of [Akopyan, Edelsbrunner and Nikitenko, Theorem 6](https://pub.ista.ac.at/~edels/Papers/2025-14-RandomPolytopes.pdf#page=6) is distinct. For the Euclidean Poisson–Delaunay tessellation, [Chenavier (2014), Proposition 7](https://arxiv.org/pdf/1310.5675#page=23) proved the planar Weibull process and, [at the end of §3.3](https://arxiv.org/pdf/1310.5675#page=27), used Rathie's Mellin formula to give the quadratic lower tail of the volume of a single typical cell in dimensions $m\ge3$, leaving the required dependence estimate and even a positive extremal index unresolved. Section 5 establishes the Weibull/spatial process in every $m\ge3$, with extremal index one. [Otto (2025)](https://arxiv.org/abs/2005.10116) treats large cells; [Gusakova–Thäle (2021)](https://doi.org/10.5802/ahl.68) treat typical-cell volume as the dimension grows. The planar calculation recovers Chenavier's constant after changing from unit intensity of triangles to unit intensity of nuclei. No claim concerns maximal facets.

Write $S_j=|\mathbb S^j|$, $\kappa_m=|B^m|=S_{m-1}/m$, and put $C_m=\kappa_m/S_m$. Take $m\ge2$ fixed and let $P_N$ be the hull of $N$ independent uniform points on $\mathbb S^m\subset\mathbb R^{m+1}$. A facet $F$ has $m$-volume $a(F)$ and outward unit normal $u(F)$. Set
\[
 b_2=\tfrac53,\qquad b_m=2\ (m\ge3),\qquad \rho_m=1+\frac1{b_m},\qquad
 B_m=\frac{m!\,S_{m-1}^{\,m+1}}{S_m^{\,m}}.
\]
Let $\mathrm B$ be the beta function, and define
\[
 \begin{split}
 J_2&=\frac{6\cdot4^{2/3}}{5(2\pi)^2}\,\mathrm B(\tfrac13,\tfrac13),\\
 J_m&=m B_{m-1}\frac{S_{m-2}}{S_{m-1}}\int_0^1(1-s^2)^{(m+1)(m-3)/2}\,ds \quad(m\ge3),\\
 \Lambda_m&=\frac{ B_m J_m\,C_m^{\,b_m-m}\,\Gamma(m-b_m)}{m(m+1)!}.
 \end{split}                                                    \tag{1}
\]
Then the counts of $(u(F),N^{\rho_m}a(F))$ in disjoint spatial/area windows converge jointly to independent Poisson counts of intensity
\[
 d\sigma_m(u)\ \Lambda_m b_m x^{b_m-1}\,dx,                        \tag{2}
\]
where $\sigma_m$ is normalized spherical area. Windows may include scaled areas in $(0,x]$, and spatial sets need only have $\sigma_m$-null boundary. In particular,
\[
 \mathbb P\!\left(N^{\rho_m}\min_F a(F)>x\right)\ \longrightarrow\ e^{-\Lambda_m x^{b_m}},
 \qquad
 \mathbb E\min_F a(F)\sim N^{-\rho_m}\Lambda_m^{-1/b_m}\Gamma(1+1/b_m).
                                                                    \tag{3}
\]
For example, $\Lambda_2=\Gamma(1/3)^3/(10\pi\,\Gamma(2/3))$, $\Lambda_3=6$ and $\Lambda_4=216$. In ambient dimension two the elementary circular spacing law already gives $N^2\min_F a(F)\Rightarrow 2\pi\,\operatorname{Exp}(1)$: the normalized circular spacings have the Dirichlet$(1,\dots,1)$ law (start at one sample point), the minimum is eventually also the shortest chord, and the formula for the minimum spacing gives this limit. We treat the higher-dimensional cases below.

## 1. The angular rare-event constants

For independent uniform $V_i$ on $\mathbb S^{m-1}$, let $A=\operatorname{vol}_m[V_1,\dots,V_{m+1}]$ and $T_m(z)=\mathbb E[A\,1_{\{A\le z\}}]$. We prove
\[
 T_m(z)\sim J_m z^{b_m}\quad(z\downarrow0),\qquad T_m(z)\le c_m z^{b_m}\quad(z>0).
                                                                    \tag{4}
\]

For $m=2$, rotate the first vertex to angle zero and take the other angles $x,y\in(-\pi,\pi]$. The area is $2|\sin(x/2)\sin(y/2)\sin((x-y)/2)|$. Outside a fixed small neighborhood of joint coincidence, at least two pairwise circular distances are bounded below: by the circular triangle inequality, a pair with distance bounded below forces one other pair bounded below. Thus area at most $z$ forces the remaining distance $O(z)$ and contributes just $O(z^2)$ to $T_2(z)$. Near the origin the area is asymptotic to $q(x,y)=|xy(x-y)|/4$, with their ratio uniformly bounded and bounded below off their common zero lines. Make the substitution $(x,y)=z^{1/3}(a,b)$. The scaled integrand is dominated by a constant times $q(a,b)1_{\{q(a,b)\le C\}}$, which is integrable. Indeed writing $b=ta$ gives
\[
 \int_{\mathbb R^2} q\,1_{\{q\le1\}}\,da\,db
 =\frac{2\cdot4^{2/3}}5\int_{\mathbb R}|t(1-t)|^{-2/3}\,dt
 =\frac{6\cdot4^{2/3}}5\,\mathrm B(\tfrac13,\tfrac13).
\]
The three intervals of integration separated by $0,1$ are equivalent by $t\mapsto1-t$ and $t\mapsto -t/(1-t)$. This proves (4), including convergence of the rescaled angles as a finite measure under the weight $A\,1_{\{A\le z\}}$.

For $m\ge3$, let $D$ be the $(m-1)$-volume of the first $m$ vertices, and let their affine span be $n\cdot v=s_0$ with $0\le s_0<1$. These conditions, including $D>0$, hold almost surely. The final coordinate $s=n\cdot V_{m+1}$ has bounded density
\[
 g_m(s)=\frac{S_{m-2}}{S_{m-1}}(1-s^2)^{(m-3)/2}.
\]
It is continuous at $s_0$, and $A=D|s-s_0|/m$. Conditional on the first $m$ points, $z^{-2}T_m(z)$ has limit $m g_m(s_0)/D$ and bound $m\|g_m\|_\infty/D$. The spherical Blaschke–Petkantschin formula ([Leroux et al., equation (9)](https://www.math.ucdavis.edu/~lrademac/extremalarea.pdf)) applied to these first $m$ points makes $1/D$ integrable: its $D$ cancels the Jacobian's simplex volume, leaving the radial power $r_0^{m(m-3)}$ in the height integral, where $r_0^2=1-s_0^2$. Multiplying by $g_m(s_0)$ gives exactly $J_m$ in (1). The bound for all $z$ follows from the same domination, and the limit follows by dominated convergence.

This calculation also specifies the limiting weighted configuration measure, of total mass $J_m$ after division by $z^2$. Keep the first $m$ points with weight $m g_m(s_0)/D$ and put the last point uniformly on their latitude $n\cdot v=s_0$. To see this for continuous tests, condition further on the independent uniform latitude direction of $V_{m+1}$ and again use the dominated bound. In the limit every set of $m$ of the $m+1$ vertices has positive $(m-1)$-volume almost surely: if an original point is omitted, the final vertex would need to belong to the proper affine span of the other $m-1$ original vertices in that plane. Such an affine subspace has measure zero on the latitude sphere of positive radius and dimension $m-2\ge1$.

## 2. First intensity and good-shape approximation on the sphere

For the hyperplane of an unordered tuple of $m+1$ spherical points write $u\cdot v=h$ with $0<h<1$, orienting toward the smaller cap. Put $r=\sqrt{1-h^2}$ and let $p=p(h)$ be the normalized area of this cap. The sectional vertices are $hu+rV_i$ and have $m$-volume $r^m A$. Formula (9) cited above, with the angular/world spherical measures normalized and the small cap counted once, gives density
\[
 B_m r^{m^2-2}A\,d\sigma_m(u)\,dh\,d\sigma_{m-1}^{m+1}(V).
\]
Also $-p'(h)=m C_m r^{m-2}$, $p\sim C_m r^m$ at zero cap size, and $p\asymp r^m$ over the whole half sphere. On the event $0\in\operatorname{int}P_N$ the facets are exactly the tuples with empty smaller cap. Its complement has probability $O(e^{-cN})$: choose once disjoint open neighborhoods of a regular simplex centered at the origin, small enough that hitting each forces containment. Tuple counts differ on the complementary event by at most $2\binom N{m+1}$.

Consequently, the expected small-cap-empty count up to scaled volume $x$ is
\[
 \binom{N}{m+1}\frac{B_m}{mC_m}
 \int_0^{1/2}(r^m)^{m-1}(1-p)^{N-m-1}
 T_m(x N^{-\rho_m}/r^m)\,dp.                                      \tag{5}
\]
Use $p=t/N$, (4), and the bound $c\,e^{-t/2}t^{m-1-b_m}$ for the fully rescaled integrand, valid for large $N$; this is integrable because $m>b_m$. This gives $\Lambda_m x^{b_m}$. Extra restrictions on the normal multiply by $\sigma_m$ of the spatial set, by rotation, and area intervals follow by differences.

Hereafter restrict to good tuples. Write $R=N^{-1/m}$. Always require $r\in[\delta R,M R]$ for fixed $0<\delta<1<M$. When $m\ge3$, also require the angular $(m-1)$-volume of each base of $m$ vertices to be at least $\delta$. When $m=2$, instead require all three shorter circular pair distances of the angular vertices to lie in $[\delta N^{-1/5},M N^{-1/5}]$. For fixed $t>0$ the angular shape calculations above apply with cutoff $z=xN^{-\rho_m}/r^m$. For $m=2$, $z^{1/3}$ is asymptotic to a positive constant times $N^{-1/5}$; for $m\ge3$ each base is nondegenerate under the limiting weighted measure. Thus for generic cutoffs (continuity choices of the limiting finite measures) the expected good count has a limit, and the limiting expected number of omitted tuples having scaled volume $\le x$ goes to zero as $\delta\downarrow0,M\uparrow\infty$. This follows by dominated convergence in (5) with the same bound; it also applies simultaneously to finitely many windows with bounded scaled areas.

## 3. Shared-vertex estimates and Poisson convergence

Fix $\delta,M,x$ when estimating good candidate tuples. Use the restrictions on shape and volume but do not require empty caps yet.

Suppose $m\ge3$, and set $\epsilon=N^{-1/2}$. All vertices of a candidate are within $O(R)$ of each other and its area is at most $x\epsilon R^m$. Given any $m$ of its vertices, their affine span is $o+W$, with $o\perp W$ and $\dim W=m-1$. Its circumradius $r_0=(1-|o|^2)^{1/2}$ is between $cR$ and $CR$ for any feasible completion. The lower bound follows from the lower base-volume restriction, and the upper bound follows from $o$ lying in the completed facet plane, whose distance from the origin is $h\ge1-CR^2$. Write the final vertex as $o+w+z$ with $w\in W$ and $z\in W^\perp$. The volume bound and lower base-volume bound give $|z|\le C\epsilon R$. The facet normal is in $W^\perp$, perpendicular to $z$, and forms angle at most $CR$ with $\hat o=o/|o|$, since $u\cdot o=h\ge1-CR^2$. Hence $|z\cdot\hat o|\le C\epsilon R^2$. In the local orthogonal chart centered at $\hat o$, the component of $z$ perpendicular to $\hat o$ therefore ranges over an interval of length $O(\epsilon R)$, while the sphere equation gives $\big||w|^2-r_0^2\big|\le C\epsilon R^2$. The resulting annulus in $W$ has volume $O(\epsilon R^{m-1})$. The spherical chart has bounded Jacobian, so the eligible last-vertex surface probability is $O(\epsilon^2R^m)=O(N^{-2})$, uniformly over the prescribed base (or zero for an ineligible base). This uses the exact sphere equation, not an additive flat approximation.

For $m=2$ put $L=N^{-7/10}$ and $H=N^{-9/10}$. Every pairwise vertex distance is between $cL$ and $CL$ by the radial and angular restrictions. Given any pair, the final vertex must be within $CL$ of the first and within $CH$ of their affine line by the area bound. Orthogonal projection to the tangent chart at the first vertex gives a strip of width $O(H)$ inside a disk of radius $O(L)$ with bounded chart Jacobian. Thus its conditional surface probability is $O(LH)$. A second unprescribed point with the first fixed costs at most $O(L^2)$.

Combining these estimates: a full candidate tuple after fixing a single anchor has probability $O(N^{-(m+1)})$ in both regimes. Indeed it costs $(R^m)^{m-1}N^{-2}$ if $m\ge3$ and $L^2LH$ if $m=2$. Given $j$ already prescribed vertices, $1\le j\le m$, and summing over the other $m+1-j$ labels, its upper cost is $O(N^{-1})$ when $m\ge3$. When $m=2$ the two possibilities give $N^2 L^2LH=O(N^{-1})$ and $N LH=O(N^{-3/5})$. All estimates are uniform in the prior locations.

Consider a factorial moment of any fixed order $\ell$ of good counts (or a mixed factorial moment for disjoint windows). Expand in ordered lists of $\ell$ distinct unordered index tuples. In a connected component of the pattern of shared indices, order tuples starting at a root and adding neighbors to the already met tuples. The initial tuple, with label choices counted, costs $O(1)$. In a nontrivial component the second tuple shares at least one but not all vertices with the first; this gives an $o(1)$ factor by the uniform costs above. Subsequently a tuple sharing all its vertices can simply be dropped from the upper bound, and every other tuple adding new labels has a bounded cost. Since the pattern count is finite, all shared-index contributions vanish. This integration is sequential in the prescribed positions, with all emptiness conditions dropped for the upper bounds.

For disjoint index lists whose first-vertex anchors are within distance $O(R)$ for some pair, there is an $O(R^m)=O(N^{-1})$ anchor-volume cost. The anchored morphology bounds applied to each list still hold uniformly, so this part also vanishes after counting labels. Otherwise the anchors can be taken far enough apart that the small caps are pairwise disjoint and no tuple's vertices belong to any other cap. The remaining points avoid them with probability $(1-\sum p_i)^{N-\ell(m+1)}$. Since each $p_i=O(N^{-1})$ this differs from $\prod_i(1-p_i)^{N-m-1}$ by a multiplicative factor $1+O_\ell(N^{-1})$. The combinatorial ratio of disjoint lists to unrestricted products of list counts tends to one. Changing the product integral to include close-anchor configurations costs $o(1)$ by the preceding estimates. This proves convergence of every mixed factorial moment to the product specified by the good first intensities. Independent Poisson counts are determined by these moments, and bounded higher moments give uniform integrability of each lower moment in the moment method.

Remove the shape truncations using §2: the probability of any omitted small facet is bounded by the omitted expectation, which can be made arbitrarily small. Formula (2), and hence the distributional part of (3), follow.

## 4. Mean convergence on the sphere

Pack at least $cN$ pairwise disjoint deterministic large caps of angular radius $aR$ for a fixed sufficiently large $a$. A maximal separated set of centers provides this packing, since their doubled caps cover the sphere. In a designated large cap ask for exactly $m+1$ sample points that span a small facet candidate, with circumcap center in a concentric subcap of radius $aR/4$, circumcap radius between two fixed positive multiples of $R$ with upper bound $aR/4$, and facet area at most $xN^{-\rho_m}$. Its circumcap is strictly inside the large cap, hence this event forces a genuine facet. The spherical formula (5) with $p$ replaced only in the avoidance factor by the area of the large cap gives a success probability at least $c x^{b_m}/N$ per large cap, uniformly for $1\le x\le A_0(\log N)^{1/b_m}$, for fixed $A_0$. Indeed the normal region has measure comparable to $N^{-1}$, the cap-mass interval is comparable to $N^{-1}$ in length and position, and (4) supplies the angular lower bound uniformly there.

In the binomial model two specified disjoint caps have joint success probability at most $(1+C/N)$ times the product. Conditional on the required occupation numbers the positions are independent uniforms within their caps, and the joint occupation/product ratio for two fixed counts $m+1$ in regions of mass $O(N^{-1})$ is $1+O(N^{-1})$ by the multinomial formula. Thus the zero-success probability is bounded by $C x^{-b_m}+C/N$ by Chebyshev. In the Poissonized spherical process of total intensity $N$ the same cap events are independent with the same order lower bound per cap. At $x=A_0(\log N)^{1/b_m}$ their zero-success probability is therefore at most $N^{-B-1}$ for any fixed $B$ by choosing $A_0$ sufficiently large. Conditioning the total Poisson count to equal $N$ costs $O(N^{1/2})$, so the binomial tail at this cutoff is at most $N^{-B}$ for large $N$. The scaled minimum is deterministically $O(N^{\rho_m})$; combine the two bounds and $b_m>1$ to get uniform integrability. This proves the mean equivalent in (3).

## 5. Euclidean Poisson–Delaunay counterpart

Let the Poisson point process have intensity one on all of $\mathbb R^m$, and consider Delaunay $m$-simplices whose circumball centers lie in $W_\tau=[0,\tau^{1/m}]^m$. For $m\ge3$ the process of centers divided by $\tau^{1/m}$ and volumes multiplied by $\tau^{1/2}$ converges to the Poisson process on $[0,1]^m\times(0,\infty)$ with intensity
\[
 dz\,(\Lambda_m S_m^2)\,2x\,dx .
\]
In particular the scaled minimum has survival $\exp(-\Lambda_m S_m^2 x^2)$, with coefficient $24\pi^4$ in dimension three. The same proof in dimension two gives exponent $b_2=5/3$, scaling $\tau^{3/5}$ and coefficient $\Lambda_2 S_2^{5/3}$. Nuclei intensity $\lambda$ multiplies the coefficient by $\lambda^{1+b_2}$ (scale space by $\lambda^{1/2}$). Chenavier's unit intensity of triangles uses $\lambda=1/2$, and the gamma duplication and reflection formulas give $2^{-8/3}\Lambda_2 S_2^{5/3}=2^{-2/3}3^{-1/2}5^{-1}\pi^{2/3}\Gamma(1/6)^2$, his Proposition 7 coefficient. We assert no Euclidean mean limit.

Indeed the Euclidean spherical change of variables $x_i=z+rV_i$ uses Jacobian $m! A r^{m^2-1}$ with ordinary angular areas: in orthonormal tangent directions at each $V_i$ the angular derivatives supply $r^{(m-1)(m+1)}$, while the normal components of $dz,dr$ supply the determinant with rows $(V_i^\mathsf{T},1)$ of absolute size $m!A$. The change represents each nondegenerate tuple once. By the Poisson tuple integral and void probability, the expected count below volume $x\tau^{-1/b_m}$ equals
\[
 \frac{\tau\,m!S_{m-1}^{m+1}}{(m+1)!}
 \int_0^\infty r^{m^2-1}e^{-\kappa_m r^m}T_m(x\tau^{-1/b_m}/r^m)\,dr .
\]
Use $t=\kappa_m r^m$ and (4); the normalized first intensity is $\Lambda_m S_m^{b_m}x^{b_m}$. The integrable bound is $ct^{m-1-b_m}e^{-t}$. Spatial windows restrict the center integral, and good shapes are as in §2 with $r\in[\delta,M]$, the base cutoff unchanged for $m\ge3$, and the angular pair-distance bounds now $[\delta\tau^{-1/5},M\tau^{-1/5}]$ for $m=2$. Their omitted expectations tend to zero in the same manner.

For the conditional last-vertex bound when $m\ge3$, put $\epsilon=\tau^{-1/2}$ and fix any $m$ vertices of a good tuple. Their circumcenter in their affine plane is $o$, their radius $r_0$ is bounded below by the base-volume assumption, and the simplex circumcenter is $o+s e$ for a unit normal $e$, $|s|\le M$. The last vertex $o+w+v e$ satisfies $|v|\le C\epsilon$ from the area constraint and $\big||w|^2-r_0^2\big|=|2s v-v^2|\le C\epsilon$ from equality of radii. Its eligible Lebesgue volume is thus $O(\epsilon^2)=O(1/\tau)$. Other unprescribed points within $O(1)$ of an anchor cost $O(1)$ each. In dimension two the same strip estimate applies with $L=\tau^{-1/5}$ and $H=\tau^{-2/5}$, giving $L^2LH=\tau^{-1}$ for a full anchored tuple and a vanishing cost for either proper overlap. In either case the first anchor ranges in the fixed-thickness enlargement of $W_\tau$, of volume $O(\tau)$.

Expanding factorial moments by the Poisson tuple formula now parallels §3: an overlapping component contains an $o(1)$ second-tuple cost and later bounded costs; close disjoint anchors have volume $O(\tau)$ rather than $O(\tau^2)$ for the pair; well-separated tuples have disjoint circumballs and their joint void probability is exactly the product. The same removal of shape truncations completes the spatial process proof. These are circumcenter windows with the underlying process on the entire space, not a process censored at the observation-window boundary.
