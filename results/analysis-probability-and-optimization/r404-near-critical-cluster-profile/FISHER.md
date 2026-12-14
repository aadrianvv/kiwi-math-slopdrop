# Local cluster-size probabilities and all fixed differences

Research companion to [VOLUME](VOLUME.md) and [ONE-ARM](../r398-triangular-one-arm/PROOF.md). We use the critical triangular site model and the notation $V,a,d,\zeta,c_V$ of VOLUME. In particular $V=0$ if zero is closed. Write $\Delta f(n)=f(n+1)-f(n)$ and $(b)_j=b(b+1)\cdots(b+j-1)$ with $(b)_0=1$.

**Theorem.** For each fixed nonnegative integer $j$,
$$
    (-1)^j\Delta^j\mathbb P(V\ge n)\sim
                         c_V(\zeta)_j n^{-\zeta-j}.                \tag{1}
$$
In particular the point probabilities and the per-site cluster counts obey
$$
    \mathbb P(V=n)\sim \tfrac5{91}c_V n^{-96/91},\qquad
      N_n(p_c):=\frac{\mathbb P(V=n)}n\sim \tfrac5{91}c_V n^{-187/91}.
                                                                    \tag{2}
$$
The second is the critical Fisher law for the numbers of clusters per site; the identity follows by giving weight $1/n$ to each of the $n$ members. See [Ziff (2011), (1)](https://arxiv.org/pdf/1101.0807#page=1) for the scaling prediction. We are not assuming a monotone sequence of point probabilities and do not derive (2) by formally differentiating a tail equivalent. No correction exponent or near-critical scaling function is asserted here.

The geometric input is the good-box method of [Járai, *Incipient infinite percolation clusters in 2D*, §3](https://projecteuclid.org/journals/annals-of-probability/volume-31/issue-1/Incipient-infinite-percolation-clusters-in-2D/10.1214/aop/1046294317.pdf#page=23) and [van den Berg–Conijn, Lemmas 9–10 and (28)–(29)](https://arxiv.org/pdf/1310.2019#page=4). In particular the latter already hide independent masses inside attached circuits to estimate concentration on macroscopic intervals in the square-bond model. Here the box size is a function of the Fourier frequency. A central resampling comparison gives a phase separation **bounded above and below**, uniformly even for very rough enclosing circuits. We give the details including the exponential failure estimate and high frequencies, to reach the unit lattice scale.

## 1. Shells and the Fourier estimate

Use lattice coordinates $(i,j)\in\mathbb Z^2$ in the basis $1,e^{i\pi/3}$. Edges have differences $\pm(1,0),\pm(0,1),\pm(1,-1)$. Write $|x|$ for the maximum of the two absolute coordinates, $B_t(z)$ for the closed box in this norm, $B_t=B_t(0)$, and $\rho=\max_{x\in\mathcal C}|x|$, zero for the empty cluster. For integer dyadic $R\ge1$ let
$$
              S_R=\{R\le\rho<2R\},\qquad
              \phi_R(\theta)=\mathbb E[\mathbf1_{S_R}e^{i\theta V}].
$$
We will prove
$$
       |\phi_R(\theta)|\le C R^{-a}\exp(-c R|\theta|^{1/d})
                         \quad(-\pi\le\theta\le\pi).               \tag{3}
$$
Constants are independent of $R,\theta$. This is for the **unnormalized** shell measure. No cancellation at zero is asserted: $\phi_R(0)=\mathbb P(S_R)\lesssim R^{-a}$. If subtracting this mass one has
$$
 |\phi_R(\theta)-\phi_R(0)|
            \lesssim R^{-a}\min(1,R^d|\theta|)
$$
by VOLUME (2) for $K=2$. We invert the shell measures themselves and account separately for radius zero.

## 2. A deterministic grid and many attached circuits

Take integers $t\ge t_0$ with $R/t$ sufficiently large. All numerical cutoffs in this proof can be fixed; take $t_0$ sufficiently large for the RSW constructions below. Use **all** boxes $B_t(z)$ with centers $z\in(3t\mathbb Z)^2$ contained in
$$
                        R/8\le |x|\le7R/8 .
$$
In each box look for an open circuit in $t/2\le |x-z|\le t$ surrounding the center. A circuit means a simple polygon of open sites using lattice edges. If one exists select the outermost; call it attached when it belongs to $\mathcal C$. Write $N$ for the number attached. We claim
$$
          \mathbb P(S_R,\ N<c R/t)\le C R^{-a}e^{-c'R/t}.           \tag{4}
$$

A path from zero to reach layer $R$ first reaches layer $3R/4$ on one of four sides. Up to this first hit it contains a crossing in one of four rectangles such as
$$
          Q=[R/4,R/2]\times[-3R/4,3R/4]
$$
in the first coordinate direction. Use coordinate interchange and simultaneous sign reversal, which preserve this lattice. Large dyadic radii give integer endpoints. We show, with failure probability $C e^{-c'R/t}$ in bits outside $B_{R/10}$, that **every** open crossing cluster of $Q$ has at least $cR/t$ of the selected circuits joined to it by open paths outside $B_{R/10}$. Connections may use sites above $Q$. Since $S_R$ requires the independent reach of layer $\lfloor R/10\rfloor$ from zero, of probability $O(R^{-a})$, this gives (4).

Here is the crossing argument. Consider simple open left-right crossings $r$ of $Q$, meeting the vertical sides just at the endpoints. Trimming a path gives such a crossing. Regard each as a crosscut by extending the horizontal sides of the rectangle outwards half a lattice step in the second coordinate. Say $r$ is a lower representative if there is no distinct such open crossing lying in its closed lower region and touching $r$. This condition, including openness, is determined by sites on and below $r$ in $Q$. Every open cluster in $Q$ crossing left-right has a representative: minimize the area below the crossing within that cluster, noting that a touching open crossing would be in the same cluster.

Different representatives are vertex-disjoint. Indeed if two crossings touch and one has a portion strictly below the other, an excursion below between consecutive contacts can replace the segment of the other joining those contacts. This gives a touching crossing in its closed lower region with strictly smaller area. The same argument uses an initial or final segment if the lower portion extends to a side. If the whole crossing lies weakly below and touches, it itself suffices. More explicitly the replacing arc is simple and has no other contact with the path being modified; when starting at a side it runs to its first contact, and only the suffix of the other path beyond that contact is needed. If one lies weakly above throughout, interchange the paths. Planarity ensures a contact occurs at a vertex. Thus the expected number of representatives is bounded by an absolute constant: the probability of at least $k$ is at most $(1-c_0)^k$ by BK and the RSW lower bound on a closed top-bottom crossing blocking a left-right crossing. Here and below RSW in these coordinates concerns Euclidean parallelograms of fixed geometry and follows by ordinary RSW gluing; bounded lattice offsets are harmless.

Fix one deterministic $r$ and condition on its being a representative. Sites strictly above it, and sites above the top of $Q$, remain independent and fair. Select first-coordinate values $x_i$ in $3t\mathbb Z$ across the middle half of the width, spaced $60t$ apart. There are $\gtrsim R/t$ choices when $R/t$ is large. For each choose a highest vertex $v_i$ of $r$ in the strip $|x-x_i|\le 2t$, writing its second coordinate $y_i$. Such a vertex exists since steps have first coordinate at most one. Choose the smallest multiple of $3t$ at least $y_i+2t$ as the second coordinate of the box center $z_i$, whose first coordinate is $x_i$. Then the box $B_t(z_i)$ is wholly above $r$: in its columns it is strictly above all path vertices, and the vertical ray upwards misses every path edge there. It belongs to the deterministic grid specified above since $R/t$ is large.

In the fresh region of the wider strip $|x-x_i|\le 20t$ there is probability bounded below of a circuit as required in $B_t(z_i)$ connected to $r$. To verify this even for a peak that is just one site, consider independent colors on the **full** strip. Require an open circuit around $v_i$ in the box annulus of radii $9t,11t$, the smaller circuit around $z_i$ in its prescribed annulus, and a connection from inside the smaller to beyond the larger. These events can all be imposed inside $v_i+B_{16t}$. For example use slightly narrower circuit annuli and a long open rectangle crossing from the center column of the smaller box to first coordinate $(v_i)_1+14t$ in a band of height $t/4$ centered vertically at $z_i$. The starting tile is inside the small circuit, the end outside the large one and both circuits are hit. RSW and Harris give a fixed positive probability. The large circuit must intersect $r$ because it surrounds $v_i$ and the endpoints of $r$ are farther away. The small circuit lies entirely in the upper region, and the joined open path from it to $r$, stopped at first contact, stays strictly above $r$ until that contact. In fact the wider strip is away from the vertical sides, and passage to the lower region there requires crossing $r$. Thus the full-strip event implies a test of just the fresh upper sites, with the vertices of $r$ declared open. Replacing the small circuit by the outermost in the box preserves attachment, since the connecting path goes from it to outside the box. The construction uses only sites outside $B_{R/10}$.

These tests use disjoint strips for distinct $i$. Conditional on $r$ being a representative, a binomial lower-tail bound therefore gives failure probability $\le C e^{-c'R/t}$ for seeing at least $cR/t$ of these attachments. Sum over $r$, using the bounded expected number of representatives. This proves (4). The use of representatives is **only** to bound a probability. No representative or strip exploration will be conditioned on in the Fourier argument.

## 3. The mass inside one circuit

Fix a deterministic possible circuit $\Gamma$ as in §2, with center translated to zero. Regard $\Gamma$ as open and put independent critical bits at the sites of its strict interior. Write $X$ for the number of those sites connected to $\Gamma$ by an open path. We prove there are constants $0<b<B<\infty$, $c>0$ such that there is a coupling of $X$ with a variable $X'$ whose law is dominated by $C$ times that of $X$, satisfying
$$
                    \mathbb P(b t^d\le X-X'\le B t^d)\ge c.         \tag{5}
$$

Use the same bits outside $B_{t/4}$ for the two configurations. Inside that box use the ordinary law for the first, and the law conditioned on a closed circuit surrounding zero in $t/8\le |x|\le t/4$ for the second, coupling the latter below the former. This is possible by Harris and stochastic domination on a finite ordered set, and the density of the second law is bounded by RSW. Take $X'$ to be its connected mass. No vertex of $B_{t/20}$ contributes to $X'$.

With uniformly positive probability at least $b t^d$ vertices of $B_{t/20}$ contribute to $X$. Indeed in full-plane product percolation count sites there having an arm to distance $3t$ from themselves. Their expectation is comparable to $t^{2-a}$ by ONE-ARM and norm comparison. Their second moment is $O(t^{4-2a})$: for distinct sites at distance $l$ impose disjoint arms to $l/4$ around each, costing at most $C (1+l)^{-2a}$, and sum; diagonal terms are immediate. By the second moment bound we have the claim in the plane, and each of these arms must hit $\Gamma$ before reaching that distance. Up to first contact it uses only the interior, so the lower bound applies to $X$. Monotonicity now gives the same lower bound for $X-X'$.

For the upper cutoff in (5) it is not necessary that the mean mass of a very rough wired boundary be small. Instead,
$$
                            \mathbb E(X-X')\le C t^d .              \tag{6}
$$
For a site counted only in $X$, take a first-configuration open path to its first contact with $\Gamma$. It must visit $B_{t/4}$, since otherwise that path would still work. Its portion strictly before contact thus visits the central box and also a site at distance at least $t/2-1$ from the center. One of these is at distance at least $t/10$ from its starting point for $t$ large. This gives a necessary arm in independent interior bits, **not** using the forced boundary. Its probability is $O(t^{-a})$, by comparison with unrestricted product bits. Summing over $O(t^2)$ sites gives (6). Markov's inequality with $B$ sufficiently large proves (5).

Choose a fixed small $\alpha>0$ with $B\alpha^d<\pi$. If
$$
                 (\alpha/2)^d\le|\theta|t^d\le\alpha^d ,
$$
then (5) gives a uniform positive lower bound on $\mathbb E|e^{i\theta X}-e^{i\theta X'}|^2$. By subtracting $\mathbb E e^{i\theta X}$ from both exponentials and using the bounded density, this expectation is at most $2(1+C)(1-|\mathbb E e^{i\theta X}|^2)$. Thus
$$
                        |\mathbb E e^{i\theta X}|\le 1-c_1.         \tag{7}
$$
For $0<|\theta|\le(\alpha/(2t_0))^d$ take $t=\lfloor\alpha |\theta|^{-1/d}\rfloor$ to apply this. For $(\alpha/(2t_0))^d<|\theta|\le\pi$ take instead the fixed integer $t=t_0$. In this case $X$ has two consecutive possible integer values of uniformly positive probability: all interior sites open, or all except the center open. Indeed each other site can follow a ray along a lattice direction away from zero until it hits $\Gamma$, and there are boundedly many interior sites. For independent copies the squared phase difference therefore has a fixed positive lower bound in expectation throughout this frequency range, including $\pi$. This proves (7), with a possibly smaller $c_1$, without any omitted residue classes.

## 4. Independent interiors and inversion

Fix $\theta\ne0$, $|\theta|\le\pi$, and take $t$ as just specified, so $t\asymp|\theta|^{-1/d}$. If $R/t$ is bounded the claim (3) follows by increasing its constant. Otherwise take the grid of §2. In every successful circuit box determine the outermost circuit and reveal everything except its strict interior; on failure reveal the whole box. Reveal all other sites as well (it suffices to work out to layer $2R$). These records leave the strict interiors mutually independent, with product bits. To recall the outermost property, the exterior envelope of intersecting surrounding open polygons again gives a surrounding open polygon. If the exterior trace has a pinch, take the simple surrounding cycle, or equivalently successively replace boundary arcs by excursions on the outer side. A proposed outermost circuit can be enlarged if and only if there is a surrounding circuit farther out, or an exterior excursion enlarging it; a competing polygon with edges inside and outside would give such an excursion. Thus its selection is determined on and outside it. Distinct boxes have disjoint sites.

Both $S_R$ and the set of attached circuits are determined by the records. Paths between exterior sites may be rerouted around any hidden interior using the known open circuit, with no loss of connectivity; zero and the two tested layers are outside every box. On $S_R$ the mass $V$ is therefore a known integer plus the sum of the independent $X$'s in attached circuits, and no other hidden sites contribute. In particular this statement conditions neither on a chosen crossing path nor on an additional event about the hidden masses.

Equations (7), (4) and $\mathbb P(S_R)\lesssim R^{-a}$ now give
$$
 |\phi_R(\theta)|\le \mathbb E[\mathbf1_{S_R}(1-c_1)^N]
                            \lesssim R^{-a} e^{-c_2 R/t},
$$
proving (3).

Let $p_R(n)=\mathbb P(S_R,V=n)$ and $M=R^d$. Fourier inversion on the integers gives, for every fixed $j\ge0$,
$$
 \sup_n|\Delta^j p_R(n)|
 \le C R^{-a}\int_0^\pi \theta^j e^{-c R\theta^{1/d}}\,d\theta
 \le C_j R^{-a} M^{-1-j}.                                         \tag{8}
$$
Here $\Delta^j$ multiplies the inverse integrand by $(e^{-i\theta}-1)^j$. It is the mass itself, not a tail transform divided by a vanishing factor, that is inverted.

## 5. Summation on all radius scales

For every integer $k\ge1$, by VOLUME (2) for $K=2$,
$$
        \sum_{l\ge n}p_R(l)\le C_k R^{-a}(M/n)^k,\qquad n\ge1.     \tag{9}
$$
We explain why no lattice factor is lost in using this on the small shells. Write $G=C_1 R^{-a}M^{-2}$ for the first-difference bound in (8). If $p_R(l)=z>0$ with $l\ge n$, at least $z/(2G)$ consecutive terms starting at $l$ are at least $z/2$ (count the starting term). Therefore
$$
          \sup_{l\ge n}p_R(l)\le C_k R^{-a}M^{-1}(M/n)^{k/2}.       \tag{10}
$$

For any bounded real sequence $f$ on the integers $\ge n$ put $D_i=\sup_{l\ge n}|\Delta^i f(l)|$. For $j\ge1$ the elementary interpolation estimate
$$
                       D_j\le C_j D_0^{1/(j+1)}D_{j+1}^{j/(j+1)}  \tag{11}
$$
holds. Indeed for integer $H\ge1$,
$$
      \binom{m}{i}=\frac{m(m-1)\cdots(m-i+1)}{i!},\qquad
      f(l+m)=\sum_{i=0}^j\binom mi\Delta^i f(l)
                            +O_j(m^{j+1}D_{j+1}),\quad m\ge0,
$$
by successive summation of differences. Take the $j$th finite difference at $m=0$ with step $H$, using $m=0,H,\ldots,jH$. All lower-degree terms vanish and the leading term gives $H^j\Delta^j f(l)$. Thus $D_j\lesssim_j H^{-j}D_0+H D_{j+1}$. Use $H$ comparable to $(D_0/D_{j+1})^{1/(j+1)}$ when this is at least one, otherwise $D_j\le2^j D_0$ suffices; handle zero norms by taking limits.

Combining (8), (10), (11), for any $L>0$ we have
$$
    |\Delta^j p_R(n)|\le C_{j,L} R^{-a} M^{-1-j}
                                    \min\{1,(M/n)^L\}              \tag{12}
$$
by taking $k\ge 2(j+1)L$. This includes $j=0$. Sum over dyadic $R$, splitting at $M=n$ and taking $L>1+j+\zeta$. Since $R^{-a}=M^{-\zeta}$, both geometric sums are bounded by $C_j n^{-1-j-\zeta}$. The radius-zero clusters have volume at most one and the cluster is finite almost surely. Consequently for all $j\ge0$,
$$
     |\Delta^j\mathbb P(V=n)|\le C_j n^{-1-j-\zeta},\qquad n\ge2.  \tag{13}
$$

## 6. Passing from the tail to local equivalents

Put $F(n)=\mathbb P(V\ge n)$. VOLUME (1) supplies (1) here for $j=0$. For $j\ge1$ and integer $H\ge1$ define $\Delta_H f(n)=f(n+H)-f(n)$. Then
$$
   H^{-j}\Delta_H^j F(n)
       = H^{-j}\sum_{0\le i_1,\ldots,i_j<H}
                          \Delta^j F(n+i_1+\cdots+i_j).
$$
The right side differs from $\Delta^j F(n)$ by at most $C_j H n^{-1-j-\zeta}$ by (13) and $\Delta F(n)=-\mathbb P(V=n)$. Take $H=\lfloor\varepsilon n\rfloor$ for fixed $\varepsilon>0$. After multiplication by $n^{j+\zeta}$, the left side converges by the tail equivalent to
$$
              c_V\varepsilon^{-j}\sum_{i=0}^j
                    (-1)^{j-i}\binom ji(1+i\varepsilon)^{-\zeta}.
$$
The normalized error is $O_j(\varepsilon)$. Letting $\varepsilon\downarrow0$ gives $c_V(-1)^j(\zeta)_j$, as claimed.
