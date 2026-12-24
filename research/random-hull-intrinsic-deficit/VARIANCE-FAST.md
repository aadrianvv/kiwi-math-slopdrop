# Sharp fast variance powers for intrinsic volumes of random hulls

Research manuscript. This is a companion to the [projection-mixture variance formula](VARIANCE.md) and the [fast mean-deficit construction](FAST.md). We find a change of behavior at $2j=d+1$. Beyond it, smooth bodies of everywhere positive curvature no longer realize even the fastest variance **power**.

## 1. Result and scope

Let $d\ge2$, $1\le j<d$, $k=d-j$, and put
$$
         \alpha=1+\frac{2}{1+\min(d,\,2k+1)},\qquad t=1/n .
$$
Write $K$ for a convex body, $\mu$ for normalized Lebesgue measure on $K$, and assume a sampling law $\nu$ satisfying $b^{-1}\mu\le\nu\le b\mu$, $b\ge1$. Let $P_n$ be the convex hull either of $n$ iid samples from $\nu$ or of a Poisson process with intensity $n\nu$. Set $V_j(\varnothing)=0$ and
$$
                 \mathcal V_j(K,n)=
                 \frac{\operatorname{Var}V_j(P_n)}{V_j(K)^2}.
$$

**Theorem.** For $B\subset K\subset RB$, where $B$ is the unit ball and $R$ is fixed, uniformly over both sampling models and the indicated laws, for sufficiently large $n$,
$$
                          \mathcal V_j(K,n)\gtrsim_{d,R,b} t^\alpha .
 \tag{1}
$$
If $2j\le d+1$ the order is attained up to constant factors by the ball. If $2j>d+1$ there is a **single fixed** $B\subset K\subset2B$ for the given $d,j$ such that on the whole sequence
$$
        \mathcal V_j(K,n)
        \ \lesssim_{d,b}\ t^{1+1/(k+1)}
            \exp\!\big(C_d\sqrt{\log n\,\log\log n}\big) .
 \tag{2}
$$
Examples attaining the corresponding fast power are dense in Hausdorff distance, allowing body-dependent constants. Thus the power is sharp for fixed bodies, and for the infimum over $B\subset K\subset 2B$ with $K$ allowed to vary. For an arbitrary individual body (1) holds with its own constant by translation and scaling. No universal lower constant independent of eccentricity is claimed. In the second range we do not know a matching constant-factor bound. These statements concern **variance**, not higher centered moments, sampling on the boundary or the floating body.

For uniform iid sampling [Bárány–Fodor–Vígh, Theorems 1–2](https://www.renyi.hu/~barany/cikkek/123.pdf#page=3) proved order $t^{1+2/(d+1)}$ on balls and $C^2_+$ bodies. [Böröczky–Fodor–Reitzner–Vígh, Theorem 1.2](https://www.renyi.hu/~carlos/meaninrandom.pdf#page=3) treated mean width under a rolling-ball hypothesis. Fixed polytopes have relative variance order $t^{2/(k+1)}$, also the slow extreme, by [VARIANCE, Theorem B](VARIANCE.md). These are distinct from the arbitrary-body results on **volume** and face counts in [Bárány's survey, §10, in particular (10.7)](https://www.renyi.hu/~barany/cikkek/113.pdf#page=12). Likewise the classical Schütt–Werner floating-body and [Schütt random-polytope](https://arxiv.org/pdf/math/9302210#page=2) formulas concern volume loss and expected volume loss, respectively; see [Besau–Ludwig–Werner, (1)–(2)](https://arxiv.org/pdf/1611.04132#page=1). No separate resolution of a named variance conjecture is asserted here.

The proof has three steps. A cap-by-cap variance formula assigns a weight to the $k$ thinnest tangent axes. Contact pairs with $m$ prescribed primal coordinates yield a family of lower bounds. For the high indices we use the normal subdivision in FAST at a **different rank**, together with a local polyhedral entropy estimate and an extra dimension drop whenever more cap axes than expected are wide.

## 2. An economical cap sum

Write $h_K$ for the support function and $C(u,H)=\{x\in K:h_K(u)-u\cdot x\le H\}$ for a cap with unit normal $u$ and height $H$. A core is the concentric half of a John ellipsoid. For each $u$ use the unique height of mass $t$ under $\mu$. Choose a maximal collection $\mathcal C$ of such caps with disjoint cores, necessarily finite. This is a version of economical cap covering; see [Bárány's survey, §7](https://www.renyi.hu/~barany/cikkek/113.pdf#page=7) and [VARIANCE, §§2–3](VARIANCE.md). All constants in this section may depend on $d,R,b$.

For $C=C(u,H)$ let $w_1\le\cdots\le w_{d-1}$ be the semiaxes of a John ellipsoid of its base $K\cap\{u\cdot x=h_K(u)-H\}$, with corresponding orthonormal tangent vectors $e_i$. We have
$$
 c t\le H\le C_d' R\, t^{1/d},\qquad
 cH\le w_1\le w_{d-1}\le R,\qquad
                   t\asymp H\prod_{i=1}^{d-1} w_i .
 \tag{3}
$$
Indeed a cap of height $H$ contains a copy of $K$ scaled by $H/(2R)$ about a support point, and sections are bounded. Thus $H<1/2$ for large $n$. Joining a support point to the central unit disk in $u^\perp$ puts a disk of radius at least $H/R$ in the base, and John containment gives the lower bound on $w_1$. Every cap point moves a distance $O_R(H)$ to the base by interpolation toward zero. Consequently $C$ lies in a rectangular box of side lengths $O(w_i)$ along $e_i$ and $H$ along $u$. The cone joining the base to a support point gives the reverse volume bound. Fixed height enlargements have the same box bounds up to constants by homothety about a support point.

Define the weight
$$
                        q(C)= t\prod_{i=1}^k \frac{H}{w_i^2}.
$$
We claim
$$
                 \boxed{\displaystyle
                   \mathcal V_j(K,n)\asymp\sum_{C\in\mathcal C} q(C)^2 .}
 \tag{4}
$$

Here are the inputs from [VARIANCE](VARIANCE.md). For a Haar $j$-plane $E$ with orthogonal projection $\pi_E$, take $A_s^E(x)$ to be the $j$-volume of the union of $\pi_E C'$ over caps $C'$ of mass at most $s$ that contain $x$ and have normal in $E$. Let $A_s$ denote its Haar average. By Theorem A there and Cauchy–Kubota,
$$
                    \mathcal V_j(K,n)\asymp t^{-1}\|A_t\|_2^2,
$$
since $V_j(K)\asymp1$. Norms here are for $\mu$. Equations (5) and (11) there imply $\|A_{Lt}\|_2\lesssim_L\|A_t\|_2$ for any fixed $L\ge1$: average (11) over $E$ and apply the full common-cap operator bound (5). Denote that operator by $\mathcal R_s$, so $\mathcal R_s g(x)$ is $1/s$ times the integral of $g$ over all points sharing some cap of mass at most $s$ with $x$.

For the lower bound in (4), let $E$ be a graph from $\operatorname{span}(u,e_{k+1},\ldots,e_{d-1})$ to $\operatorname{span}(e_1,\ldots,e_k)$ with bounded coefficients of absolute value at most one. Require also that $u$ be sent to $z$ with $|z\cdot e_i|\le c_0 H/w_i$, $i\le k$, for a sufficiently small fixed $c_0$. This family has Haar probability at least a constant times $\prod_{i\le k} H/w_i$ by the positive smooth density of Haar measure in a bounded graph chart. With $x_0$ a support point of normal $u$, we have $|z\cdot(y-x_0)|\le H/4$ on $C$ by the box bounds. For deficit $D=h_K(u)-u\cdot y>H$, interpolation toward $x_0$ gives $|z\cdot(y-x_0)|\le D/4$. Thus the cut $(u+z)\cdot(y-x_0)\ge-5H/4$ contains $C$ and is contained in $C(u,2H)$, so has mass at most $2^d t$. Moreover
$$
                  |\pi_E C|_j\gtrsim t/\prod_{i\le k}w_i .
$$
Indeed every fiber projects with Jacobian bounded below onto the first $k$ tangent coordinates since $E^\perp$ is also a graph of bounded norm over them. Use their box bounds and integrate the fibers. Therefore $A_{2^d t}(x)\gtrsim q(C)$ for $x$ in the core. The cores are disjoint with mass $\gtrsim t$, proving this half of (4).

For the reverse direction, every cap of mass $t$ has a core meeting that of a selected $C$. The two caps then lie in bounded dilates of each other about their John centers, by [VARIANCE (7)](VARIANCE.md) applied in both directions. In particular both have comparable minimum width, hence comparable height by (3) and the inscribed homothetic copy of $K$. The new cap is contained in $\widehat C=C(u,LH)$ for a common constant $L$, and its normal $v$ satisfies
$$
                    |v\cdot e_i|\lesssim H/w_i,\quad 1\le i\le d-1,
 \tag{5}
$$
by applying the reverse containment to the base ellipsoid of $C$. Smaller caps can first be expanded to mass $t$ without changing the normal.

For clarity, if $a_1\ge\cdots\ge a_{d-1}>0$ are $H/w_i$, bounded above by a constant, the set in (5) on $S^{d-1}$ can be covered with at most
$$
                  C\prod_{i=1}^{d-1}\max(1,a_i/\xi)
 \tag{6}
$$
balls of radius $\xi$ for $0<\xi\le1$. Use coordinate patches where a largest absolute component of $v$ has fixed index and sign; the remaining coordinates give a uniformly Lipschitz graph there. If one drops a tangent coordinate rather than the $u$ coordinate, its allowed width is bounded below by a constant, so substituting the $u$ coordinate costs only a constant. The probability that a Haar $j$-plane comes within $\xi$ of a fixed unit vector is at most $C_d\xi^k$, by the uniform sphere distribution. Taking $\xi=\min(1,a_k)$ in (6) bounds the probability of meeting (5) by $C\prod_{i\le k} a_i$. Whenever $E$ contains such a $v$, the width of $\widehat C$ along $v$ is $O(H)$, while the volume of its projection to the other $j-1$ directions is $O(\prod_{i>k}w_i)$ by the box bounds (use the largest $j-1$ singular values of the diagonal box map). Thus
$$
                      A_t(x)\lesssim
                      \sum_{C\in\mathcal C}q(C)\mathbf1_{\widehat C}(x).
$$
The sum is bounded by a constant times $\mathcal R_{L^d t}(\sum_C q(C)\mathbf1_{\mathrm{core}(C)})(x)$, by the mass of each core and of its enlarged cap. The operator bound and disjointness give (4).

## 3. Contact flags and the lower bound

Fix $0\le m\le j-1$, put $D=d-m$, and set
$$
       W=\prod_{i=D}^{d-1} w_i,\qquad
       U(C)= W\prod_{i=1}^{D-1}(H/w_i)\asymp H^D W^2/t .
$$
Empty products are one. We claim
$$
                              \sum_{C\in\mathcal C} U(C)\gtrsim1 .
 \tag{7}
$$
Fix an $m$-plane $F$. Prescribe $a\in F$ with $|a|\le1/2$ and a unit vector $\theta\in F^\perp$. Maximize $\theta\cdot y$ in the slice $\pi_F y=a$ of $K$. A maximizing point $y$ has a support normal $v$ with $\pi_{F^\perp}v/|\pi_{F^\perp}v|=\theta$ and $|\pi_{F^\perp}v|\gtrsim_R1$. Indeed the slice maximum is a concave function of $a$, bounded by $R$ in absolute value on the unit ball; use a supergradient at $a$, bounded in norm by $4R$, to lift the support. For $m=0$ just take $v=\theta$.

The mass-$t$ cap in this normal is covered as in §2. For the corresponding selected $C$, necessarily $a\in\pi_F\widehat C$, of $m$-volume at most $C' W$. Also $v$ satisfies (5). Its indicated normalized projection ranges over a subset of the unit sphere in $F^\perp$ of surface measure $O(\prod_{i=1}^{D-1} H/w_i)$: use (6) at $\xi=\min(1,H/w_{D-1})$ and the Lipschitz bound for normalization away from zero. The product measure of all prescribed pairs is bounded below, giving (7), with unit point mass in the trivial first factor when $m=0$.

Since $k\le D-1$, the product of the $k$ smallest widths is at most $(\prod_{i=1}^{D-1}w_i)^{k/(D-1)}$. Hence for $\sigma_D=k(D+1)/(D(D-1))$,
$$
 \begin{aligned}
             q(C)&\gtrsim
             t^{1-2k/(D-1)} H^{k(D+1)/(D-1)} W^{2k/(D-1)}\\
             &\asymp t^{1-k/D} U(C)^{\sigma_D}
                                 W^{-2k/(D(D-1))}
              \gtrsim t^{1-k/D} U(C)^{\sigma_D}.
 \end{aligned} \tag{8}
$$

If $d\le2k+1$ take $m=0$, so $2\sigma_d\ge1$. The number $N$ of caps satisfies $N\lesssim t^{-(d-1)/(d+1)}$ by disjointness of the cores in the wet part and the [Bárány–Larman wet volume bound, survey Theorem 6.3](https://www.renyi.hu/~barany/cikkek/113.pdf#page=6). By (4), (7), (8) and convexity,
$$
           \mathcal V_j(K,n)
              \gtrsim t^{2-2k/d}N^{1-2\sigma_d}
              \gtrsim t^{1+2/(d+1)} .
$$
For a body $Q+\epsilon B$ with fixed $\epsilon>0$ and $Q$ compact convex, a ball of radius $\epsilon$ is tangent inside the body at each normal. Hence $w_1\gtrsim_\epsilon\sqrt H$ for small $H$, so $q(C)\lesssim_\epsilon t$ and (4) with the same bound on $N$ proves the matching upper order. This includes the ball and yields density (after rescaling as necessary).

If $d\ge2k+2$ take $m=d-2k-2$, so $D=2k+2$ and $2\sigma_D<1$. Then $\sum U(C)^{2\sigma_D}\ge(\sum U(C))^{2\sigma_D}$. Thus (4), (7), (8) give
$$
                        \mathcal V_j(K,n)\gtrsim t^{2-2k/D}
                                     =t^{1+1/(k+1)} .
$$
This proves (1).

## 4. The high-index body and its local structure

For the rest of the upper bound let $d\ge2k+2$, set $r=d-2k-1\ge1$ and $\gamma_*=k/(k+1)$. Use [FAST, §3](FAST.md) with **rank $f=r$**, i.e. with its auxiliary projection dimension $r+1$ and auxiliary codimension $2k$. Its patch cost exponent is $2k+\gamma_*$, exactly the one needed here. For clarity we recall the data and give the further estimates we use. Constants in the construction can also depend on an initial fixed polytope $Q$ containing zero, taken to be $\{0\}$ for the stated sandwich. Write $F_A(u)$ for the support face of a compact convex set $A$.

The construction has
$$
  B_0=1,\quad B_i=\exp[-i^2\log(i+1)],\quad c_i=B_{i-1}-B_i,\quad
  S_i=Q+\sum_{\ell=1}^i c_\ell P_\ell,\qquad
  K=Q+\sum_{\ell\ge1} c_\ell P_\ell .
$$
Thus $S_0=Q$, $B\subset P_i\subset 2B$, $Q+B\subset K\subset Q+2B$. Put $T_i=\sum_{\ell>i}c_\ell P_\ell$, so $K=S_i+T_i$. There are nested closed normal sets $U_i\subset S^{d-1}$, initially a finite union of great $2k$-spheres, and $\dim F_{S_i}(u)<r$ off $U_i$. Distances are chordal. At stage $i\ge1$ use the centers $s\in D_i$ of FAST, with
$$
                   L_s=\operatorname{dist}(s,U_{i-1}),\qquad
                   \eta=1/1000 .
$$
The balls of radii $8\eta L_s$ cover the complement of $U_{i-1}$, and those of radii $\eta L_s$ are disjoint. At each center the new patches for $U_i$ lie in its covering ball and on at most $C(i+1)^r$ great $2k$-spheres. By the disjoint-ball estimate and cost recursion of FAST §3.3,
$$
                    \sum_{s\in D_i} L_s^{\,2k+\gamma_*}
                              \le \exp(C i\log(i+1)).
 \tag{9}
$$

In the slightly larger ball $|u-s|\le20\eta L_s$, all support faces of $S_i$ are convex hulls of points from a single list $\mathcal P_s\subset S_i$ of size at most $C^{i+1}$. Indeed for each $\ell\le i$, $L_s\le\operatorname{dist}(s,U_{\ell-1})=:L'$. As in FAST §3.2, any active center at an extreme point of $F_{P_\ell}(u)$ lies within $40\eta L'$ of $s$: the radial direction $w$ of the point and the active center each cost at most $3\eta\operatorname{dist}(w,U_{\ell-1})$ in the two successive steps from $u$, with $\operatorname{dist}(w,U_{\ell-1})\le(1+20\eta)L'/(1-3\eta)$. Packing leaves a bounded number of centers at that level. Take the possible extreme points determined by their equations, retaining only points in $P_\ell$, and form sums using the vertices of $Q$. The same finite-list property holds for $S_{i-1}$ there. In particular on this enlarged ball the normals of faces of $S_i$ of dimension at least $l$ are contained in at most $C^{i+1}$ great spheres of dimension $d-1-l$, by choosing $l$ independent differences from the list, changing $C$ as needed.

We need a two-sided quadratic control of the tails. For every $v\in U_i$, with $\rho=B_i$,
$$
            \rho B\ \subset\ T_i\ \subset\
                           \rho\big(-v+2B\big) .
 \tag{10}
$$
In fact for $\ell>i$ the radial bound in FAST §3.1 gives, for $x\in P_\ell$ of norm at least one and $w=x/|x|$,
$$
        |x|\le (1-(3\eta)^2|w-v|^2/2)^{-1}.
$$
Thus $|x|^2-1\le\frac12|x-v|^2$, using $|w-v|\le|x-v|$ and $\eta=1/1000$. This inequality is equivalent to $|x+v|\le2$, and is automatic for $|x|\le1$. Sum the inclusions to get (10). In particular at any unit $u$,
$$
                 0\le h_{T_i}(u)-\rho u\cdot v
                                 \le \rho |u-v|^2 .
 \tag{11}
$$
Moreover if $y\in T_i$ and $h_{T_i}(u)-u\cdot y\le H$, then
$$
                      |y-\rho v|\lesssim \sqrt{\rho H}+\rho |u-v|.
 \tag{12}
$$
Indeed (10) gives $|y-\rho v|^2\le4\rho(\rho-v\cdot y)$, and the last parenthesis is at most $H+|u-v||y-\rho v|$.

We record a simple way to detect a large face even in a very poorly conditioned finite list. Suppose that a cap $C_A(u,H)$ of a compact convex $A$ projects onto a set containing an $l$-ball of radius $w>0$ on a subspace $F\subset u^\perp$. At every point of the concentric half ball, the maximum height in direction $u$ on the fiber ranges between $h_A(u)-H$ and $h_A(u)$, and admits a supergradient of norm at most $2H/w$, by the same comparison on the full ball. Thus some point above each such base point lies in a support face of $A$ with unit normal within $4H/w$ of $u$ (subtract the supergradient and normalize). If all faces for those normals are drawn from a finite vertex list, at least one must have dimension at least $l$: finitely many lower-dimensional projections cannot cover that half ball.

## 5. Counting caps by scale and by wide axes

Bin all heights in $\mathcal C$ dyadically as $a\le H<2a$, so there are $O(\log n)$ bins and $a\gtrsim t$ by (3). For each cap in such a bin choose the **first** $i\ge0$ with
$$
                 B_i\,\operatorname{dist}(u,U_i)^2\le a/8 .
 \tag{13}
$$
There is always such an index since distances are at most two. It satisfies
$$
                       i\le C\sqrt{\log n/\log\log n}
 \tag{14}
$$
for all large $n$, since by this index $B_i\le a/32$ if $C$ is large enough. Write
$$
                        \rho=B_i,\qquad \delta=\sqrt{a/\rho}.
$$
For $i\ge1$ assign the normal to a covering ball about some $s\in D_i$, and put $L=L_s$. The preceding distance to $U_{i-1}$ is comparable to $L$, since $|u-s|\le8\eta L$. In particular
$$
             a\lesssim B_{i-1}L^2,\qquad
             \delta/L\lesssim\sqrt{B_{i-1}/B_i}
                         \le\exp(Ci\log(i+1)).
 \tag{15}
$$
For $i=0$ simply use $L=1$, one group for the whole sphere, and the vertex list of $Q$. Below write $\Lambda_i=\exp(C(i+1)\log(i+2))$ with $C$ allowed to increase from line to line. In particular fixed powers of $1+\delta/L$ and, for $i\ge1$, of $B_{i-1}/B_i$ are absorbed by $\Lambda_i$. We do not assume $\delta$ small compared to $L$.

### 5.1. Width estimates

For all caps so grouped,
$$
              w_1\gtrsim \rho\delta,\qquad
              w_{2k+1}\le\Lambda_i\rho L .
 \tag{16}
$$
For the first bound, choose $v\in U_i$ nearest to $u$. Equations (11), (13) give $h_{T_i}(u)-\rho\le a/8$. Joining a support point of $S_i$ to the summand $\rho B\subset T_i$ places a translated ball in $K$ with this small support deficit. If $H\le\rho$ its section at the cap base contains a disk of radius $\gtrsim\sqrt{\rho a}=\rho\delta$. Use John containment. For $H>\rho$ use (3).

The second bound is automatic for $i=0$. For $i\ge1$, applying (12) at index $i-1$ and (15) shows that the points of the cap of $T_{i-1}$ at $u$ of height $H$ lie within $C B_{i-1}L$ of one point. Every cap point of $K$ splits into points of the corresponding height-$H$ caps of $S_{i-1}$ and $T_{i-1}$, by additivity of support functions. Project onto the $r$ widest tangent axes. The cap of $K$ projects onto a set containing an $r$-ball of radius $w_{2k+1}$, by its base ellipsoid. Hence the projection of the cap of $S_{i-1}$ contains a translated ball of radius $w_{2k+1}-C B_{i-1}L$ if positive: subtract the possible support error in every direction and use convexity. If $w_{2k+1}$ exceeded a sufficiently large constant times $B_{i-1}L$, the face detection argument in §4 and $H\lesssim B_{i-1}L^2$ would give a face of $S_{i-1}$ of dimension at least $r$ within $\eta L$ of $u$, using the finite list there. Those normals are disjoint from $U_{i-1}$, a contradiction. This proves (16).

Set $\tau=\min(\delta,L)$ and let $l$ be the number of tangent widths strictly larger than $C_*a/\tau$, where $C_*$ is a sufficiently large fixed constant. Put
$$
                         m=\max(r,l),\qquad z=d-1-m ,
                 \qquad 0\le z\le 2k .
$$
If $l>r$ a face of $S_i$ of dimension at least $l$ occurs at a normal within $\eta\tau$ of $u$. Indeed (12), (13) confine the cap in $T_i$ to a ball of radius $C\rho\delta\le C a/\tau$. Use the projection on the $l$ widest axes and face detection just as above, choosing $C_*$ large enough. This argument includes $i=0$, with $S_0=Q$.

The $z$ smallest widths are all at most $C_*a/\tau\le\Lambda_i\rho\delta$. Of the $2k+1$ smallest, all others are bounded by $\Lambda_i\rho L$ by (16), and the remaining $r-1$ are bounded absolutely for this body. Consequently (3), (16) imply
$$
               t\le\Lambda_i\,\rho^{2k+2}
                                  L^{2k+1-z}\delta^{z+2},
               \qquad q(C)\lesssim t\rho^{-k}.
 \tag{17}
$$

### 5.2. The number in each group

For fixed $a,i,s,z$ (omit $s$ at $i=0$) the number of selected caps in the group is at most
$$
                     \Lambda_i(1+\log n)^{C_d}
                                   (L/\delta)^z .
 \tag{18}
$$

First cover the eligible normals by balls of radius $\epsilon=c\tau$ with $c=\eta/100$, centered at eligible normals, using at most $\Lambda_i(L/\delta)^z$ balls. If $\delta\ge L/100$ a bounded number suffices by the group diameter bound, and (15) absorbs a possible factor $(\delta/L)^z$. Suppose then that $\delta<L/100$. When $l>r$, the extra face just detected puts the normals within $\eta\delta$ of one of at most $C^{i+1}$ great $z$-spheres by the local list in §4. When $l\le r$, we have $z=2k$ and (13) puts them within $\delta$ of $U_i$. At $i=0$ this is a fixed finite union of great $2k$-spheres. Otherwise a nearest point cannot be on $U_{i-1}$ since its distance from $u$ is less than $L/100$. It must belong to a new patch at a center $s'$. The distance of that point from $U_{i-1}$ is comparable to $L$, so $L_{s'}\asymp L$ and $|s'-s|=O(L)$. Only boundedly many such centers exist by disjoint-ball packing, giving at most $C(i+1)^r$ relevant great $2k$-spheres. In either case a $\delta$-neighborhood of a great $z$-sphere within the group ball is covered by $O((L/\delta)^z)$ balls of radius $c\delta$: cover the sphere portion by a $\delta$-net, then each enlarged ball by a bounded number of smaller balls, re-centering at eligible points with a constant adjustment of the net radii. This includes $z=0$.

On the eightfold enlargement of any of the covering balls, $h_{S_i}$ is the maximum of a fixed list of at most $C^{i+1}$ linear functions by §4. For its center $u_0$ use a nearest $v_0\in U_i$. Every unit vector $u'$ in that enlargement has $|u'-v_0|\lesssim\delta$ by (13), so (11) gives
$$
                   |h_K(u')-h_{S_i}(u')-\rho u'\cdot v_0|\le C a .
$$
Now apply the [local cap entropy lemma](VARIANCE-ENTROPY.md), translating the list by $\rho v_0$. Its diameter is bounded independently of $i$, and $a\gtrsim 1/n$. Thus at most $C^{i+1}(1+\log n)^{C_d}$ selected caps fall in each covering ball. This proves (18) without any incidence transversality assumption.

## 6. Summation

In the present range $\alpha=1+1/(k+1)$ and $2-\alpha=\gamma_*$. For a group as in (18), combine it with (17) to bound the sum of $q(C)^2$ divided by $t^\alpha$ by
$$
 \begin{aligned}
 &\Lambda_i(1+\log n)^{C_d}\,t^{\gamma_*}\rho^{-2k}(L/\delta)^z\\
 &\qquad\le \Lambda_i(1+\log n)^{C_d}\,
                L^{z+(2k+1-z)\gamma_*}
                            \delta^{(2k-z)/(k+1)}\\
 &\qquad\le \Lambda_i(1+\log n)^{C_d}\, L^{2k+\gamma_*}.
 \end{aligned}
$$
Here the exponent on $\delta$ is nonnegative, and $\delta/L\le\Lambda_i$ by (15) or the $i=0$ convention. The last power of $L$ is precisely summable by (9). There are boundedly many values of $z$, logarithmically many bins and only the levels (14). Thus (4) gives (2). The body for $Q=\{0\}$ lies between $B$ and $2B$. For density take $Q=M Q_*$ for any fixed full-dimensional polytope $Q_*$ containing zero in its interior, then divide the resulting body by $M$. Its distance from $Q_*$ is at most $2/M$, and relative variances are invariant under this scaling with the sampling law pushed forward. Use translations and polytope approximation. $\square$

## 7. Corollary on one generic body

In the Hausdorff space of volume-one convex bodies in $\mathbb R^d$, a dense $G_\delta$ family has, for each $1\le j<d$, exactly the interval
$$
               \left[\frac{2}{d-j+1},
                \ 1+\frac{2}{1+\min(d,\,2(d-j)+1)}\right]
$$
as the set of subsequential limits of $-\log\mathcal V_j(K,n)/\log n$. For each $j$, the same realizing subsequences work for the two models and every fixed comparability bound $b$ (even with varying laws under that bound).

Indeed for fixed $n\ge d+1$ the uniform iid variance is continuous in the body. Use a common bounded region under Hausdorff convergence, the almost everywhere convergence of the indicators of the bodies, and bounded convergence for the first two moments. The variance is positive by sampling in a small ball and alternatively near a full simplex inside the body. The space is complete by Hausdorff completeness for nonempty compact sets and continuity of convex volume. For each rational tolerance and each threshold on $n$, attainment within that tolerance of each given endpoint at some larger $n$ is open and dense: use polytopes for the left endpoint by VARIANCE Theorem B and the dense fast examples for the right, normalizing volumes. Intersect these sets by Baire. The uniform bounds give no limits outside the interval. Successive log rates differ by $o(1)$ since consecutive variances are comparable by [VARIANCE, Theorem A and (5), (11)](VARIANCE.md) and monotonicity of $A_s$ in $s$, so no intermediate limit is skipped. The same theorem compares all stated models and laws within multiplicative constants, proving the common-subsequence assertion.
