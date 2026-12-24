# A full logarithm at the fast intrinsic-volume powers

This supplement to [FAST](FAST.md) and [VARIANCE-FAST](VARIANCE-FAST.md) proves a common deterministic lower bound for economical cap sums. It forces at least one full logarithm of loss relative to the fast power, uniformly even for bodies varying with sample size at bounded eccentricity. We do not assert a matching upper bound in general.

## 1. Results

Write $B$ for the unit ball. Assume $B\subset K\subset R_0B$ in $\mathbb R^d$, $d\ge3$, $R_0$ fixed. Let $\mu$ be the uniform probability on $K$. Take $P_n$ to be the hull of $n$ iid samples from $\nu$ or of a Poisson process of intensity $n\nu$, in either case with $b^{-1}\mu\le\nu\le b\mu$ for fixed $b\ge1$. Use $V_j(\varnothing)=0$. Write $K[t]$ for the points of $K$ at which every closed cap containing the point has $\mu$-mass at least $t$, and put $t=1/n$. Let
$$
       D_j(K,n)=\frac{\|V_j(K)-V_j(P_n)\|_p}{V_j(K)}
       \qquad\text{or}\qquad
       D_j(K,n)=\frac{V_j(K)-V_j(K[t])}{V_j(K)} ,
$$
where $0<p<\infty$ is fixed in the random cases, using the $p$th root of the absolute $p$th moment also for $p<1$. Set $k=d-j$.

**Theorem.** For large $n$, uniformly over these bodies, models and laws:
$$
\begin{aligned}
  D_j(K,n)&\gtrsim_{d,R_0,b,p} n^{-2/(k+2)}\log n
                                 &&(1<j<d),\\
  \frac{\operatorname{Var} V_j(P_n)}{V_j(K)^2}
           &\gtrsim_{d,R_0,b} n^{-1-1/(k+1)}\log n
                                 &&(1\le j<d,\ 2j>d+1).
\end{aligned} \tag{1}
$$
The second line concerns variance only and is not applied to the floating body. For each fixed convex body, translation and scaling allow constants depending on the body. Neither line is an unrestricted-eccentricity lower bound.

The idea is to vary the anchor direction in a family of slices. The slice widths must grow appreciably at logarithmically many dyadic depths on average. At each such depth we prescribe the centroid coordinates of a small cap, discard thin caps by an averaged slice estimate, and charge the remaining flags to disjoint cores. A count in an extra sphere of varying anchor directions is essential to the full logarithm.

## 2. The deterministic bound and its two applications

Use a small parameter $s>0$ and a maximal collection $\mathcal C$ of mass-$s$ caps with disjoint cores, where a core is the concentric half of a John ellipsoid of the full cap. This collection is finite by the core masses. For $C_i\in\mathcal C$ let $H_i$ be its height, $w_1\le\cdots\le w_{d-1}$ its base John ellipsoid semiaxes (suppressing $i$), and
$$
       W_a=\prod_{l=d-a}^{d-1}w_l,\qquad
       U_a(C_i)=W_a\prod_{l=1}^{d-1-a}\frac{H_i}{w_l}
                      \asymp H_i^{d-a}W_a^2/s.
$$
Empty products are one. We use the cap box and common-core comparisons of [VARIANCE-FAST, §2](VARIANCE-FAST.md). In particular $s\asymp H_i\prod w_l$, $w_1\gtrsim H_i$, $H_i\lesssim s^{1/d}$ and the volume of any $a$-dimensional projection of $C_i$ is at most $C W_a$. Any mass-$s$ cap with intersecting core lies in a fixed dilation of the John ellipsoid of $C_i$, and conversely with the roles reversed; their heights are comparable, since each is comparable with its cap's minimum width. Constants in the deterministic estimates may depend on $d,R_0$.

**Cap lemma.** For every $0\le m\le d-3$, set $D=d-m$ and $h=s^{1/D}$. Then
$$
                 \boxed{\displaystyle
                   \sum_{C_i\in\mathcal C} H_i U_{m+1}(C_i)
                         \gtrsim h^2\log(1/s).}
 \tag{2}
$$

We first deduce (1), with weights
$$
                     q_i=s H_i^k/\left(\prod_{l=1}^k w_l\right)^2 .
$$

**Variance.** Take $s=t$, $D=2k+2$, $m=d-D$, which is nonnegative in the stated range. Since $(\prod_{l=1}^k w_l)^2\le\prod_{l=1}^{2k} w_l\asymp s/(H_i W_{m+1})$, we have $q_i^2\gtrsim s H_i U_{m+1}$. Apply [VARIANCE-FAST, (4)](VARIANCE-FAST.md), which compares the relative variance with $\sum_i q_i^2$, then (2).

**Deficits.** Take $s=2^{-d-1}t$, $D=k+2$, $m=j-2$. Here $q_i\asymp H_i U_{m+1}$. It remains to show
$$
                         D_j(K,n)\gtrsim\sum_i q_i .
 \tag{3}
$$
For each $C_i$ designate as good the graph planes $E$ from the lower bound proof of (4) in VARIANCE-FAST. Explicitly, in its frame with unit normal $u$ and tangent axes $e_l$, take graphs from $\operatorname{span}(u,e_{k+1},\dots,e_{d-1})$ to $\operatorname{span}(e_1,\dots,e_k)$ with coefficients at most one in absolute value, mapping $u$ to $z$ with $|z\cdot e_l|\le c H_i/w_l$ for $l\le k$. The good planes have Haar probability $\gtrsim\prod_{l\le k}(H_i/w_l)$ and
$$
            |\pi_E\mathrm{core}(C_i)|_j\gtrsim |\pi_E C_i|_j
                          \gtrsim s/\prod_{l\le k}w_l .
$$
The first comparison is by John containment, the second by the bounded-graph fiber estimate there. A tilted full cap of normal $u+z\in E$ contains $C_i$ and has mass at most $2^d s=t/2$: measuring from a support point of normal $u$, the cut in direction $u+z$ at $-5H_i/4$ contains $C_i$ and lies in the height-$2H_i$ cap in direction $u$, as proved there. All constants are uniform over the good chart.

Fix a plane $E$ and $y\in E$. There are at most $O_{d,R_0}(1)$ caps good for $E$ whose projected cores contain $y$. In fact take one such cap $C_*$ and fix a lift $x$ of $y$ in its core. For **every** such $C_i$, its tilted full cap contains $x$, since its normal belongs to $E$ and it contains another (possibly the same) lift of $y$. Thus $x$ shares a cap of mass at most $2^d s$ with every point in $C_i$. By [VARIANCE, (7)](VARIANCE.md), in the affine coordinates taking the John ellipsoid of $C_*$ to the unit ball, all these caps lie in a bounded ball. Each of their disjoint cores has volume bounded below there, by equal cap masses and John containment. This proves the multiplicity bound.

Let $Y_E$ be the union of the projected cores good for $E$, measurable on the bundle by the finite family, Borel charts and compact cores. The integrated volume $L=\int|Y_E|_j\,dE$ is at least a constant times $\sum_i q_i$. Every point of $Y_E$ is absent from $\pi_E K[t]$ since its whole fiber lies in a cap of mass at most $t/2$. Likewise a given point of $Y_E$ is missed by $\pi_E P_n$ with probability bounded below: the tilted cap has $\nu$-mass at most $b/(2n)$, and if empty of samples the projected hull cannot meet its closed halfspace. Thus
$$
                X=L^{-1}\int|Y_E\setminus\pi_E P_n|_j\,dE
$$
lies in $[0,1]$ with $\mathbb E X\ge c>0$, giving $\mathbb P(X\ge c/2)\ge c/2$. Cauchy–Kubota and $V_j(K)\asymp1$ now prove (3) for every fixed $p>0$, with the deterministic argument giving the floating case. This proves the two applications of (2).

## 3. Slices and productive scales

We prove (2). Fix an orthogonal splitting $\mathbb R^d=F\oplus G$ of dimensions $m,D$. Write points as $(x,y)$, and put
$$
     Q_x=\{y\in G:(x,y)\in K\},\qquad
     g_v(x)=h_{Q_x}(v),\qquad
     \ell_v(x,y)=g_v(x)-v\cdot y \quad(v\in S(G)).
$$
Here $h_{Q_x}$ is the support function, $\ell_v$ is the depth in the slice, and $S(G)$ denotes the unit sphere of $G$. Use all $x$ with $|x|\le1/4$ in the estimates, with unit point mass when $m=0$. Then $Q_x$ contains a fixed ball about zero and lies in $R_0 B^D$. On all of $K$, including the other slices, $\ell_v$ is a nonnegative concave function by convexity of $K$.

For $r>0$ let
$$
              L(x,v,r)=\operatorname{diam}\,
                 \pi_{G\cap v^\perp}\{y\in Q_x:\ell_v(x,y)\le r\}.
$$
For $0<r\le r_*$ with a fixed small $r_*>0$ we have
$$
     c r\le L(x,v,r),\quad
     L(x,v,r)\le L(x,v,2r)\le2 L(x,v,r),\qquad
     \int_{S(G)} L(x,v,r)\,dv\lesssim\sqrt r ,
 \tag{4}
$$
with normalized spherical measures. The first two assertions follow from homotheties about a support point using the fixed interior ball. For the last take $e$ uniform in $S(G\cap v^\perp)$. The width $w_e$ of the slice cap in that direction satisfies
$$
     \sqrt r\, w_e
        \le h_{Q_x}(v+\sqrt r\, e)+h_{Q_x}(v-\sqrt r\,e)
                         -2h_{Q_x}(v)+2r .
$$
This follows by using maximizers and minimizers of the $e$ coordinate in the cap. The conditional mean width is at least $c_D L(x,v,r)$ by projecting a diameter segment. Averaging also in $v$, the first two directions after normalization are each uniform, so the mean right side is $2(\sqrt{1+r}-1)\int h_{Q_x}(v)\,dv+2r=O(r)$. This proves (4).

Take $r_0=s^{1/(2d)}$ and the dyadic scales $R=2^a r_0$ for integers $a\ge0$ with $2R\le r_*$. Say a scale is productive at $(x,v)$ if
$$
                        L(x,v,2R)\ge(9/8)L(x,v,R).
$$
For each $x$ at least half the $v$ have $L(x,v,r_0)\le C\sqrt{r_0}$. If there are $N$ scales, the terminal width is bounded below by a constant by (4), so on those directions the total log growth is at least $\frac12 N\log2-O(1)$. A productive scale contributes at most $\log2$ to that growth, and a nonproductive one at most $\log(9/8)<\frac12\log2$. Hence $\gtrsim\log(1/s)$ scales are productive for each of those directions.

Fix a productive triple $(x,v,R)$, write $L=L(x,v,R)$, and put $\lambda=R/L\lesssim1$. There is a set of directions $\theta\in S(G\cap v^\perp)$ of measure at least $c_D$ on which
$$
     \max_{\substack{y\in Q_x\\\ell_v(x,y)\le2R}}\theta\cdot y
     \ -\max_{\substack{y\in Q_x\\\ell_v(x,y)\le R}}\theta\cdot y
                            \ \ge c_D L .
 \tag{5}
$$
Indeed project a diameter realizing $L(x,v,2R)$ onto directions sufficiently close to it. The increase in width is then at least $cL$; on one of the two signs the support increase is at least half of that. Use all such $\theta$ and all $Z\in[R/2,R]$.

## 4. Prescribing a cap centroid

For each flag $(x,v,\theta,Z)$ just described there is a mass-$s$ cap with centroid $g=(x,\bar y)$ satisfying $\ell_v(g)=Z$ and unit normal $u$ of the form
$$
                   u=(\xi,\beta v+\sigma\theta),\qquad \sigma>0 .
$$
We recall the supporting description by cap averages for the Ulam floating body ([Huang–Slomka–Werner, p.2](https://arxiv.org/pdf/1803.08224#page=2)). For $w\ne0$ let $J_s(w)$ be the average of $w\cdot z$ on the mass-$s$ cap in that direction. It dominates the average on every measurable set of at least this mass and is convex, being the supremum of linear averages on sets of that mass. Its gradient is the centroid. Indeed the cutting level is continuous in $w\ne0$ by strict monotonicity of mass in the interior cutting range and nullity of hyperplanes. Centroids are continuous by bounded convergence, and the increment of $J_s$ is squeezed between the scalar products of the increment of $w$ with the two centroids.

Let $F_v=F\oplus\operatorname{span}(v)$, and $p=(x,(g_v(x)-Z)v)\in F_v$. The fiber over $p$ contains the center of a full ball of radius $cZ$ inside $K$: interpolate a maximizing point of the slice with $(x,0)$, using weight $Z/g_v(x)$ on the latter and its fixed interior ball. Minimize
$$
                     J_s(\theta+w)-w\cdot p,\qquad w\in F_v .
$$
The objective is at least $c'Z|w|-C$ by taking as a competitor a ball of radius $cZ/4$ displaced from that center by $cZ/2$ along $w$ when $w\ne0$. Its mass is $\gtrsim Z^d\gtrsim s^{1/2}>s$ for small $s$. This proves coercivity at every flag, so a minimizer exists. The gradient condition gives the required projected centroid, with the $G\cap v^\perp$ part of the normal a positive multiple of $\theta$.

Write $H$ for the height of this cap $C$. We have $H\lesssim s^{1/d}=o(R)$ uniformly and
$$
                 |\pi_G u|\gtrsim1,\qquad \sigma\asymp \lambda .
 \tag{6}
$$
Indeed $u\cdot g\ge h_K(u)-H\ge1-H$, $|x|\le1/4$ and $|\bar y|\le R_0$ prove the first assertion. Comparing $g$ with a maximizer in the first term of (5), the normal support inequality gives $H\ge c_D\sigma L-2R$, proving $\sigma\lesssim R/L$. If $\beta\ge0$, use instead a point of depth zero in $Q_x$; if $\beta<0$, use one of depth $2R$. These exist by the interior ball and the choice of $r_*$. This gives $H\ge|\beta|R/2-2\sigma L$. If $|\beta|$ is bounded below this gives the reverse inequality, and otherwise $\sigma$ is bounded below by the first assertion.

We also need a diameter estimate for a section of the cap. All points $(x,y)$ in the slice with depth at most $R$ have full support deficit in direction $u$ at most $H+R+\sigma L\lesssim R$, by comparison with $g$. Interpolate a pair realizing $L$ toward a common support point of $K$ at $u$, keeping a fraction $cH/R$ of the pair. The resulting two points of $C$ have equal $F$ coordinate (not necessarily $x$), and distance at least
$$
                              cHL/R\gtrsim H/\sigma .
 \tag{7}
$$

## 5. Removing thin caps

If $g$ is the centroid of any full cap $C$, then $-(C-g)/d\subset C-g$. Indeed each nonnegative affine functional on $C$ has average at least its maximum divided by $d+1$, by integrating homothetic copies about a maximizing point. Apply this to the supporting slacks. Thus $g$ can be written as a convex combination of any prescribed point of $C$ with weight $1/(d+1)$ and another point of $C$. By concavity,
$$
                         \sup_C \ell_v\le(d+1)\ell_v(g) .
 \tag{8}
$$
Moreover the section of $C$ at the centroid's $F$ coordinate $x$ has $D$-volume at least $c s$. Indeed the symmetric set $(C-g)\cap(g-C)$ has volume at least $d^{-d}|C|_d$ by the same inclusion. Its central section parallel to $G$ has volume at least $2^{-D}$ times that of any parallel section by taking midpoints with a point in the reflected section. Its projection to $F$ is bounded, proving the assertion by integration.

Use the following slice estimate as in [FAST, §2](FAST.md). If $Q$ is compact convex of diameter at most $M$ in dimension $D-1$, then
$$
       \int_{S^{D-2}}
        |\{y\in Q:\theta\cdot y\ge h_Q(\theta)-a\}|_{D-1}\,d\theta
                  \lesssim_D M^{(D-2)/2}a^{D/2}.
 \tag{9}
$$
After rescaling and translating into a unit ball, use finitely many rotated bounded slope charts $\theta=(p,1)/\sqrt{1+|p|^2}$. Horizontal coordinates $q,q'$ of near-maximizers at slopes $p,p'$ satisfy $(p-p')\cdot(q-q')\ge-Ca$ by adding the two comparisons. At fixed $p+q$ the difference $p-q$ therefore has diameter $O(\sqrt a)$, in dimension $D-2$. The sum coordinate is bounded and last-coordinate fibers have length $O(a)$. Integration gives (9), with the rescaling restored.

At fixed productive $(x,v,R)$ set
$$
             H_*=\epsilon\lambda^{2-2/D}h^2/R
$$
for sufficiently small $\epsilon>0$. Suppose a cap of §4 has $H<H_*$. By (8), its section at $x$ lies in the depths $0\le z\le(d+1)R$. In every such depth slice of $Q_x$ the section lies within support depth $a=C H_*/\lambda$ in direction $\theta$, by (6), dividing the cap inequality by $\sigma$. The diameters of these depth slices are at most $(d+1)L$ by homothety. Therefore integrating the volume of these near-support layers over $z$ and $\theta$ costs by (9) at most
$$
          C R L^{(D-2)/2}(H_*/\lambda)^{D/2}
                          = C\epsilon^{D/2} h^D=C\epsilon^{D/2}s .
$$
For a given $\theta$ admitting any such cap at any $Z\in[R/2,R]$, the layers integrated over $z$ would have volume at least $cs$ by the centroid section bound. By choosing $\epsilon$ small we retain a fixed positive measure of $\theta$ satisfying (5) for which all these caps have $H\ge H_*$. Concretely retain directions where the integrated layer volume is below $cs$.

Thus, summing over scales and integrating these retained flags in
$$
                    dx\,dv\,d\theta\,dZ/R ,
 \tag{10}
$$
we obtain total measure $\gtrsim\log(1/s)$ by §3. These conditions are measurable: work in local orthonormal frames for the spherical bundles, using compact sections and their support maxima (upper semicontinuous on the parameter domains for closed-graph compact fibers), and integrate the layer indicators, zero on empty sections. Here $g_v(x)$ is continuous for $|x|\le1/4$, by interior concavity in $x$ and uniform Lipschitz continuity in $v$.

## 6. Counting flags at a selected cap

Take a retained flag and its mass-$s$ cap $C$ as above. Its core meets the core of some selected $C_i$. We bound the measure in (10) assignable to $C_i$ by
$$
                                C H_i U_{m+1}(C_i)/h^2 .
 \tag{11}
$$
No measurable choices are needed: we give covering supersets using only data of the selected cap.

**Scale multiplicity.** For fixed $v$, the possible scales $R$ are bounded in number independently of $x$ and $\theta$. Indeed every point of a core has $\ell_v$ comparable to the supremum over its cap, by nonnegativity and concavity. In John coordinates a point of the half unit ball can be written with a fixed positive dimensional weight on any prescribed point of the cap and the remaining weight in the unit ball, since the cap lies in the $d$-ball. Use the common core point and (8) to get
$$
                            \sup_{C_i}\ell_v\asymp R .
 \tag{12}
$$
Here the supremum is over the full cap, not over a slice fixed in advance. This is the reason variation in $x$ does not increase the multiplicity.

**The section ellipsoid.** Let $J_i$ be the full John ellipsoid of $C_i$ and let $P$ be the $m$-volume of its projection to $F$. Write $b_0\le b_1\le\cdots\le b_{D-1}=r$ for the semiaxes of its central section parallel to $G$. Then
$$
    s\asymp P\prod_{l=0}^{D-1}b_l,\qquad
    P r\lesssim W_{m+1},\qquad b_0\asymp H_i .
 \tag{13}
$$
For the first assertion, every parallel section of an ellipsoid is contained in a translate of the central one (complete the square), and over the half-sized central projection contains a translate of half the central one. Projecting also onto the longest section axis proves the second assertion by the cap box bound. For the third, the minimum width of $J_i$ is $\gtrsim H_i$ by John containment. On the other hand $J_i$ has width $O(H_i)$ along the normal $u$ of $C$, since $C_i$ lies in a constant dilation of $C$ and $H\asymp H_i$. Use $|\pi_Gu|\gtrsim1$ on the central section. In particular the normalized projection
$$
                            \omega=\pi_Gu/|\pi_Gu|
$$
has components at most $C H_i/b_l$ in absolute value on the section axes $l=1,\ldots,D-1$. Also (7), applied inside the dilation of $J_i$ containing $C$, gives $H_i/r\lesssim\sigma$.

**Dyadic angular bins.** Use $\sigma\in(a/2,a]$ for dyadic $a\le1$. Equations (6) and the retained height cutoff imply
$$
                  1/R\lesssim (H_i/h^2)a^{-2+2/D}.
 \tag{14}
$$
For each fixed $v$, the possible $(x,Z)$ in this bin have measure at most $C P a r$. In fact $g$ belongs to a fixed dilation of $J_i$, so its $x$ ranges over volume $O(P)$. For fixed $x$, the depth $Z=g_v(x)-v\cdot\bar y$ ranges over an interval of length at most the width along $v$ of a constant enlargement of the central section. That width is $O(H_i+a r)=O(a r)$: the width along $\omega$ is $O(H_i)$, $v$ is within $O(a)$ of one of $\pm\omega$ by (6), and $H_i/r\lesssim a$.

The possible pairs $(v,\theta)$ have measure at most
$$
                    C a \prod_{l=1}^{D-2} H_i/b_l .
 \tag{15}
$$
To check this, put $a_l=H_i/b_l$, and $\xi=\min(a,a_{D-2})$. The component bounds for $\omega$ give a cover of its possible set in $S(G)$ by
$$
                    C\prod_{l=1}^{D-2}(a_l/\xi)
$$
balls of radius $\xi$. Indeed use the spherical box covering argument of VARIANCE-FAST (6): omit a largest absolute component (bounded away from zero), and use the remaining coordinates with the Lipschitz graph on each signed patch. The $a_l$ are bounded above, the first $D-2$ are at least $\xi$, and the last is $O(\xi)$ since $H_i/r\lesssim a$. For one covering ball, $v$ is within $O(a)$ of its center or antipode, costing $O(a^{D-1})$ measure. At fixed $v$ the direction $\theta$ is the normalized projection of $\omega$ to $G\cap v^\perp$, with projection length comparable to $a$ since $|\pi_Gu|\gtrsim1$ and $\sigma\in(a/2,a]$. Over the ball this has diameter $O(\xi/a)$, costing $O((\xi/a)^{D-2})$ measure. Multiply these bounds to obtain (15).

Thus a factor $a$ from the $(x,Z)$ measure and a **second** factor $a$ from (15) offset the denominator in (14). By (12) we sum only boundedly many scales at each fixed $v$. Consequently the measure (10) in the bin, summed over scales, is at most
$$
         C a^{2/D}\frac{H_i}{h^2} P r\prod_{l=1}^{D-2}H_i/b_l
           \lesssim a^{2/D}\frac{H_i}{h^2} U_{m+1}(C_i),
$$
where by (13)
$$
         P r\prod_{l=1}^{D-2}H_i/b_l
              \asymp H_i^{D-1}(P r)^2/s
              \lesssim H_i^{D-1} W_{m+1}^2/s
              \asymp U_{m+1}(C_i).
$$
For precision one can use (12), (14), the $(x,Z)$ image of the fixed enlarged ellipsoid intersected with $|x|\le 1/4$ under $(x,y)\mapsto(x,\ell_v(x,y))$, and the angular box images in (15) with closed enlarged inequalities as the measurable covering sets. The supremum in (12) is continuous in $v$ by the uniform Lipschitz bound. Summing $a^{2/D}$ proves (11). Summing over $i$ and comparing with the lower bound on (10) proves (2) and the theorem. $\square$
