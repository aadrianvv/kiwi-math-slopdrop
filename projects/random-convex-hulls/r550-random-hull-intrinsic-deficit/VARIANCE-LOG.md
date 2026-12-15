# A uniform logarithmic obstruction at the fast variance power

This supplement to [VARIANCE-FAST](VARIANCE-FAST.md) concerns its high-index range $2j>d+1$, for which the construction there has a subpower loss. Some loss is unavoidable, even if the body may vary with $n$.

## 1. Statement

Let $d\ge2$, $1\le j<d$, $2j>d+1$, and write
$$
 k=d-j,\quad D=2k+2,\quad m=d-D\ge0,\quad
 \alpha=1+2/D,\quad t=1/n,\quad h=t^{1/D}.
$$
Take $B\subset K\subset R_0 B$ with fixed $R_0\ge1$, and $\mu$ the uniform probability on $K$. As in VARIANCE-FAST, let $P_n$ be the hull either of $n$ iid samples from $\nu$ or of a Poisson process of intensity $n\nu$, in both cases with $b^{-1}\mu\le\nu\le b\mu$, $b\ge1$. Write $\mathcal V_j(K,n)=\operatorname{Var}(V_j(P_n))/V_j(K)^2$.

**Theorem.** For large $n$, uniformly in these bodies, laws and models,
$$
           \mathcal V_j(K,n)\ \gtrsim_{d,R_0,b}\
                   n^{-\alpha}(\log n)^{1/(1+D^2/2)} .
 \tag{1}
$$
Thus $n^\alpha\mathcal V_j(K,n)\to\infty$ uniformly at bounded eccentricity. In particular **no fixed convex body** attains order $O(n^{-\alpha})$, by translation and scaling. We do not assert the optimal order of the subpower correction. The result is about variances, not higher centered moments.

The proof is quantitative at the sampling scale. A cap from the $m$-coordinate bound of VARIANCE-FAST confines the body in a truncated cone. At many heights in that cone we prescribe $m+1$ coordinates of the centroid of a mass-$t$ cap. A slice estimate shows that most such flags cost enough variance. Each selected core is charged at only boundedly many heights.

## 2. The cap and the cone

Use the disjoint-core family $\mathcal C$ and the notation of [VARIANCE-FAST, §§2–3](VARIANCE-FAST.md). For a selected cap of height $H$ write $w_1\le\cdots\le w_{d-1}$ for the base ellipsoid semiaxes,
$$
 q=tH^k\left(\prod_{i\le k}w_i\right)^{-2},\qquad
 W_a=\prod_{i=d-a}^{d-1} w_i,\qquad
 U_a=W_a\prod_{i=1}^{d-1-a}\frac H{w_i}
                   \asymp H^{d-a}W_a^2/t.
$$
Empty products are one. We use $\mathcal V_j\asymp\sum_{\mathcal C}q^2$ and $\sum_{\mathcal C}U_m\gtrsim1$ from (4), (7) there. The two useful forms of the weight inequality are
$$
         q^2/t^\alpha\ \gtrsim\
           U_m\, w_{D-1}^2/h^2
             = U_{m+1}\,H/h^2 .
 \tag{2}
$$
Indeed $(\prod_{i\le k}w_i)^2\le\prod_{i\le2k}w_i\asymp t/(H W_{m+1})$, since $2k=D-2$, and $U_{m+1}/U_m=w_{D-1}^2/H$.

Put $P=1+t^{-\alpha}\mathcal V_j$ and $A=P^{D/2}$. All constants below may depend on $d,R_0,b$, not on $P$. By averaging (2) with the cap sum there is some cap $C_0$ with
$$
                       w_{D-1}\lesssim h\sqrt P .
$$
Write $H_0$ for its height. Then $H_0\lesssim h\sqrt P$ since the smallest width is $\gtrsim H_0$. Its $m$ widest axes have product $W_m\gtrsim 1/A$ by $h^D=t\lesssim H_0 (h\sqrt P)^{D-1}W_m$. Each of them has length $\gtrsim1/A$, since widths are bounded above. For later use **retain the product** in the same inequality: with $W=W_m(C_0)$ we have
$$
            w_{D-1}/H_0\lesssim P^{D/2}W=A W .
$$
Define $M=C_0' A W$ with $C_0'$ sufficiently large, so $1\le M\lesssim A$.

Use coordinates $(x,y,z)\in\mathbb R^m\times\mathbb R^{D-1}\times\mathbb R$. Here $z\ge0$ is inward depth from the support plane of $C_0$, $x$ uses those $m$ wide tangent axes, and $y$ the others, with horizontal origin at the center of the base ellipsoid. Thus for a centered ellipsoid $E_0\subset\mathbb R^m$ of $m$-volume $\asymp W$ and minimum semiaxis $\gtrsim1/A$ we have
$$
                  E_0\times\{0\}\times\{H_0\}\subset K .
$$
For $m=0$ the ellipsoid is a point of mass one and all conditions on its axes are omitted. The coordinates of the original ball center $o=(x_o,y_o,z_o)$ are bounded, with $z_o\ge1$. By the cap box bound, $|y|\lesssim h\sqrt P$ in $C_0$. Interpolating any deeper point toward a point of the support face down to depth $H_0$ gives on all of $K$
$$
                    |y|\le C_1(h\sqrt P+M z) .
 \tag{3}
$$

We may assume $A\le h^{-1/4}$, since otherwise $P$ already exceeds a positive power of $n$. Consider each dyadic scale $R$ satisfying
$$
                      C_2 A h\le R\le c_2/A ,
 \tag{4}
$$
where $C_2$ is sufficiently large and $c_2$ sufficiently small. There are $\gtrsim\log n$ such scales for large $n$. At each take the parameter set
$$
       x\in\tfrac14 E_0,\qquad
       \theta\in S^{D-2}\subset\mathbb R^{D-1},\qquad Z\in[R,2R].
 \tag{5}
$$
Use product Lebesgue and spherical measure. Its mass is comparable to $|E_0|_m R$.

## 3. Prescribing centroid coordinates

For every triple in (5) there is a cap $C$ of mass $t$ whose volume centroid has $x,z$ coordinates $x,Z$, respectively, and whose outer unit normal $v$ projects in the $y$ space to a positive multiple of $\theta$ of length at least $c/M$.

We use the classical support representation of the Ulam floating body, recalled in [Huang–Slomka–Werner, p.2](https://arxiv.org/pdf/1803.08224#page=2). For a nonzero vector $u$ let $L_t(u)$ be the average of $u\cdot w$ over the mass-$t$ cap in its direction. This is the largest such average on sets of mass $t$, so is convex as a function of $u$. It also dominates the average on any measurable set of mass at least $t$. Its gradient is the centroid of that cap. For detail, as $u$ varies near a nonzero vector the unique cutting level varies continuously by strict monotonicity of the cap mass within the support range and nullity of the cutting hyperplanes. Thus the centroids vary continuously by bounded convergence. The difference $L_t(u')-L_t(u)$ is between the scalar products of $u'-u$ with the two centroids by the maximal-average characterization, giving differentiability.

Minimize over $\xi\in\mathbb R^m$, $p\in\mathbb R$ the function
$$
              \Phi(\xi,p)=L_t((\xi,\theta,p))-\xi\cdot x-pZ .
$$
We claim
$$
              \Phi(\xi,p)\ge c_3 A^{-1}|\xi|+
                              (Z/4)|p|-C_3 Z .
 \tag{6}
$$
To see this choose $x'=x+a\xi/|\xi|$ with $a=c_4/A$ sufficiently small when $\xi\ne0$, and $x'=x$ otherwise. Then $x'+\tfrac14 E_0\subset E_0$. In $K$ take the Minkowski convex combination with weights $1-\lambda,\lambda$ of
$$
 (x'+\tfrac14 E_0)\times\{0\}\times\{H_0\},
 \qquad
 o+\big(\{0\}^m\times B^D\big),
$$
where $B^D$ is the unit ball in the $y,z$ coordinates. Choose $\lambda$ so its mean depth is $Z+\operatorname{sign}(p)Z/4$. Since $H_0\le Z/4$ and $1\le z_o\le C$, this is possible with $\lambda\asymp Z$ and $\lambda<1/2$. The mean $y$ has norm at most $CZ$, and the mean $x$ is within $C Z$ of $x'$, at most $a/2$ by (4) with $c_2$ small. This product set has volume $\gtrsim |E_0|_m Z^D\gtrsim A^{-1}(C_2 Ah)^D\ge t|K|$ with $C_2$ large. The comparison of averages proves (6).

On the other hand $\Phi(0,-C_1 M)\lesssim M Z$ by (3), (4). A minimizer exists by (6), and satisfies $|p|\lesssim M$, $|\xi|\lesssim A M Z\lesssim M$. The gradient condition gives the desired coordinates; normalizing $(\xi,\theta,p)$ gives the asserted angular lower bound.

## 4. A slice estimate discards thin caps

First note two consequences of the centroid property for any cap $C$ obtained in §3. Its maximum depth is at most $(d+1)Z$. Further, its section at the prescribed value of the $x$-coordinate has $D$-volume at least $ct$. Indeed, for any nonnegative affine functional on $C$ with maximum $M_0$, its average is at least $M_0/(d+1)$ by homotheties about a maximizing point: the fraction at or above $sM_0$ is at least $(1-s)^d$ for $0<s<1$. This gives the depth assertion. With $g$ the centroid, apply the same fact to all supporting slacks to see $-(C-g)/d\subset C-g$. Thus the centrally symmetric set $(C-g)\cap(g-C)$ has volume at least $d^{-d}|C|_d$. Its central section at zero in the $x$ coordinates has volume at least $2^{-D}$ times that of any parallel section, by taking midpoints of that section with one point in its reflection. The $x$ projection is bounded, so translating back gives the section assertion.

We use the following elementary form of the slice estimate from [FAST, §2](FAST.md). For any nonempty compact convex $L\subset M' B^{2k+1}$, $M'>0$, and $s>0$,
$$
 \int_{S^{2k}} |\{y\in L:\theta\cdot y\ge h_L(\theta)-s\}|_{2k+1}\,d\theta
                                 \lesssim_d (M')^k s^{k+1}.
 \tag{7}
$$
After scaling to $M'=1$, use finitely many rotated charts $\theta=(p,1)/\sqrt{1+|p|^2}$ with $p$ bounded. For near-maximizing points $(q,z')$ at $p$ and $(q',z'')$ at $p'$ we have $(p-p')\cdot(q-q')\ge-C s$ by adding the two comparisons. At fixed $p+q$ the possible $p-q$ thus have diameter $O(\sqrt s)$, while the sums range over a bounded set. Changing variables and integrating gives $O(s^k)$ measure for the pairs $(p,q)$, and the last-coordinate fibers have length $O(s)$. This proves (7).

Set
$$
                       H_*=\epsilon M^{-2}h^2/R
$$
for a sufficiently small fixed $\epsilon>0$. Suppose some cap as in §3, with the stated angular lower bound, has height less than $H_*$. In its section at the prescribed $x$, all points have $0\le z\le 2(d+1)R$. For each such $z$ the corresponding $y$ coordinates must lie within support depth $s_*=C M H_*$ in direction $\theta$ of the slice
$$
                     K_{x,z}=\{y:(x,y,z)\in K\},
$$
by dividing the full support inequality by the length of the $y$ projection of $v$. By (3), (4) these slices lie in a ball of radius $C M R$. Define
$$
        J(x,\theta)=\int_0^{2(d+1)R}
          |\{y\in K_{x,z}:\theta\cdot y\ge h_{K_{x,z}}(\theta)-s_*\}|_{2k+1}\,dz,
$$
taking the integrand zero on empty slices. This is measurable by compactness and the upper semicontinuity of the section supports on their domain. The section assertion gives $J(x,\theta)\ge c t$, independently of $Z$. But by (7), for each $x$,
$$
             \int J(x,\theta)\,d\theta
               \lesssim R (M R)^k (M H_*)^{k+1}
               =\epsilon^{k+1} M^{-1}h^{2k+2}
               \le\epsilon^{k+1}t
$$
up to the fixed comparison constant. Taking $\epsilon$ sufficiently small, the measurable subset of flags with $J(x,\theta)<ct$ has at least half the mass of (5). For every flag there, the cap of §3 has height at least $H_*$.

## 5. Charging and summation

For each of the retained flags take a mass-$t$ cap $C$ from §3. By maximality its core meets the core of a selected cap $C_i\in\mathcal C$. As in [VARIANCE-FAST, §2](VARIANCE-FAST.md), the two caps lie in constant dilates of each other about their John centers, their heights are comparable, and the unit normal $v$ of $C$ satisfies
$$
                         |v\cdot e_{i,l}|\lesssim H_i/w_{i,l}
                                    \qquad(1\le l\le d-1)
$$
in the tangent frame of $C_i$. In particular $H_i\gtrsim H_*$.

For a fixed selected $C_i$, the product measure of possible flags is at most
$$
                               C M^{2k} U_{m+1}(C_i).
 \tag{8}
$$
Indeed $(x,Z)$ is the projection of the centroid in $C$, hence lies in the projection of a fixed enlargement of $C_i$ to the $m+1$ coordinates. This has volume $O(W_{m+1}(C_i))$ by the cap box bound. Also $\theta$ is the normalized projection of $v$ to the $y$ space, with projection length at least $c/M$. On that set this normalization is $O(M)$-Lipschitz. The spherical covering estimate (6) in VARIANCE-FAST, at radius $\min(1,H_i/w_{i,2k})$, gives angular measure at most
$$
                          C M^{2k}\prod_{l=1}^{2k}H_i/w_{i,l}
$$
on the $2k$-sphere, proving (8). These are fixed measurable supersets, so no measurable choice of a cap for each flag is necessary.

The scales charged to each $C_i$ are bounded in number **independently of $P$**. In fact, for depth $z\ge0$ every point of a cap's core has depth comparable with that cap's maximum depth: the vertical radius of the John ellipsoid is at most its center depth, the half ellipsoid stays above half that depth, and the full cap lies within the $d$-fold ellipsoid. At a common core point this compares both maxima. For $C$ the maximum lies between $Z$ and $(d+1)Z$ by §4. Hence $\max_{C_i} z\asymp R$, so only a bounded number of dyadic scales are possible.

Let $\mathcal C_R$ be all selected caps satisfying both $H_i\gtrsim H_*$ and $\max_{C_i}z\asymp R$ with these fixed constants. Their flag supersets cover the retained triples. Thus by (8),
$$
        \sum_{\mathcal C_R} U_{m+1}
              \gtrsim M^{-2k}|E_0|_m R
              \gtrsim M^{-2k} W R .
$$
From (2) and the height cutoff,
$$
          \sum_{\mathcal C_R} q^2/t^\alpha
             \gtrsim M^{-2}R^{-1}\sum_{\mathcal C_R}U_{m+1}
             \gtrsim M^{-D} W
             \asymp A^{-D}W^{1-D}
             \gtrsim A^{-D},
$$
since $D=2k+2$ and $W$ is bounded above. This explains the benefit of retaining the wide-axis product in §2. Sum over the scales (4), using bounded multiplicity and the cap sum:
$$
                    P\gtrsim A^{-D}\log n
                         =P^{-D^2/2}\log n .
$$
Consequently $P-1=t^{-\alpha}\mathcal V_j\gtrsim(\log n)^{1/(1+D^2/2)}$ for large $n$, as asserted. $\square$
