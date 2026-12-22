# The limiting joint covariance of intrinsic volumes and face counts for random hulls with a boundary-power density

Let $K\subset\mathbb R^d$, $d\ge2$, have $C^2$ boundary and everywhere positive Gaussian curvature. Let $P$ be the hull of a Poisson sample with intensity $n p_\beta(x)\,dx$ on $K$, where
$$
 p_\beta(x)=p(x)\operatorname{dist}(x,\partial K)^\beta,\qquad \beta>-1
$$
and $p$ is continuous and strictly positive on $K$. We also allow $n$ independent points when $\int_K p_\beta=1$. Put
$$
 m=d-1,\quad D=m+2+2\beta,\quad \ell=n^{-1/D},\quad M=\ell^{-m},\quad L_n=\ell^{-(m+2)},\quad \zeta=\min(1,1+\beta),
$$
$$
 X=(L_n V_1(P),\ldots,L_n V_d(P), f_0(P),\ldots,f_{d-1}(P)).
$$
The $V_j$ are the intrinsic volumes in the Steiner normalization. Count faces as usual and set the vector to zero for the empty hull.

**Theorem.** There is a common covariance limit in the two models:
$$
 M^{-1}\operatorname{Cov}X\longrightarrow V,\qquad
 \operatorname{rank} V=d+\lfloor d/2\rfloor,\qquad
 (X-\mathbb E X)/\sqrt M\ \Rightarrow\ N(0,V).
 \tag{1}
$$
Every diagonal entry is positive. In particular the intrinsic-volume covariance submatrix in the limit is positive definite, and there are no mixed degeneracies. We give an absolutely convergent local integral for $V$. If $\omega$ is the modulus of continuity of the second-order geometry and the density factor $p$ specified in §1, the entrywise error in the first limit is
$$
 O\left((\ell+\omega(\sqrt\ell))^{\zeta/(8m)}\right).
 \tag{2}
$$
The same estimate holds for convergence of the correlation matrix. Thus $C^{2,\eta}$ boundary and Hölder $p$ give a power rate. No optimal exponent is claimed.

**Scope.** The uniform Poisson problem following [Grygierek, Theorem 1.4](https://arxiv.org/pdf/1904.00881#page=4) is **already answered** in [Kiwi R551, GRYGIEREK.md](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/random-convex-hulls/r551-random-hull-mixed-gaussian/GRYGIEREK.md), including the exact finite-intensity rank distinction in §6 below and a stronger modulus estimate for that setting. We do not count it a second time. The present extension allows **any real boundary power $\beta>-1$** (including unbounded densities), variable positive continuous factors and fixed sample size, with a different proof via outer parallel bodies rather than Kubota projections. For the usual beta ball density the factor is a constant times $(1+|x|)^\beta$. The face part for that particular ball already follows from the block proof cited below. R551’s [log-concave theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/random-convex-hulls/r551-random-hull-mixed-gaussian/LOG-CONCAVE.md) concerns missing sampling probability and faces, not joint Euclidean intrinsic volumes. [Bárány–Fodor–Vígh](https://doi.org/10.1239/aap/1282924055) obtained matching variance orders for individual intrinsic volumes in the smooth uniform model; [Calka–Yukich](https://arxiv.org/abs/1206.4975) proved precise smooth-body face variance asymptotics. The [ball case of Calka–Schreiber–Yukich](https://arxiv.org/abs/0912.4339) provides a major precedent for parabolic localization. Our additional issues are to obtain the whole joint covariance, including off-diagonal terms and all intrinsic volumes, and to establish its null space. The proof uses the half-open fan count and circuit switches in **Covariance limits and normal fluctuations for block-beta random polytopes**, referred to below as the block proof; the intrinsic-volume arguments are separate.

## 1. Outer parallel volumes and local scores

Translate the body so the origin is in its interior. Write $z(u)$ for the unique contact with unit outer normal $u$, and $A(u)=Dz(u)|_{u^\perp}$ for its positive definite radius-of-curvature matrix. Sphere integrations below use ordinary area. We use standard elementary consequences of $C^2_+$ regularity. The Gauss map is a $C^1$ diffeomorphism by positive curvature and convexity. The support function $h$ extended homogeneously away from zero is $C^2$, with $\nabla h(u)=z(u)$ and tangential Hessian $A(u)$. These matrices are uniformly positive definite and bounded. In orthonormal tangent coordinates at $z=z(u)$ write
$$
 x=z+\ell w-\ell^2 b u,\qquad w\in u^\perp .
$$
Throughout $K$, $b\ge c |x-z|^2/\ell^2$, by the positive quadratic separation in a boundary chart and compactness off the diagonal. On bounded local ranges the lower graph of $K$ in these coordinates is
$$
 b=\tfrac12 w^T A(u)^{-1}w+O\big(|w|^2\omega(\ell|w|)\big).
 \tag{3}
$$
Take $\omega$ to be a common nondecreasing modulus tending to zero at zero for $p$, the second derivatives of $h$ on a compact annulus about the unit sphere, and the Hessians of the unscaled tangent graph charts on uniform neighborhoods, enlarged by the identity modulus. Such a modulus exists by compactness, the implicit function theorem and uniform continuity; rotated frames can be included as compact parameters. For $C^{2,\eta}$ data with $p$ also $\eta$-Hölder one can take $C r^\eta$. The estimates here and below are uniform in $u$.

Choose $d$ distinct fixed positive offsets $t$. By Steiner's polynomial
$$
 |P+tB|=\kappa_d t^d+\sum_{j=1}^d\kappa_{d-j}t^{d-j}V_j(P)
$$
for nonempty $P$ (unit Euclidean ball $B$, $\kappa_i$ unit ball volume). The deficits $L_n(|K+tB|-|P+tB|)$ at these offsets are an invertible affine transform of the scaled intrinsic volumes, up to the exponentially negligible empty case. We work with this transformed vector, denoted $Y$ after adjoining the face counts.

Choose $a>0$ small enough that $a<\frac14\min t$ and $aB\subset\operatorname{int}K$ with room to spare. Except with probability $O(e^{-cn})$, $d_H(P,K)<a$: a finite net of $K$ with occupied sufficiently small balls suffices. Decrease $a$ if necessary. Then the origin is interior to $P$ and $P+tB\supset K+(t-a)B$ by support functions. In outer normal coordinates $z(u)+(t-s)u$, the missing layer is $0\le s<\ell^2 D_{\ell,t}(u)$ up to boundaries, where
$$
 D_{\ell,t}(u)=\sup_{q\in u^\perp}
 \left\{m_u(q)-\frac{t |q|^2}{1+\sqrt{1+\ell^2|q|^2}}\right\},
 \qquad
 m_u(q)=\min_{x\ {\rm sampled}}(b-q\cdot w).
 \tag{4}
$$
Indeed membership requires $v\cdot(z+(t-s)u)\le h_P(v)+t$ for each unit $v$. For $v\cdot u\le0$ this is automatic in the layer by the Hausdorff bound. Otherwise put $v=(u+\ell q)/\sqrt{1+\ell^2|q|^2}$ and solve for $s$. The term $q=0$ ensures nonnegativity. The normal coordinate Jacobian is $\det(A(u)+(t-s)I)$, by differentiation and unique nearest-point projection onto $K$. Thus the scaled deficit equals $\ell^{-m}\int G_{\ell,t}(u)\,du$ with
$$
 G_{\ell,t}(u)=\int_0^{D_{\ell,t}(u)}\det(A(u)+(t-\ell^2 s)I)\,ds .
 \tag{5}
$$
The strictly positive offsets allow a common quadratic penalty for **all** the functionals.

For the face entries fix a nonnegative Lipschitz function $\phi$ on $[0,\infty)$, supported in $[0,1]$ and positive near zero. Give each oriented empty-cap facet $F$ of outer normal $v$ the local weight
$$
 C_\ell\,\phi(|v-u|/\ell)\,w_{k-1}(F),\qquad
 C_\ell^{-1}=\ell^{-m}\int\phi(|v-u|/\ell)\,du.
 \tag{6}
$$
Here $w_{k-1}(F)=\mathbb E_g\binom{d-N_F(g)}{k-N_F(g)}$, where $g$ is a uniform random unit vector and $N_F$ is the number of negative coordinates in the basis of its vertices. As in §1 of the block proof, coning from the origin and perturbing each face cone by an infinitesimal $g$ proves that the total weight over facets before localization equals $f_{k-1}$, $1\le k\le d$. This works because an incident maximal cone is entered exactly when the selected subset of rays contains all negative coordinates. Thus summing (6) at $u$ gives a local score, integrated with $\ell^{-m}du$. By tangent projection $C_\ell=C_*+O(\ell^2)$ where $C_*^{-1}=\int_{\mathbb R^m}\phi(|q|)\,dq$. Use the empty-cap tuple description, with a much smaller exceptional probability than any negative power of $n$ for disagreement with the actual hull sum.

## 2. A one-point localization bound

Let $R\ge1$ with $\ell R\le c_0$ for a sufficiently small fixed $c_0$. With probability at least $1-C e^{-cR^D}$ there is a point with $b\le R^2$ at label $u$: the original cap has mass comparable to $(\ell R)^D$. Indeed at $b\le C R^2$ the vertical gap above the local graph $Q_\ell(w)$ in (3) and the true distance satisfy
$$
 \frac{\operatorname{dist}(x,\partial K)}{\ell^2}
   =(b-Q_\ell(w))(1+O((\ell R)^2)).
$$
The nearest point is within the vertical gap in original units and so is in the same graph patch. The unscaled graph slope is $O(\ell R)$ there; the distance is between the vertical gap and that gap divided by $\sqrt{1+O((\ell R)^2)}$. At a fixed $w$ integrate $(b-Q_\ell(w))^\beta$ from the graph to $R^2$; the resulting integral is at most $C R^{2+2\beta}$ and at least $c R^{2+2\beta}$ on $|w|\le c R$, whereas all contributing $|w|$ are $\le C R$. The change of variables contributes $\ell^{m+2+2\beta}$. This proves the cap estimate and the same upper bound for any fixed enlargement by decreasing $c_0$ as needed. This one point implies
$$
 m_u(q)\le R^2+C R |q|.
$$
Consequently (4) only needs $|q|\le C'R$ and $D_{\ell,t}\le C''R^2$: for $|q|\ge C'R$ the penalty is at least $t|q|^2/(2+\ell |q|)$, strictly larger than the upper bound when $C'$ is large and $c_0$ is small. For these $q$ all minimizing points have $b\le C'''R^2$ because $|w|\le C\sqrt b$. This patch also suffices for (6), where only normals with $|q|\le2$ arise and every supporting point minimizes $b-q\cdot w$. Thus the score vector at $u$ on this success event is determined inside that patch. For clarity define $G_\ell(u)$ to be the vector in (5)–(6) if there is a point with $b\le(c_0/\ell)^2$ and zero otherwise. On each smaller successful test the same vector is obtained by the local computation. On the global good event in §1 these definitions agree with the desired scores by choosing $a<c_0^2$ as well.

For every fixed moment order $j\ge1$, both sampling models satisfy
$$
 \|G_\ell(u)\|_j\le C_j,\qquad
 \|G_\ell(u)-G_{\ell,R}(u)\|_j\le C_j e^{-c_j R^D},
 \tag{7}
$$
where $G_{\ell,R}$ is the score set to zero on failure of the $R$-test. Indeed on success the parallel entries are $O(R^2)$ and the face entries at most a constant times one plus the $d$th power of the patch count. Patch moments of any fixed order grow only polynomially in $R$ by factorial moments. Split according to the first successful dyadic radius (include the last cutoff); Cauchy–Schwarz with failure at the preceding radius gives summable bounds. The global error in replacing $Y$ by $\ell^{-m}\int G_\ell du$ is exponentially small in $L^2$, by (7), the exceptional event and polynomial moment bounds on the actual vector.

In the Poisson model the local patches are disjoint if $|u-u'|>C\ell R$, by the quadratic bound and the uniform Lipschitz estimate for the normal map on the boundary. Truncating at a sufficiently small multiple of $|u-u'|/\ell$ therefore gives
$$
 |\operatorname{Cov}(G_{\ell,i}(u),G_{\ell,j}(u'))|
 \le C\exp(-c(|u-u'|/\ell)^D).
 \tag{8}
$$
For bounded scaled separation use the first estimate in (7).

## 3. Quantitative convergence in the common tangent frame

Fix a label $u$ and abbreviate $z=z(u)$, $A=A(u)$. Take a Poisson process of intensity $p(z)(b-Q(w))^\beta\,dw\,db$ on
$$
 b\ge Q(w)=\tfrac12 w^TA^{-1}w.
$$
Write $m_*(q)=\min(b-q\cdot w)$ over this process. For $r\in u^\perp\simeq\mathbb R^m$ the limiting score $G_*(u;r)$ is as follows:
* Its offset-$t$ entry is
$$
 \det(A+tI)\sup_q
 \left\{m_*(q)+q\cdot Ar-\tfrac12 r^T A r-\tfrac t2 |q-r|^2\right\}.
 \tag{9}
$$
* Its face entry sums over supporting tuples $b-q\cdot w=m_*(q)$ of size $d$ with weight $C_*\phi(|q-r|)$ times (3) of the block proof evaluated by the following rule. Use the signs of coordinates of $(g_\top-g_\perp z_\top/z_\perp,0)$ in the basis $(w_i,1)$, where $\perp$ denotes scalar component along $u$, $\top$ projection to $u^\perp$, and $g$ is uniform on the sphere. The signs are well-defined almost surely; this follows also from the estimate below.

These scores have moments uniformly bounded in $u,r$: the transformation
$$
 (w,b)\mapsto (w-Ar,\ b-r\cdot w+\tfrac12 r^TAr)
$$
preserves the height above the paraboloid and Lebesgue measure. It translates slopes by $-r$, leaves the limiting sign rule invariant and reduces to $r=0$, where the proof of (7) applies without the last cutoff. These observations also justify the minima and finite local sums using bounded patches almost surely.

We show that the limiting covariance for $Y$ is the absolutely convergent matrix
$$
 V^Y=\int_{\mathbb S^m}\int_{u^\perp}
       \operatorname{Cov}\big(G_*(u;0),G_*(u;r)\big)\,dr\,du.
 \tag{10}
$$
Here vector covariance uses the first argument for rows, and both scores use the same process. In the actual normalized covariance of the integrated Poisson scores integrate first over $u$, then change variables in the nearby hemisphere to
$$
 u'=(u+\ell r)/\sqrt{1+\ell^2|r|^2}.
$$
The second measure $\ell^{-m}du'$ becomes $(1+\ell^2|r|^2)^{-d/2}dr$. By (8) the integrated contribution from $|r|>R$ or the opposite hemisphere is $O(e^{-cR^D})$ for $1\le R\le c_0/\ell$: on the near hemisphere use chordal distances, whose areas up to radius $x$ are $O(x^m)$. We now compare on $|r|\le R$.

Set $\Delta=\ell+\omega(\sqrt\ell)$. In the estimates below $R$ will be at most a fixed power of $1+|\log\Delta|$, and $C R^C$ denotes polynomial factors with fixed exponents. In particular $C\ell R\le\sqrt\ell$ for all large $n$. In the $u$ frame the actual transformed intensity has density $p(x)[\operatorname{dist}(x,\partial K)/\ell^2]^\beta$ on the transformed body since $n\ell^{D}=1$. Couple it with the parabolic process in a box
$$
 |w|\le C R,\qquad 0\le b\le C R^2
$$
by their common minimum intensity. The disagreement probability is at most $C R^C\Delta^\zeta$. Indeed the multiplier $p(x)$ differs from $p(z)$ by $O(\Delta)$, the scaled distance-to-graph ratio differs from one by $O(\ell^2 R^2)$ as in §2, and the graph heights differ by at most $CR^2\Delta$ by (3). For fixed $w$, the $L^1$ distance in the box between $(b-r_1)_+^\beta$ and $(b-r_2)_+^\beta$ (interpreted as zero on the excluded side) is at most $C R^C |r_1-r_2|^\zeta$ for nonnegative heights. This follows by integrating separately on the strip between the two heights and above both, where the difference has constant sign. This works also at negative $\beta$. Except with additional probability $C e^{-cR^D}$, a point with $b\le R^2$ exists in each process. For such a point the corresponding height at $u'$ is $\le C R^2$ by Taylor expansion of $h$. Thus the box, with sufficiently large fixed constants, suffices for both actual labels and both limit labels, and only slopes $|q|\le C R$ need be used. For the actual second label, the $u'$-frame cutoff from §2 means the normal lies within $O(\ell R)$ of $u$, hence admits this $u$-frame slope. For the limit use the displayed parabolic translation. On the agreement event with such a point all supporting tuples and minima for the relevant slopes coincide in the common frame. For any fixed bounded multiple of $R$ in the slope cutoff this follows by enlarging the box using the quadratic bound.

For the second offset score, with $v(q)=(u+\ell q)/\sqrt{1+\ell^2|q|^2}$, the maximand is
$$
 \frac{\ell^{-2}[(z(u')-z)\cdot v(q)-t(1-u'\cdot v(q))]
       +m_u(q)/\sqrt{1+\ell^2|q|^2}}{u'\cdot v(q)} .
$$
The tangential component of $z(u')-z$ is $\ell Ar+O(\ell R\Delta)$ and the normal component is $-\ell^2 r^TAr/2+O(\ell^2 R^2\Delta)$. Indeed expand $h(u+\ell r)$ and $\nabla h(u+\ell r)$ and use homogeneity. Also $1-u'\cdot v(q)=\ell^2|q-r|^2/2+O(\ell^4 R^4)$. On the bounded slopes the common minimum is $O(R^2)$ in absolute value. Thus the supremum and then (5) differ from (9) by $O(R^C\Delta)$, including the Jacobian error. The first score is the case $r=0$.

For faces the angular factors differ by $O(R^C\ell)$ by Lipschitz continuity. To bound sign errors, apply the invertible linear change of coordinates taking the actual vertex columns to
$$
 (w_i+\ell z_\top b_i/z_\perp,\ 1-\ell^2 b_i/z_\perp).
$$
It sends $\ell g$ to $(g_\top-g_\perp z_\top/z_\perp,\ \ell g_\perp/z_\perp)$; multiplying $g$ by $\ell$ has no sign effect. Here $z_\perp\ge c>0$. All determinants in Cramer's rule differ from their limiting versions by at most $a=C R^C\ell$. The expected number of tuple sign failures (integrating also over $g$) is at most $C R^C a^{1/m}$. To check this bound ignore supporting restrictions and integrate all ordered tuples against the limiting product intensity on the box by the factorial moment formula. After integration in each $b$ the marginal density in $w$ is bounded by a fixed power of $R$ times a constant, even at negative $\beta$. For the denominator subtract one vertex column from the rest: the absolute determinant is a product of $m$ successive distances of the differences $w_i-w_d$ from the span of the preceding differences. If the determinant is at most $a$, some distance is at most $a^{1/m}$. Conditional on preceding vectors and the base point, a slab of this thickness costs at most $C R^C a^{1/m}$ in Lebesgue integration. For each numerator one instead takes $m-1$ differences, and last the vector $g_\top-g_\perp z_\top/z_\perp$. Its projection onto any unit tangent direction is a projection of $g$ onto a vector of length at least one, so the probability of being within $a^{1/m}$ of zero is $O(a^{1/m})$, including $d=2$. This proves the bound. Off the sublevel sets all signs agree.

Together with the polynomial moments of the box count these comparisons give on the agreement and near-point event an expected score error $O(R^C\Delta^{1/m})$ (with the exponent reduced to one if $m=1$). The global fourth moments are bounded, so the contribution on this event to the $L^2$ error is $O(R^C\Delta^{1/(3m)})$ by interpolation. The complement costs $O(R^C\Delta^{\zeta/4}+e^{-cR^D})$ by (7) and the limiting moments. Hence the local covariances differ by
$$
 O(R^C\Delta^{\zeta/(4m)}+e^{-cR^D}).
\tag{11}
$$
Pointwise convergence also follows by taking $R\to\infty$ slowly, so (8) passes to the limit at every fixed $r$ and proves absolute convergence and the same tail bound for (10). Take $R=(C_1(1+|\log\Delta|))^{1/D}$ with $C_1$ sufficiently large. Integrating (11), absorbing powers of $R$ and including the second area error $O(\ell^2 R^2)$ gives (2) for the transformed Poisson vector. Inverting the fixed Steiner matrix gives the asserted covariance integral and estimate for $X$.

## 4. Nondegeneracy of parallel volumes at fixed face counts

We will obtain order-$M$ lower bounds for every linear combination having a nonzero offset coefficient, even after adding arbitrary face coefficients. We first explain localization of one deterministic change. In the $(w,b)$ frame prescribe a bounded cluster of points and guards whose tangential projections surround the possible positions of a variable apex by a fixed positive margin, with the guards strictly deeper. All these points will be in a fixed bounded region strictly above (3), uniformly over $u$. If a plane passes through the apex with all guards on the retained side, its inward $b$ component is positive and its slope $q$ is bounded, uniformly for small changes of the prescribed positions. Indeed take convex combinations of guard projections at the apex projection and at fixed tangential displacements around it, as in §4 of the block proof. Since $b\ge c|w|^2$, such planes can have contacts only for $b$ bounded. Exclude all other sample points in a sufficiently large buffer $b\le C_0$.

Here is the analogous statement for changes in $|P+tB|$ when the apex moves, for each of the fixed positive offsets. A point $y$ in the new parallel body but not the old is strictly separated from the old by some unit $v$:
$$
 y\cdot v>h_{\rm old}(v)+t.
$$
The new apex must strictly improve this support over all fixed sample points, so $v=v(q)$ for bounded $q$ by the guard argument. In coordinates
$$
 y=z+\ell x+(t-\ell^2 s)u,\qquad x\in u^\perp ,
$$
this gives $s\le C+C|x|$ using a fixed guard as a lower support bound. Also $y\in K+tB$ gives $s\ge c |x|^2$ by the quadratic separation for $K+tB$, itself $C^2_+$ with radius matrix $A+tI$. Hence the symmetric difference is confined to a fixed bounded box in $(x,s)$. In any such box a potentially violated support inequality must have $|v-u|\le C\ell$: comparing to a fixed local point gives $t(1-u\cdot v)\le C\ell |v-u|+C\ell^2$. Thus only bounded slopes matter, and all support values there depend on bounded $b$, by the same quadratic bound. Choose the fixed buffer large enough. These bounds are uniform over all other samples.

In the box, membership is consequently given by
$$
 s\ge\sup_q\left\{m_u(q)+q\cdot x-
       \frac{t |q|^2}{1+\sqrt{1+\ell^2 |q|^2}}\right\}
\tag{12}
$$
using just the local points. For bounded $x$ the slopes on the right can themselves be bounded by a fixed constant, by comparison with one local point as in (4). The right side differs by $O(\ell^2)$ from
$$
 g_t(x)=\inf_y\left(g(y)+\frac{|x-y|^2}{2t}\right),
\tag{13}
$$
where $g$ is the lower convex envelope of the prescribed points, extended by infinity outside their projected convex hull. In fact $m_u(q)=\inf_y(g(y)-q\cdot y)$, and for (13) the minimizing $y$ satisfies $(x-y)/t\in\partial g(y)$, which gives the maximizing $q$ in the quadratic version of (12). For the two choices of apex, (13) has identical values outside a fixed bounded $x$ region: a strict difference requires a maximizing slope at which the two minima $m_u(q)$ differ, hence bounded by the guards, and $x=y+tq$ with bounded $y$. Enlarge the tangential box to include this region and the bound on $s$ to include both graphs there, using larger fixed slope and buffer bounds as necessary. With the Jacobian $L_n\ell^{m+2}=1$ this proves that the change in scaled parallel volume is
$$
 L_n(|P_{\rm new}+tB|-|P_{\rm old}+tB|)
 =\int_{\mathbb R^m}\big[(g_{\rm old})_t-(g_{\rm new})_t\big]\,dx+O(\ell^2).
 \tag{14}
$$
The integral varies continuously in the point locations as long as the guard margins hold: on a common bounded box the dual formula is a supremum on bounded slopes of finite minima of continuous affine expressions, uniform under small perturbations.

For the model configuration let $\mathcal D$ be a tangential $m$-simplex with zero in its interior, vertices $v_1,\ldots,v_d$, gauge $\rho$. Take base points $(v_i,b_0)$, guards $(L v_i,b_0+\delta)$ for fixed $L>1,\delta>0$, and apex $(0,b_0-h)$ for
$$
 0<h<a_0=\delta/(L-1).
$$
Choose $b_0$ large enough that these bounded points and small neighborhoods lie strictly inside the scaled body with vertical gaps bounded below for every $u$ and large $n$. As $h$ varies in a compact subinterval, every supporting plane through the apex can touch only base points besides the apex. Indeed $q\cdot v_i\le h$ for all $i$ and so the guards are strictly deeper by at least $\delta-(L-1)h$. Also not all $d$ base points can touch since $h>0$ and zero is in their projected interior. Every tuple of the apex and at most $d-1$ base points is affinely independent. These uniform properties persist for small perturbations of the configuration, including along straight motions between two small apex balls with $h$ in the interval. Therefore such switches leave every face number unchanged: a change would require a supporting degeneracy at the moving point, either $d+1$ contacts or affine dependence among $d$ contacts there. Any such supporting plane is local by the shield, and both alternatives have just been excluded. The initial and final full samples are in general position almost surely.

For the exact model the lower convex envelope is
$$
 g_h(y)=b_0+
 \begin{cases}
 -h+h\rho(y),&\rho(y)\le1,\\
 a_0(\rho(y)-1),&1\le\rho(y)\le L,\\
 +\infty,&\rho(y)>L.
 \end{cases}
 \tag{15}
$$
This is convex and attains the data; radial interpolation of points of the two simplices and the apex gives equality with the lower envelope. Define $I_t(h)$ as the integrated decrease in (13) from any fixed reference height in $(0,a_0)$. We claim
$$
 I_t'(h)=\sum_{j=0}^m c_j(th)^j,\qquad c_j>0 .
 \tag{16}
$$
The minimizer $y$ in (13) is unique by strict convexity and varies continuously with $h$ by compactness. Comparing old and new minima using each other's minimizer differentiates the integrand of the decrease to $(1-\rho(y))_+$. It is bounded by one and supported in a common compact $x$ region for bounded $h$: when $\rho(y)<1$, $x=y+th v$ for $v\in\partial\rho(y)\subset\mathcal D^\circ$, the polar simplex.

Partition $\rho(y)<1$ into the truncated relatively open radial cones on the proper nonempty faces of $\mathcal D$ and the origin. On a $k$-dimensional such cone $E$, $\partial\rho(y)$ is a fixed face $H_E$ of the polar of dimension $m-k$, since $\rho(y)=\max_{v\in\mathcal D^\circ}v\cdot y$. At the origin take the whole polar. Its direction space is perpendicular to the span of $E$. Hence the integration map
$$
 (y,v)\in E\times H_E\longmapsto x=y+th v
$$
is injective with product-measure Jacobian $(th)^{m-k}$. Images for distinct cones are disjoint by uniqueness of the minimizer and cover all contributing $x$. Thus the coefficient for $j=m-k$ is the sum of
$$
 \mathcal H^{m-k}(H_E)\int_E(1-\rho(y))\,d\mathcal H^k(y),
$$
positive in every degree including the endpoints (use counting measure in dimension zero). This proves (16).

For a nonzero combination of the $d$ offsets, the corresponding linear combination of (16) cannot vanish identically, by the Vandermonde determinant at the distinct $t$. Choose two heights in a common compact subinterval giving a nonzero integrated difference. By (14) and continuity the scaled change retains one sign with magnitude bounded below uniformly for two sufficiently small apex balls, small perturbations of all the fixed points and all large $n$. Reversing sign for deficits has no effect on nondegeneracy. Face coefficients cannot cancel this change.

## 5. Packing, face rank and quantitative limit theorem

Choose $\gtrsim M$ labels separated by a sufficiently large constant times $\ell$ on the unit sphere; their fixed buffers from §4 are disjoint by the quadratic bound and the Lipschitz bound on the normal map. Require one point in each prescribed base or guard ball, one total in the two apex balls, and no others in the buffer. This event has probability bounded below because the scaled intensity on the balls is bounded above and below, and total buffer intensity is bounded. Expose all data except the apex locations in successful cells. Their binary choices are conditionally independent with probabilities bounded away from zero and one. For clarity even a uniform signed change does not require exact additivity: the conditional covariance of the statistic with each binary indicator equals its Bernoulli variance times the difference of the two conditional means. This difference has magnitude bounded below by the uniform switch property and independence from the other choices. Orthogonal projection onto the centered binary indicators thus gives conditional variance at least a constant times the number of successes. Taking expectations gives the required lower bound $c M$ for every fixed combination with any nonzero offset coefficient.

For pure face combinations use §4 of the block proof. The same shielded circuit fits here in a bounded horizontal patch $b=b_0$, strictly interior to (3) after taking $b_0$ large. Tangential guard projections surround the circuit and guard depths are strictly larger. The inward slope bound and $b\ge c|w|^2$ give exactly the required buffer. Thus for each $1\le p'\le\lfloor d/2\rfloor$, $q'=d+1-p'$, the same argument gives the lower bound $c M$ for any combination not annihilating the switch vector
$$
 \left(\binom{q'}{k-p'}-\binom{p'}{k-q'}\right)_{1\le k\le d}.
$$
These vectors have an initial triangular unit minor, and the first has strictly positive coordinates. Conversely, for any simplicial full-dimensional polytope one can cone from an interior point as in (6). The sums of the probabilities for $N_F=j$ equal those for $N_F=d-j$ by symmetry, and the $j=0$ sum is one by the zero cone count. The face vectors therefore lie in a fixed affine space of dimension at most $\lfloor d/2\rfloor$. Exponentially rare lower-dimensional events have negligible second moments. This proves the claimed limiting rank and positivity. Since every limiting variance is positive, normalizing the covariance entries to correlations preserves the error bound (2).

To see the Poisson CLT directly, truncate by (7) at $R=(C_1\log n)^{1/D}$, taking $C_1$ sufficiently large. Integrating the $L^2$ error against $\ell^{-m}du$ gives an arbitrarily small negative power of $n$. Split the sphere by a nearest-center partition for a maximal $\ell$-separated set. The cell integrals have uniformly bounded fourth moments by their bounded normalized mass and (7). There are $O(M)$ cells and the dependency graph given by the overlap of their deterministic local patches has maximum degree $O(R^m)$. For any fixed combination with positive limiting variance, center and divide by its own standard deviation $\asymp\sqrt M$. Formula (19) of the block proof (the elementary Gaussian interpolation bound for a dependency graph) gives convergence to a standard normal, since both coefficients are bounded by $M^{-1/2}$ times a fixed power of $\log n$. Zero limiting directions vanish after centering on the $\sqrt M$ scale. Cramér–Wold proves (1); for the uniform Poisson law one can alternatively apply Grygierek's multivariate theorem now that the covariance limit is known.

## 6. Fixed sample size, and the rank convention at finite intensity

Suppose now $\int_K p_\beta=1$ and compare with size $n$. Keep the logarithmic cutoff $R$ in §5. For each pair of labels, the union of their deterministic local patches has sampling probability $p_0\le C R^D/n$. Conditional on the count in this union the location laws agree. For count $k$ with Poisson mean $\lambda=np_0$ the binomial-to-Poisson likelihood ratio satisfies
$$
 |L(k)-1|\le C n^{-1}(1+k+\lambda)^2 e^{2kp_0}.
$$
Indeed $L(k)=e^\lambda(1-p_0)^{n-k}\prod_{j<k}(1-j/n)$, with product starting at $j=0$ and extended by zero for $k>n$; use the elementary product estimates in §6 of the block proof. Since a truncated score is bounded by $C(1+R^2+k^d)$ and $\lambda=O(\log n)$, the difference in expectations of one or any product of two truncated scores is $O(n^{-1}(\log n)^C)$, uniformly in the labels. Here the exponential tilt increases the Poisson mean by a factor $e^{2p_0}$ and costs only $e^{\lambda(e^{2p_0}-1)}=O(1)$. Integrating and using (7), the difference of the two normalized covariance matrices is $O(M n^{-1}(\log n)^C)$, which is absorbed by (2) since $M/n=\ell^{2+2\beta}$.

For a coupling, use the same independent points up to count $n$ and up to an independent Poisson count of mean $n$. For deterministic counts $n/2\le l\le k\le2n$ use the same normalization, scale $\ell$ and cutoff based on $n$. At any fixed label a truncated score changes only if one of the $k-l$ added points enters its patch. For a specified added point, conditional on entry, the count in that patch is bounded in distribution by one plus a binomial count of mean $O(\log n)$. The polynomial bound on both scores therefore gives expected absolute change $O((k-l)n^{-1}(\log n)^C)$ after a union bound. Integrate over labels and use the expected Poisson deviation $\le\sqrt n$, with exponentially small count tails outside $[n/2,2n]$. By (7) for the actual two laws, the normalized centered vectors differ in $L^1$ by $O(\sqrt{M/n}(\log n)^C)+o(1)$. This proves (1) for the fixed-size model as well.

Finally, **conditional on full dimension** the Poisson covariance has rank $d+\lfloor d/2\rfloor$ at every positive intensity: the limit rank lower bound persists for sufficiently large intensities after conditioning by the exponential estimate, the upper bound is the exact affine face relation above, and all positive-intensity laws conditioned this way are mutually absolutely continuous. The same rank holds for all sufficiently large fixed sizes by (1).

For the **ordinary unconditioned Poisson hull**, lower-dimensional exceptional events matter for literal finite-intensity rank, though not for (1) or (2). With the empty hull vector zero, the covariance has rank $2d$ at every positive intensity. An affine relation has constant zero by the empty event. Conditional on $d+1$ points, full-dimensional simplices have a constant face vector and one can vary a common dilation through an interval inside $K$. An almost sure identity holds throughout the open simplex configurations by continuity and the positive density. Since the intrinsic volumes of a full simplex are positive and scale by distinct powers, every intrinsic coefficient must vanish. With counts $j=1,\ldots,d$ the remaining face vectors have entries $\binom{j}{k}$, $1\le k\le d$, counting the simplex itself among faces of its own dimension. They are triangular and independent. If counting proper faces only, instead use counts $2,\ldots,d+1$, again triangular with nonzero diagonal. Thus a singularity argument using full-dimensional Dehn–Sommerville relations applies to the limit or conditional law, not literally to this ordinary finite-intensity covariance. $\square$
