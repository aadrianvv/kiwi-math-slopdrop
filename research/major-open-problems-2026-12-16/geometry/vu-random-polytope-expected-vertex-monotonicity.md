# Vu's expected-vertex monotonicity question for every convex body and dimension

**Question and priority.** [V. H. Vu, Sharp concentration of random polytopes, GAFA 15 (2005), 1284–1318, §8.1 p.1311](https://doi.org/10.1007/s00039-005-0541-8) asks whether the expected number of vertices of the convex hull of $n$ uniform independent points in a convex body is nondecreasing. [Devillers–Glisse–Goaoc–Moroz–Reitzner, ECP 18 (2013), no.23, Introduction and Theorem 1](https://arxiv.org/pdf/1211.7020#page=6) explicitly restate this for arbitrary convex bodies, prove it in the plane, and discuss the separate wider question for other face numbers. [Aiger, arXiv:2612.05819v1 (3 Dec 2026)](https://arxiv.org/html/2612.05819v1) proves the $d=3$ case (there it implies all face counts). His lift-zonotope, folded integration and cap-moment subsolution method is the key precedent. We extend that method to every $d\ge4$, using higher-dimensional slice coupling and a new dimension-uniform scalar estimate. This completes Vu's **vertex** question, not the general $f$-vector problem.

**Theorem.** If $K\subset\mathbf R^d$, $d\ge2$, is any convex body and $P_n$ is the convex hull of $n$ iid uniform points in $K$, then $\mathbb E f_0(P_{n+1})>\mathbb E f_0(P_n)$ for every $n\ge1$. In dimension one the count is $\min(n,2)$ almost surely. For $d\ge4,\ n\ge d+1$, one uniform positive lower bound on the difference, with $k=n-d-1$, is
$$ (d+1)\binom n{d+1}\int_0^{1/2} w^k\left[(1-w)^d-w^d-dw^{d-1}(1-2w)\right]dw. \tag{1}$$
For $n\le d$ affine independence is immediate. The already-known $d=2,3$ results above handle those dimensions. The proof below treats $d\ge4$ with no smoothness or symmetry assumption.

## 1. A weighted moment of the lift zonoid

By translation and dilation, take volume $1$ and centroid $0$. For $w\in(0,1)$ put
$$E_w=\{\int_K x a(x)\,dx:0\le a\le1,\ \int_K a=w\},\quad B_w=w^{-1}E_w,\quad v(w)=|B_w|,\quad Q(w)=v(w)-wv'(w).$$
These are compact convex sets by weak-* compactness; replacing $a$ by $1-a$ gives $E_{1-w}=-E_w$. If $u$ is a unit vector, let $t(u,w)$ be the cutoff for the upper $u$-cap of volume $w$, and $b(u,w)$ its barycenter. The section-volume function is positive in the interior of the projection interval, so $t$ is unique and jointly continuous in $(u,w)$ by dominated convergence at bounding hyperplanes. The cap indicator maximizes the support functional for $E_w$ uniquely up to null sets: subtract $t$ from $x\cdot u$ and compare the two sign regions. Thus $b(u,w)$ is the unique support point, and $h(u,w):=h_{B_w}(u)=u\cdot b(u,w)>0$ because the conditional upper-tail mean of a nonconstant centered linear marginal is strictly positive. Quantile integration gives 
$$\partial_w h(u,w)=(t(u,w)-h(u,w))/w,$$
continuously in $(u,w)$.

Each boundary point of $B_w$ has a unique normal too. If $b(u,w)=b(u',w)$, the cap density for $u'$ maximizes also the $u$-functional, hence the two open caps agree a.e. in $\operatorname{int}K$; differing cutting planes or opposite senses would give an open difference there. Thus $u=u'$. For a unit ray $e$, the radial function $r(e,w)$ is the minimum of $h(u,w)/(u\cdot e)$ over $u\cdot e>0$. On a compact $w$-interval the minimizers stay away from $u\cdot e=0$, since the support has a positive uniform lower bound and $B_w\subset K$ has bounded radius. Uniqueness and the two minimizing inequalities before and after a change of $w$ give $r'=h'/(u\cdot e)$ at the minimizing $u$, continuously in $(e,w)$. In particular $v$ is $C^1$ and
$$Q(w)=\frac1d\int_{\mathbf S^{d-1}}r(e,w)^d\,[d+1-dt(u,w)/h(u,w)]\,de. \tag{2}$$

Let $V_n=\mathbb E|P_n|$. The dimension-free extension of Aiger's weighted lift identity is
$$V_n=(d+1)\binom n{d+1}\int_0^1 (1-w)^{n-d-1}|E_w|\,dw,\qquad n\ge d+1. \tag{3}$$
For completeness, write $Z_N=N^{-1}\sum_{i=1}^{N}[0,(1,X_i)]$. By general position, every facet of this zonotope is indexed by a $d$-subset $I$ and a choice of one of the two unit normals $u$ to the affine span of $\{X_i:i\in I\}$, with offset $t=u\cdot X_i$. Its free generators are those indexed by $I$ and the remaining coefficients are $1$ precisely when $u\cdot X_j>t$. The first coordinate on this facet is $(B+\sum_{i\in I}a_i)/N$, with $a\in[0,1]^d$, and $B$ the number of such other sites. The signed projected area factor for the first-coordinate flux is $-\operatorname{sgn}(t)N^{-d}|\det(X_i:i\in I)|$ because the facet normal is proportional to $(-t,u)$ and projection deletes the first coordinate. We may ignore $t=0$, a null event. Apply divergence to the field $(-(1-w)^{n-d},0,\ldots,0)$ on $Z_N$. Its volume integral is $(n-d)\int_0^1(1-w)^{n-d-1}|Z_N\cap\{x_0=w\}|_d\,dw$. The facet formula gives the same signed determinant with positive $\operatorname{sgn}(t)$, multiplied by $N^{-d}$ and the integral of $(1-(B+\sum a_i)/N)^{n-d}$ over the parameter cube. Given the $d$ sites, $B$ is binomial with parameters $N-d$ and the mass $W$ of the upper cap in direction $u$ above the facet plane. Hence the cube integral tends in mean to $(1-W)^{n-d}$; determinants are uniformly bounded. After summing, $\binom Nd/N^d\to1/d!$. Finally the signed pyramid formula for the sample hull, valid even when it omits the origin by divergence applied to $x/d$, gives $V_n/\binom nd$ as exactly this limit: each potential facet contributes $\operatorname{sgn}(t)|\det(X_i:i\in I)|/d!$ if all its other sites are on the lower side. Both orientations are included.

For the volume integral, the support function of the horizontal slice of $Z_N$, identified in $\mathbf R^d$, is
$$\min_{|s|\le R}\left[ws+N^{-1}\sum_i (u\cdot X_i-s)_+\right],\qquad K\subset RB^d.$$
This follows by selecting the top sample projections, fractionally at the cutoff; the population version is $h_{E_w}(u)$. The sample integrands converge uniformly in $(u,s)$ by the strong law on a dense net and the uniform Lipschitz bound. Hence the slices converge in Hausdorff distance, are uniformly bounded, and dominated convergence gives the claimed volume-integral limit both pathwise and in expectation. Now $(n-d)\binom nd=(d+1)\binom n{d+1}$, proving (3).

## 2. Positive kernel for the finite-sample difference

Fix $n\ge d+1$, $k=n-d-1$, $C=(d+1)\binom n{d+1}$. Efron's identity gives the desired difference as $1-[(n+1)V_n-nV_{n-1}]$. Folding (3) at $1/2$ by $|E_{1-w}|=|E_w|$ shows the expression in square brackets equals
$$ C\int_0^{1/2}G'(w)\frac{v(w)}w\,dw,
\quad G(w)=w^{d+2}(1-w)^k+w^{n+1}-\frac{k}{n}w^n. \tag{4}$$
Indeed $n\binom{n-1}{d+1}=k\binom n{d+1}$, and differentiating $G$ gives the corresponding folded density times $w^{d+1}$; for $k=0$ the lower-volume term is zero and $G'=2(n+1)w^{d+1}$. The kernel $\mathcal K=G/w^2$ is strictly positive on $(0,1/2]$. It is $2w^d$ for $k=0$; for $k\ge1$ it is
$$w^d(1-w)\big[(1-w)^{k-1}-w^{k-1}\big]+\frac{d+1}{n}w^{n-2}.$$
At the midpoint $v'(1/2)=-2dv(1/2)$ from the symmetry of $w^dv(w)$, i.e. $Q(1/2)=(d+1)v(1/2)$. The endpoint at zero in integration by parts vanishes since $v\le1$. Therefore (4) equals
$$ C\left[\frac{2^{-(n-1)}}n Q(1/2)+\int_0^{1/2}\mathcal K(w)Q(w)\,dw\right]. \tag{5}$$
We will show $Q(w)<1$ on this entire half interval. For normalization, $C^{-1}=\int_0^{1/2}[w^d(1-w)^k+w^k(1-w)^d]\,dw$. The difference between this and $2^{-(n-1)}/n+\int\mathcal K$ equals the integral in (1), because 
$$\int_0^{1/2}d w^{n-2}(1-2w)\,dw=\frac{d}{n(n-1)2^{n-1}},
\qquad n-1-k=d.$$
Its integrand is strictly positive for $0<w<1/2$ by strict convexity of $a\mapsto a^d$. Thus $Q<1$ in (5) implies (1).

## 3. A dimension-free cap inequality

For a fixed $w\in(0,1/2]$, choose a ray $e$ and the support normal $u$ at $b(u,w)=r(e,w)e$. Let $z$ be the boundary point of $K$ on the same ray, $x=r(e,w)/|z|\in(0,1)$, $\delta=1-x$, and $\tau=1-t(u,w)/(u\cdot z)$. The strict inequality $x<1$ holds because a uniform positive-volume cap has an interior barycenter. Reflect to $D=z-K$. The linear functional $U(y)=u\cdot y/(u\cdot z)$ has mean $1$ on $D$, and its lower $\tau$-cap has mass $w$, centroid $\delta z$ and $U$-mean $\delta$. An outer support normal to $K$ at $z$ defines another linear functional $V(y)=\nu\cdot y/(\nu\cdot z)$, nonnegative on $D$, with the same means $1$ and $\delta$. Denominators are positive because both supporting bodies have the origin inside. Write $\eta=\tau-\delta>0$ and let $\gamma=(1-w\delta)/(1-w)>\tau$ be the mean of either functional on the complementary bulk. We prove
$$\eta<\frac{1-x^d}{d x^{d-1}}. \tag{6}$$
Since $t/h=(1-\tau)/x$, this is exactly $x^{-d}>d+1-dt/h$. Multiplying by $r^d$ in (2) and integrating then gives $Q(w)<|K|=1$.

Use linear coordinates with $U=s$, choosing the slice measure so that volume disintegrates as $ds$ times transverse measure. Write $s\in(a,b)$ for the interior projection interval, $A(s)=F(s)^{d-1}$ for slice volume, $m(s)$ for the slice mean of $V$, and $M(s)=A(s)m(s)$. Nonempty interior slices have positive $A$. For $s_\theta=(1-\theta)s_0+\theta s_1$, there is the strengthened slice concavity
$$M(s_\theta)\ge[(1-\theta)F(s_0)+\theta F(s_1)]^{d-1}
[(1-\theta)m(s_0)+\theta m(s_1)]. \tag{7}$$
When $U,V$ are proportional, this is ordinary Brunn–Minkowski in the slices, multiplied by their nonnegative linear $V$-values. Otherwise choose a transverse coordinate $r$ with $V(s,r)=c_0s+c_1r$. At fixed $s$ disintegrate $A(s)$ over $r$ with fiber volumes $\sigma_s(r)$. These are positive continuous in the interior of their interval by Brunn–Minkowski. Couple equal normalized quantiles $p\in(0,1)$ of the two slice $r$-marginals, so $r_i'(p)=A(s_i)/\sigma_{s_i}(r_i(p))$. On the interpolated coordinate $r_\theta(p)=(1-\theta)r_0(p)+\theta r_1(p)$, BM in dimension $d-2$ followed by Hölder gives
$$\sigma_{s_\theta}(r_\theta)r_\theta'
\ \ge\ \big(\sum_i a_i \sigma_{s_i}(r_i)^{1/(d-2)}\big)^{d-2}
\sum_i \frac{a_iA(s_i)}{\sigma_{s_i}(r_i)}
\ \ge\ \big(\sum_i a_i A(s_i)^{1/(d-1)}\big)^{d-1},$$
where $a_0=1-\theta,\ a_1=\theta$. Multiply by the nonnegative interpolated $V$-value and integrate $p$; the interpolated coordinates cover a subset of the target slice, proving (7). Endpoint quantiles are unnecessary: change variables on compact subintervals of $(0,1)$ and use monotone convergence. Ordinary BM also gives concavity of $F$. From (7), $M((1-\theta)s+\theta t)\ge (1-\theta)^d M(s)$; using a comparison point to each side of a fixed compact interior interval gives local Lipschitz continuity of $M$ by two such bounds (all slice volumes and $V$-values are bounded).

Set $W(s)=\int_a^s A(t)dt$, $W_1(s)=\int_a^s W(t)dt$, $\theta(s)=W_1(s)/W(s)$ and $q=(1-w)^{1/d}$. Both $W^{1/d}$ and $(1-W)^{1/d}$ are concave by applying BM to nested lower and upper caps respectively. The following three estimates record the needed cone constants:
$$\begin{gathered}
\frac{1}{1-w}\int_\tau^b F(t)A(t)\,dt\ \ge \frac d{d+1}q\sup_{a<s\le\tau} F(s),\\
\theta'(s)\ge\frac1{d+1}\quad(a<s\le\tau),\qquad \theta(\tau)=\eta,\\
x/\eta\ge d(1-w^{1/d})/w^{1/d}. \tag{8}
\end{gathered}$$
For the first line put $g_+=(1-W)^{1/d}$. Then $-g_+'=(F/g_+)^{d-1}/d$ is nondecreasing, so $F(t)\ge g_+(t)\sup_{s\le\tau}F(s)$ for $t\ge\tau$, since $g_+\le1$. Integrate against $A\,dt=-d g_+^{d-1}dg_+$. For the second line, put $g=W^{1/d}$. The tangent upper bound for $g$ to the left of $s$ has a zero at or left of $a$; integrating its $d$-th power from its zero to $s$ gives $W_1(s)\le g(s)^{d+1}/((d+1)g'(s))=dW(s)^2/((d+1)A(s))$. Differentiation gives the bound on $\theta'$, and integration by parts on the cap gives $W_1(\tau)=w\eta$. For the third line, the tangent upper bound at $\tau$ on the right, integrated up to where that tangent reaches $1$, gives
$$(1-w)(\gamma-\tau)=\int_\tau^b(1-W(t))\,dt\ge \frac{d-(d+1)w^{1/d}+w^{(d+1)/d}}{(d+1)g'(\tau)}.$$
Use $1/((d+1)g'(\tau))\ge\eta/w^{1/d}$ from the second-line calculation, and $x=(1-w)[\eta+(\gamma-\tau)]$, to obtain (8).

Let $N(s)=\int_a^s M(t)dt$. Differentiate (7) at the locally Lipschitz points in the direction of a fixed bulk slice at $t>\tau$:
$$(t-s)M'(s)\ge[(d-1)F(t)/F(s)-d]M(s)+A(s)m(t).$$
Integrate from $a+\epsilon$ to $s\le\tau$, use $F(s')\le\sup_{a<v\le\tau}F(v)$ on this interval, integrate the left side by parts and discard the nonnegative starting boundary term on the right. Send $\epsilon\downarrow0$, average $t$ against $A(t)/(1-w)$, and use (8). This gives
$$(\gamma-s)N'(s)+\alpha N(s)\ge \gamma W(s),\qquad \alpha=d+1-\frac{d(d-1)}{d+1}q.$$
Put $Y=\gamma-s>0$, $c=\frac{d+1}{d+2}(1+\alpha)=d+1-\frac{d(d-1)}{d+2}q$, and $\widetilde N=\gamma W_1/(Y+c\theta)$. Direct differentiation shows that, after multiplication by $(Y+c\theta)^2/\gamma$, the subsolution residual $Y\widetilde N'+\alpha \widetilde N-\gamma W$ is
$$ W_1\big[(\alpha-c)(Y+c\theta)+Y-cY\theta'\big]
 =W_1\left[cY\left(\frac1{d+1}-\theta'\right)+c(\alpha-c)\theta\right]<0.$$
Here $\alpha-c<0$ and (8) applies. Thus $Y^{-\alpha}(N-\widetilde N)$ is strictly increasing from limiting value zero at $a$; positivity at $\tau$ yields
$$\frac{\gamma}{\delta}-\frac{\gamma-\tau}{\eta}<c. \tag{9}$$

## 4. Scalar contradiction in every $d\ge4$

Suppose (6) fails, and put $z_0=1-x^d\in(0,1)$. The last bound of (8) implies $z_0\le w^{1/d}$, so $x\ge x_d=(1-2^{-1/d})^{1/d}$ and $q^d\le1-z_0^d$. On substituting $\gamma=\delta+x/(1-w)$ and the hypothesized lower bound for $\eta$ into (9), and multiplying by $1-w$, we obtain
$$\psi_d(x):=\frac{\sum_{j=0}^{d-1}j x^j}{\sum_{j=0}^{d-1}x^j}
<(d-1)q^d\left(1-\frac d{d+2}q\right)
\le \frac{d-1}{d+2}(2-z_0^d). \tag{10}$$
For the first inequality, the left side of (9) is $2+\frac{x}{1-w}(1/\delta-1/\eta)$; multiplying this latter difference by $x$ and replacing $\eta$ by $(1-x^d)/(d x^{d-1})$ gives precisely $\psi_d(x)$. The last bound uses $q^{d+1}\ge (1+1/d)q^d-1/d$ by convexity, then $q^d\le1-z_0^d$.

The truncated geometric mean $\psi_d(x)$ increases in $x$ (its derivative times $x$ is the variance) and in $d$ (the new weight is at a larger index). The minimum permitted $x_d$ increases for $d\ge3$: with $u=\log 2/d$, $\log x_d=u\log(1-e^{-u})/\log2$, whose derivative in $u$ is negative since $u<1/e$ and $u/(e^u-1)\le1$. For $d=4$, if $x\ge2/3$, then $\psi_4(x)\ge66/65>1$, whereas the right side is at most $1$. Otherwise $x\ge x_4>3/5$ and $z_0>4/5$, so the left side is at least $\psi_4(3/5)=123/136>9/10$, whereas the right side is at most $1-\tfrac12(4/5)^4<9/10$.

For $d=5,6,7,8$ use these rational checks; in each row $1-r^d>s$, $2s^d>1$, hence $x_d>r$:
| $d$ | $r$ | $s$ | $\psi_d(r)$ | bound to exceed |
|---:|---:|---:|---:|---:|
| 5 | $13/20$ | $7/8$ | $485264/404101$ | $8/7$ |
| 6 | $2/3$ | $9/10$ | $946/665$ | $5/4$ |
| 7 | $7/10$ | $91/100$ | $5215644/3058819$ | $4/3$ |
| 8 | $73/100$ | $459/500$ | $681663969057079/340501478077997$ | $2$ |

The first three bounds dominate the right side of (10) in their dimensions. The last row, together with the two monotonicities, gives $\psi_d(x)>2$ for every $d\ge8$, again stronger than (10) permits. The $d=4$ check $x_4>3/5$ follows from $2(1-(3/5)^4)^4>1$. This proves (6), and finishes Vu's all-dimensional vertex assertion.
