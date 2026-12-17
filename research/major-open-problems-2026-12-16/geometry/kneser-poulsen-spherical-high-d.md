# Uniform spherical contractions in high dimensions away from a right-angle separator

**Theorem.** For every $\eta>0$ there is $d_0(\eta)$ such that for every $d\ge d_0(\eta)$, every $N$, and any common geodesic cap radius $r\in[0,\pi]$ on $S^d$, both Kneser–Poulsen comparisons hold if
$$
 d_S(q_i,q_j)\le\alpha\le d_S(p_i,p_j)\quad(i\ne j),
 \qquad 0<\alpha,\quad \cos\alpha\ge\eta .
$$
Thus the surface measure of the union cannot increase and that of the intersection cannot decrease. The separator may tend to zero. This argument does **not** give a dimension threshold uniform up to $\alpha=\pi/2$.

We use the [spherical bridge proved in the companion note](kneser-poulsen-spherical-bridge.md) and the small-cardinality spherical result of [Wu and Peng, Theorem 1.1](https://hexagonmath.org/pdf/2612.00270v1). Apart from the spherical code bound quoted below, these are the only comparison inputs.

## 1. Parameters and cap estimates

By complementation and the bridge, the remaining task is union comparison at $r<\pi/2$. Suppose a sequence of counterexamples has $d\to\infty$. Use the notation
$$
 \beta_d=\cos\alpha,\qquad \sigma_d=(1-\beta_d)/2,\qquad
 H=\cos r,\qquad S=1-H^2,\qquad
 u_d=\sigma_d/S,\qquad X_d=N^{2/d}.
$$
The squared separating chord length is $4\sigma_d$. Disjoint source interiors settle $r\le\alpha/2$; the bridge settles $S\ge2\sigma_d(N-1)/N$. Also Wu–Peng settle $N\le d+4$. Hence we may and do suppose
$$
 N>d+4,\qquad 1/2<u_d<1,\qquad H^2\ge\beta_d\ge\eta.
$$
Take limits along a subsequence
$$
 \beta_d\to\beta\in[\eta,1],\quad \sigma_d\to\sigma,\quad
 u_d\to u\in[1/2,1],\quad X_d\to X\in[1,\infty].
$$
Set
$$
 c=2(u-\sigma),\qquad v=\frac c{1+\beta},\qquad
 \beta\le c\le1+\beta .
$$
For squared chords $4\sigma_d x$, set
$$
 D_d(x)=\frac{1-u_d x}{1-\sigma_d x},\qquad D_d(1)\to1-v.
$$

Use probability surface measure, writing $B_d(h)$ for the measure of a cap with height threshold $h$. For $h\in(0,1)$, slicing in the axial coordinate yields
$$
 B_d(h)=a_d\int_0^{1-h^2} y^{d/2-1}(1-y)^{-1/2}\,dy,
 \qquad a_d=\frac{\Gamma((d+1)/2)}{2\sqrt\pi\,\Gamma(d/2)} .
$$
It is between $(2a_d/d)(1-h^2)^{d/2}$ and $1/h$ times this bound; $a_d$ and its reciprocal have at most polynomial growth. Write $\ell(x)$ for the pair intersection measure **divided by $B_d(H)$** at squared chord $4\sigma_d x$. Write $I_{ijk}$ for triple intersection measure divided by the same quantity. For any labeled family $Z$ define
$$
 L(Z)=\#Z-\frac{\text{measure of its union}}{B_d(H)}.
$$
Thus our counterexamples have $L(P)>L(Q)$.

For $0\le x\le 2$, the pair intersection lies in the cap about the normalized midpoint of the two normals with threshold $H/\sqrt{1-\sigma_d x}$. It follows that
$$
 \ell(x)\le\eta^{-1/2}(D_d(x)_+)^{d/2}.
 \tag{1}
$$
Beyond $x=1/u_d$ the intersection has zero measure by angular separation.

For $0\le x\le1$ we also have
$$
 \frac{\ell(x)}{\ell(1)}
 \ge \left(\frac{D_d(x)}{D_d(1)}\right)^{(d-1)/2}
 \ge 1+(1-x)
 \tag{2}
$$
for all large $d$. Indeed, let $h$ be the axial coordinate conditioned on membership in the first cap. Splitting the lens into two halves according to which scalar product is smaller, and using the other normal's projection onto the perpendicular space, gives
$$
 \ell(x)=2\,\mathbb E B_{d-1}
 \left(\frac h{\sqrt{1-h^2}}\sqrt{\frac{\sigma_d x}{1-\sigma_d x}}\right).
 \tag{3}
$$
Here thresholds at least 1 contribute zero; the coincident case follows by continuity. Write $D_h(x)$ for one minus the squared displayed threshold. At $h=H$ it equals $D_d(x)$. Where $D_h(1)>0$, $D_h(x)/D_h(1)$ is nondecreasing in $h\ge H$, and the integral formula for $B_{d-1}$ gives the ratio bound in (2) by dilation and monotonicity of $(1-y)^{-1/2}$. The final inequality follows from
$$
 \frac{D_d(x)}{D_d(1)}-1
 =\frac{(u_d-\sigma_d)(1-x)}{(1-\sigma_d x)(1-u_d)}
 \ge\eta(1-x).
$$
Moreover on any subrange where $D_d(x)$ is bounded below by a positive constant, (3) gives a uniform lower bound by $(D_d(x))^{d/2}$ times an inverse polynomial in $d$. Indeed condition on
$$
 S(1-1/d)\le 1-h^2\le S;
$$
its conditional probability is at least $1-(1-1/d)^{d/2}$ by the same increasing factor in the integral. There $D_h(x)\ge D_d(x)-O(1/d)$, uniformly since $\sigma_d/S=u_d\le1$ and $1-\sigma_d x\ge1/2$.

It follows from pair counting that
$$
 L(P)\le\binom N2\ell(1),\qquad
 \limsup (L(P)/N)^{2/d}\le X(1-v)\quad(X<\infty).
 \tag{4}
$$

## 2. Source bound independent of cardinality

For $\delta\in[0,1)$ let
$$
 K(\delta)=\exp\!\left(2[(1+y)\log(1+y)-y\log y]\right),\qquad
 y=\tfrac12\left((1-\delta^2)^{-1/2}-1\right)
$$
with $K(0)=1$. The Kabatiansky–Levenshtein bound, e.g. [Cohn–Zhao, (2.6)](https://arxiv.org/pdf/1212.5966#page=5), says that a unit vector code with pairwise inner products at most $\delta$ in dimension $d+O(1)$ has cardinality to power $2/d$ of limsup at most $K(\delta)$. The same follows for inner products at most $\delta+o(1)$ by continuity from above.

If the inner-product bound instead is $a+o(1)$ with $a<1$, the limsup is at most
$$
 K(\delta)\max\left(1,\frac{1-\delta}{1-a}\right).
 \tag{5}
$$
For $a>\delta$ take a random axis and retain a narrow band of heights $[b,b+\epsilon]$ where $\sqrt{(a-\delta)/(1-\delta)}<b<1$. For small enough fixed $\epsilon>0$, the normalized projections to the perpendicular space have pairwise inner products at most $\delta$: the numerator is at most $a+o(1)-b^2$ and the denominator at least $1-(b+\epsilon)^2$. Some axis retains at least the fraction given by the band measure, whose $2/d$ power has liminf at least $1-(b+\epsilon)^2$ by the height density. Letting $\epsilon$ and then the excess in $b$ tend to zero proves (5).

Two useful numerical consequences are
$$
 K(\delta)<\frac1{1-\delta}\quad(0<\delta\le1/2),\qquad
 K(\delta)<\frac{1+\delta}{1+\delta/3}\quad(0<\delta\le.18).
 \tag{6}
$$
Indeed $y=\delta^2/[2\sqrt{1-\delta^2}(1+\sqrt{1-\delta^2})]$. Up to $1/2$ this gives $y\le .31\delta^2$, hence
$$
 \log K(\delta)/\delta\le .62\delta(1.078-\log(.31\delta^2)).
$$
The right side minus $\delta/2$ is increasing up to $1/2$ by differentiation, and there is less than $.89$. Use $-\log(1-\delta)/\delta\ge1+\delta/2$. Up to $.18$ use $y\le.26\delta^2$ instead; then $\log K(\delta)/\delta\le .52\delta(1.009-\log(.26\delta^2))<.55$, since this is increasing. Meanwhile $(\log(1+\delta)-\log(1+\delta/3))/\delta\ge2/3-\delta/2$.

Now we claim
$$
 \limsup (L(P)/N)^{2/d}\le
 \frac{K(\beta/(1+\beta))}{1+\beta}<1 .
 \tag{7}
$$
For a source center consider neighbors with parameters $x_i$ (squared chord divided by $4\sigma_d$) in a narrow interval within $[1,2]$. Project the neighbors onto the perpendicular space to the given center, then normalize. The inner product of projected neighbors is at most
$$
 \frac{x_i+x_j-1-2\sigma_d x_i x_j}
 {2\sqrt{x_i x_j(1-\sigma_d x_i)(1-\sigma_d x_j)}} .
$$
This follows by subtracting the product of their axial coordinates $1-2\sigma_d x_i$ and $1-2\sigma_d x_j$ from $\beta_d$. The bound is continuous even at $\sigma=0$, since $1-2\sigma_d\ge\eta$. As the interval shrinks about $x$, the bound tends to $a=1-1/[2x(1-\sigma x)]$. Apply (5) with $\delta=\beta/(1+\beta)$. Counting pair losses by (1) on a fixed finite mesh and then refining it gives a limsup at most $K(\delta)$ times the maximum over $1\le x\le2$ of
$$
 \max\left(1,\frac{x(1-\sigma x)}{1-\sigma}\right)
 \left(\frac{1-u x}{1-\sigma x}\right)_+ .
$$
Here intervals are first taken small enough that the inner-product upper bounds stay below 1; uniform continuity justifies the refinement. Where the first factor is 1, use monotonicity of $D(x)$ and $D(1)=1-v\le1/(1+\beta)$. Otherwise use $x(1-x/2)\le1/2$ and $2(1-\sigma)=1+\beta$. This proves (7).

## 3. The triple versus two pair overlaps

For each target triple order its three normalized squared chords as $x\le y\le z\le1$. Put $R=4y^2/(4y-x)$, or zero when $y=0$. A convex combination of the three normals has squared norm at most $1-\sigma_d R$. Indeed assign weight $y/(4y-x)$ to each endpoint of the shortest chord and the remaining weight to the third vertex, then use the variance identity and $z\ge y$. Consequently, just as in (1),
$$
 I_{ijk}\le \eta^{-1/2}\big(D_d(R)_+\big)^{d/2}.
 \tag{8}
$$

The key elementary inequality is
$$
 \frac{D_d(R)_+}{D_d(x)D_d(y)}
   \le 1+\frac{1-\sigma_d/u_d}{3}.
 \tag{9}
$$
To prove it abbreviate $D=D_d$, $U=u_d$, $\Sigma=\sigma_d$. Take a maximum on $0\le x\le y\le1$ and ignore points with $D(R)\le0$ or $x=0$, where the assertion is immediate. Write $\phi=-\log D$, so the logarithm to maximize is $\phi(x)+\phi(y)-\phi(R)$, with $\phi'(w)=(U-\Sigma)/[(1-Uw)(1-\Sigma w)]$. If $x<y$ at the maximum, the partial derivative in $y$ is nonnegative, even at $y=1$. With $a=x/y\in(0,1)$, we get
$$
 \frac{1-Uy}{1-UR}\le\frac{\phi'(R)}{\phi'(y)}
 \le \frac1{R_y}=\frac{(4-a)^2}{8(2-a)}.
$$
Subtract 1 and use $(R-x)/(R-y)=(2-a)^2/a$ to obtain
$$
 \frac{U(R-x)}{1-UR}\le a(2-a)/8\le1/8.
$$
Thus $\phi'(R)/\phi'(x)\le(9/8)^2$, while $R_x=4/(4-a)^2\le4/9$. The derivative in $x$ is strictly positive, impossible. On the diagonal put $p=Uy$, $k=\Sigma/U$. After clearing positive denominators the required difference is
$$
 (4-k)(1-4kp/3)(1-p)^2-(3-4p)(1-kp)^2
 =(1-k)\left[(1-k)(2p-1)^2+
 k(1-p)(16p^2-13p+3)/3\right]\ge0,
$$
proving (9).

Suppose now that
$$
 X<\infty,\qquad X(1-v)(1+c/3)<1 .
 \tag{10}
$$
We claim there is a number $\epsilon_d=o(d^{-2})$ for which every target triple satisfies
$$
 I_{ijk}\le\frac{\epsilon_d}{N\ell(1)}\,\ell(x)\ell(y).
 \tag{11}
$$
When $u<1$ the uniform lower bound after (3) and upper bounds (1),(8),(9) prove this: the $2/d$ power of the necessary coefficient has limsup at most
$$
 X(1-v)\left(1+\frac{1-\sigma/u}{3}\right)
 \le X(1-v)(1+c/3),
$$
since $u\ge1/2$. When $u=1$, positive triple measure forces $4x/3\le R<1/u_d$, hence $x\le .8$ eventually. Use $I_{ijk}\le\ell(y)$, $D_d(x)\ge.2$, and $D_d(1)\to0$ in (2) to get (11).

## 4. Low-rate deletion

Take any remaining family of $n\ge d+3$ target centers and choose one, say $i$, maximizing
$$
 M_i=\sum_{j\ne i}\ell(x_{ij}),\qquad M=\max_j M_j ,
$$
where $x_{ij}$ denotes the normalized squared chord. By (11), the sum $T_i$ of all triple overlaps incident to $i$ satisfies
$$
 T_i\le\frac{3\epsilon_d M^2}{2N\ell(1)} .
$$
Indeed, bound the product of the largest two pair overlaps by the sum of all three pair products in the triangle. Products centered at $i$ sum to at most $M^2/2$; the others sum to at most $\sum_{j\ne i}\ell(x_{ij})M_j\le M^2$. Under the uniform law on cap $i$, let $m$ count the other caps containing the point. The loss removed by deleting $i$ is exactly
$$
 \Pr(m>0)\ \ge\ \frac{(\mathbb E m)^2}{\mathbb E m^2}
 =\frac{M^2}{M+2T_i}
 \ge \frac M{1+3\epsilon_d M/(N\ell(1))}.
 \tag{12}
$$

Every $d+3$ subset of these centers admits an affine dependence in $\mathbb R^{d+1}$. On it, let $w$ be a Euclidean unit dependence vector and let $A$ have entries $1-x_{ij}$ off the diagonal and zero on it. The normalized squared-distance matrix gives
$$
 0=w^T(\mathbf1\mathbf1^T-I-A)w=-1-w^TAw,
$$
so $\sum_{i<j}(1-x_{ij})\ge1/2$. Averaging over the subsets and then over centers, using (2), gives
$$
 M\ge(n-1)\ell(1)\left(1+\frac1{(d+2)(d+3)}\right).
$$
Insert this into the increasing right side of (12). The loss removed is strictly more than $(n-1)\ell(1)$ for all sufficiently large $d$, uniformly in $n\le N$. Deleting the same label from the source costs at most $(n-1)\ell(1)$ by the union bound. Repeat to $d+2$ labels, where Wu–Peng gives the comparison. Adding the strict improvements contradicts failure. This handles (10).

In particular, when $\beta\le .18$, apply the spherical code bound directly to $P$. Then $X\le K(\beta)<(1+\beta)/(1+\beta/3)$ by (6). Since $(1-c/(1+\beta))(1+c/3)$ decreases for $c\ge\beta$, this implies (10).

## 5. Higher rates: a common test cap

We are left with $\beta>.18$. There exists a unit vector $e$ with $e\cdot q_i\ge\sqrt{\beta_d}$ for every target: take the nearest point of their convex hull to the origin and normalize it, using that every convex combination has squared norm at least $\beta_d$.

For fixed $0\le b<1$, consider the test cap with center $e$ and threshold
$$
 t_d=\sqrt{\beta_d}H+\sqrt{(1-\beta_d)S}\,b .
$$
Here $1>t_d\ge\eta$. The $2/d$ power of its area relative to $B_d(H)$ tends to
$$
 Z=\lim\frac{1-t_d^2}{S}
   =1+c-2\sqrt{\beta c}\,b-(1-\beta)b^2 .
$$
The intersection of the test cap with any target cap, relative to $B_d(H)$, has $2/d$ power of liminf at least $1-b^2$, uniformly in the target. Indeed the smallest overlap occurs at scalar product $\sqrt{\beta_d}$: for two candidate normals of the target cap, reflection in their bisector hyperplane pairs the two set differences, with larger $e$-coordinate on the side of the closer normal. At the worst scalar product, condition on the target axial coordinate $h$ in the same range $S(1-1/d)\le1-h^2\le S$ as in §1. The conditional threshold in the perpendicular sphere is
$$
 \frac{t_d-\sqrt{\beta_d}h}{\sqrt{(1-\beta_d)(1-h^2)}}\le\frac b{\sqrt{1-1/d}} .
$$
The cap integral then gives the claimed liminf.

Sum the multiplicities inside the test cap and subtract its total measure. After normalization by $N B_d(H)$ this lower-bounds $L(Q)/N$. Thus to beat $L(P)$ it suffices to find $b$ with
$$
 1-b^2>Z/X,\qquad
 1-b^2>\limsup(L(P)/N)^{2/d}.
 \tag{13}
$$
Indeed the normalized overlap term then dominates the sum of the subtracted term and $L(P)/N$ exponentially.

If $X>1+c$ (including $X=\infty$), take $b=0$ and use (7). For $X=1+c$, take $b$ small and positive, since $Z$ falls linearly. Otherwise failure of (10) leaves
$$
 X_0:=\frac1{(1-v)(1+c/3)}\le X<1+c,\qquad 0<v<1.
$$
Since $c\ge\beta$, $(1+c)(1-v)\le1$. Set $b_*=\sqrt{1-X(1-v)}\in(0,1)$, so $1-b_*^2=X(1-v)$. We will show that at $b=b_*$ one has
$$
 g(X):=X^2(1-v)-1-c+2\sqrt{\beta c(1-X(1-v))}
            +(1-\beta)(1-X(1-v))>0.
 \tag{14}
$$
This means $X(1-b_*^2)>Z$. Decreasing $b$ slightly then gives (13) by (4).

## 6. Checking (14)

At $X_0$ we have $1-X_0(1-v)=c/(3+c)$, hence
$$
 \frac{g(X_0)}c=
 \frac{9(1+\beta)/(1+\beta-c)/(3+c)^2-1}c
      -1+\frac{1-\beta}{3+c}+2\sqrt{\frac\beta{3+c}} .
$$
At fixed $\beta$ the right side is increasing in $c\in[\beta,1+\beta)$. Indeed putting $y=c-\beta$, the derivative of the first three terms is
$$
 \frac{\beta^2+12\beta+15+(15-5\beta-2\beta^2)y+
 (6+\beta+\beta^2)y^2+\beta y^3}
 {(3+c)^3(1-y)^2}
 \ge \frac{15}{(3+c)^3},
$$
which dominates $\sqrt\beta/(3+c)^{3/2}$ since $3+c\le5$. At $c=\beta$ the desired positivity reduces to
$$
 2\sqrt\beta(3+\beta)^{3/2}>2\beta^2+9\beta+3.
$$
Subtracting squares gives $3(5\beta^2+18\beta-3)>0$ for $\beta>.18$.

At the other endpoint put $w=1-(1+c)(1-v)$. We have $0\le w\le c/(3+c)$, and
$$
 g(1+c)=-(c+\beta)w+2\sqrt{\beta c w}\ge0 .
$$
Indeed $(c+\beta)^2/(3+c)\le(1+2\beta)^2/(4+\beta)<4\beta$ for $\beta>.18$. Finally,
$$
 \frac{g'(X_0)}{1-v}=2 X_0-(1-\beta)-\sqrt{\beta(3+c)}>0
$$
because $X_0\ge (1+\beta)/(1+\beta/3)\ge1+\beta/2$ and $1+2\beta>\sqrt{5\beta}$. Also $g''$ decreases on the open interval by direct differentiation. Hence $g'$ can change sign only from positive to negative there. The endpoint bounds imply (14) including at $X=X_0$, with the right endpoint excluded.

Every limiting regime has led to contradiction, proving the claimed uniformity in $r,N,\alpha$ subject to the given lower bound on $\cos\alpha$. $\square$
