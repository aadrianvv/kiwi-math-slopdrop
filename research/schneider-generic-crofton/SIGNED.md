# Signed Crofton measures without smoothness, via even multipliers of convex Hessians

Research draft. Proposed argument, not externally reviewed.

**Theorem.** For every origin-symmetric convex body $K\subset\mathbb R^n$ with nonempty interior, $(IK)^\circ$ is a generalized zonoid: its support function is the cosine transform of a finite even **signed** measure. In particular every finite-dimensional normed space of dimension $n\ge2$ admits a signed Crofton measure for Busemann $(n-1)$-area. No smoothness of the norm is assumed.

For the equivalence see [Schneider, Theorem 5.1](https://home.mathematik.uni-freiburg.de/rschnei/Wuhan.pdf#page=18); for the sufficiently smooth case see [Oberwolfach Report 04/2010, p. 152](https://ems.press/content/serial-article-files/46262#page=12). The absence of a *positive* measure in a generic space is a different issue. For $n=2$ even positivity follows since all symmetric planar bodies are zonoids. We treat $m=n-1\ge2$ below.


**Additional structure.** For $m\ge2$ write $h$ for the gauge, $f=h^{-m}$, $H=1/R f$ and $\mu=C^{-1}H$ with the normalizations of Section 2. Under fixed inner and outer ball bounds on $K$, the total variation of $\mu$ and the $L^p$ norm of the density of its **negative part** are uniformly bounded for some $p=p(m)>1$. In particular the singular part is nonnegative. More precisely, with singular parts taken relative to spherical area,
$$
 (\min H^2)(-\Delta_S f)_{\rm s}
 \ \le\ m\mu_{\rm s}\ \le\
 (\max H^2)(-\Delta_S f)_{\rm s}.
$$

**Conflict with earlier statements.** This signed conclusion contradicts the [Remark in Schneider (2001), p. 269](https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.42/no.1/b42h1rsc.pdf#page=7) and the nonexistence assertion in [Schneider's CIME notes, pp. 53–54, Theorem 4.2(a)](https://home.mathematik.uni-freiburg.de/rschnei/CIME.R.S.29.11.04.pdf#page=54). The proof for positive measures uses the fact that every exposed face of a zonoid is a summand, which need not hold for generalized zonoids. The [Wuhan account, pp. 20–22](https://home.mathematik.uni-freiburg.de/rschnei/Wuhan.pdf#page=21) and [2010 report](https://ems.press/content/serial-article-files/46262#page=12) give the obstruction for positive measures. An independent appendix below checks the actual creased family from the 2001 paper, including the existence of its signed generating measure, by a shorter argument not using our endpoint lemma. Neither argument concerns variable Finsler metrics.

The main point is an endpoint multiplier bound. Its proof is given in detail because weak type $(1,1)$ for general data does not suffice.

## 1. An endpoint estimate for convex Hessians

Throughout, $D^2$ denotes the Euclidean Hessian on $\mathbb R^m$. Use $\widehat f(\xi)=\int e^{-i x\cdot\xi}f(x)\,dx$. Write $A:B=\operatorname{tr}(A^t B)$, $|A|$ for the Frobenius norm. For a real smooth symmetric-matrix-valued function $a(y,\theta)$, even in $\theta\in S^{m-1}$, compactly supported in $y$, define
$$
 \widehat{T_a B}(\xi)
   =\int e^{-iy\cdot\xi}a(y,\xi/|\xi|):B(y)\,dy .
\tag{1}
$$
In particular the coefficient here is frozen at the **input**. All fixed balls, cutoff supports and dimensional constants in this section can be absorbed in constants $C$. We take
$$
 s=m/2+1/8,\qquad
 \sup_y\|a(y,\cdot)\|_{H^s(S^{m-1})}\le A_0,\quad
 \|a\|_{C^N}\le M,\qquad 0<A_0\le M,
$$
where a sufficiently large fixed $N$ depending only on $m$ suffices (for example $100(m+1)$).

**Lemma.** Let $f$ be smooth convex, equal to a fixed positive multiple of $|x|^2$ outside a fixed ball, with $|f|$ and $|\nabla f|$ uniformly bounded on that ball. On each fixed ball $B_*$,
$$
 \|T_a D^2 f\|_{L^1(B_*)}\le C A_0(1+\log(M/A_0))^2.
\tag{2}
$$
The constant does not use higher derivatives of $f$.

### 1.1. Elementary multiplier bounds

By scaling $a$ we take $A_0=1$, $M\ge1$. On $L^2$, $T_a$ has norm at most $C$: expand in real orthonormal spherical harmonics $Y_{\ell j}$ in $\theta$ and apply Cauchy–Schwarz on the Fourier side. The factor $\sum_{\ell j}(1+\ell)^{-2s}|Y_{\ell j}(\theta)|^2$ is uniformly bounded by the addition formula since $s>(m-1)/2$. The remaining integral is bounded by Plancherel by
$$
 C\int |B(y)|^2\sum_{\ell j}(1+\ell)^{2s}|a_{\ell j}(y)|^2\,dy .
\tag{3}
$$
The same argument permits an arbitrary measurable restriction of the input and uses only the supremum of the angular Sobolev norm there.

On $B_*$ we also have weak type $(1,1)$ with constant at most $C(1+\log M)$ for compactly supported inputs. Here are details. Split into smooth annuli $|\xi|\asymp 2^k$, $k\in\mathbb Z$, by a dyadic partition of unity. The kernel $K_{k,y}(z)$, $z=x-y$, has
$$
 \int_{|z|>R}|K_{k,y}(z)|\,dz\le C(1+2^kR)^{-1/8},\qquad
 \|\nabla_z K_{k,y}\|_1\le C2^k .
$$
Indeed at scale one the compactly supported annular symbol has $H^s(\mathbb R^m)$ norm bounded by $C$ in polar coordinates, also after multiplication by a coordinate. Apply weighted Cauchy–Schwarz and Plancherel, then scale. Also
$\|K_{k,y}-K_{k,y'}\|_1\le CM|y-y'|$
by the same reasoning. For $r=|y-y'|$ integrate the kernel difference at $x-y,x-y'$ over $x\in B_*$, $|x-y|>2r$. The sum with $2^kr\ge1$ is bounded by the tail estimate. For $1\le2^k<1/r$, sum $C2^kr+C\min(1,Mr)$; this costs $C(1+\log M)$, also when $r<1/M$ since $Mr\log(1/(Mr))$ is bounded. The remaining $2^k<1$ cost $O(1)$ by the pointwise bound $C2^{km}$ on a set of bounded volume. This proves the integral Hörmander difference bound. The usual cube decomposition at height $t$ now gives the claimed weak estimate: the good part costs $C\|B\|_1/t$ by (3), the enlarged bad cubes have volume of that order, and off them subtract the kernel at each cube center and use the difference bound on each mean-zero bad part. One may first use finite annular sums, then pass by $L^2$ convergence for $L^1\cap L^2$ inputs. In particular, if $\|B\|_1\le C$ and $\|B\|_\infty\le C\lambda$, $\lambda\ge2$, integration of the distribution bound up to height $\lambda$ and of the $L^2$ bound above it gives
$$
 \|T_a B\|_{L^1(B_*)}\le C(1+\log M)(1+\log\lambda).
\tag{4}
$$

To treat the high curvatures, extend the rank-one symbol to positive semidefinite matrices $A$ by
$$
 b_y(z)=a(y,z/|z|):(zz^t),\quad b_y(0)=0,\qquad
 \Psi_y(A)=\mathbb E b_y(Z_A),\quad Z_A\sim N(0,A).
$$
We use
$$
 \begin{split}
 |\Psi_y(A)|&\le C\operatorname{tr}A,\\
 |\Psi_y(A)-\Psi_y(B)|&\le CM |A-B|,\\
 |\Psi_y(A)-c\operatorname{tr}A|
 &\le CM\big(|y-y_0|\operatorname{tr}A+
       \sqrt{\operatorname{tr}A\,\operatorname{tr}(P_v A)}\big),
 \end{split}
\tag{5}
$$
where $v$ is a unit vector, $P_v=I-vv^t$, $c=a(y_0,v):(vv^t)$. The first bound follows by angular Sobolev embedding. For the second, $b_y$ is $C^{1,1}$ with Hessian bounded by $CM$ by homogeneity. Along a positive definite covariance segment the derivative of the Gaussian average is one half the average Hessian paired with the covariance derivative, by differentiating the density and integrating by parts. Approximation gives the same bound up to singular covariances. For the last bound, evenness gives $|b_y(z)-c|z|^2|\le CM(|y-y_0||z|^2+|z||P_v z|)$; average this inequality.

### 1.2. Convex truncation at height $\lambda$

For all sufficiently large dyadic $\lambda$, let $E_\lambda$ consist of the $x$ for which
$$
 f(y)\le f(x)+\nabla f(x)\cdot(y-x)+\tfrac\lambda2|y-x|^2
 \quad\text{for all }y.
$$
This is closed and increasing. Its complement $\Omega_\lambda$ is in a fixed ball and $|\Omega_\lambda|\le C/\lambda$. Indeed subtract the support plane at $x$, obtaining a nonnegative convex function. If all ball averages of $\Delta f$ centered at $x$ are bounded by $b$, the spherical mean of the subtracted function on radius $r$ is at most $Cbr^2$, by integrating its radial derivative using the divergence theorem. Thus at any $y$ with $|y-x|=r$, its value is at most $Cbr^2$ by averaging on $B_r(y)\subset B_{2r}(x)$. Apply the weak maximal inequality to the restriction of $\Delta f$ to the fixed ball outside which it is constant; the restricted mass is uniformly bounded by the gradient bound and the divergence theorem. This also localizes the exceptional set.

Let $f_\lambda$ be the convex envelope of the infimum of the displayed upper quadratics over $x\in E_\lambda$. It is at least $f$, and agrees with $f$ in value and first derivative on $E_\lambda$. Moreover $0\preceq D^2 f_\lambda\preceq\lambda I$. Indeed the infimum has second differences at most $\lambda |z|^2$ at increments $\pm z$, and so does its convex envelope, by translating each point in an almost minimizing convex combination by $\pm z$. The two Hessian bounds in distributions imply $C^{1,1}$ regularity, for example by mollifying. On fixed balls the gradients of $f_\lambda$ are uniformly bounded by convexity and agreement with $f$ outside a fixed ball.

At a single step put
$$
 A_1=D^2 f_\lambda,\quad A_2=D^2 f_{2\lambda},\quad A=A_1+A_2,\qquad
 h=f_{2\lambda}-f_\lambda,\quad D(x)=\operatorname{dist}(x,E_\lambda).
$$
These Hessians are a.e. defined, with $0\preceq A\preceq3\lambda I$. We have
$$
 |h(x)|\le C\lambda D(x)^2,\quad
 D^2h=0\text{ a.e. on }E_\lambda,\quad
 \sup D\le C\lambda^{-1/m}.
\tag{6}
$$
The first two follow from matching first jets and a.e. differentiation at density points, and the last from the volume bound for $\Omega_\lambda$. Finally
$$
 \int_{B} e_2(A)\le C_B,\qquad
 e_2(A)=\tfrac12\big[(\operatorname{tr}A)^2-\operatorname{tr}(A^2)\big]
\tag{7}
$$
on fixed balls. For example $e_2(A)\le\det(I+A)$, while the map $x\mapsto x+\nabla(f_\lambda+f_{2\lambda})(x)$ is injective by monotonicity and takes each such ball into a uniformly bounded ball. Apply the area formula.

### 1.3. Almost rank one on most relevant balls

Choose
$$
 \alpha=\frac1{20(m+2)},\qquad
 \gamma=\frac{\alpha}{100(m+1)^2},\qquad L=\lambda^\gamma,\qquad W=L^{2m+2} .
$$
Take $\lambda$ sufficiently large in terms of $m$, so $L\ge10$. On a ball $B_r$ call $A$ thin if there is a unit $v$ with
$$
 \fint_{B_r}\operatorname{tr}(P_v A)\le \lambda^{1-\alpha}.
\tag{8}
$$
If it is not thin, then
$$
 \int_{C\lambda^\alpha B_r}e_2(A)\ge c\,\lambda^{2-2\alpha}r^m
\tag{9}
$$
with concentric enlargement. To see this, put $F=f_\lambda+f_{2\lambda}$. The set of gradients on $B_r$ cannot lie in a tube of radius $c\lambda^{1-\alpha}r$ around any affine line: otherwise the divergence theorem in its perpendicular directions gives (8) if $c$ is small enough. Hence taking two gradient values realizing a diameter on the closed ball, and one a distance at least $c\lambda^{1-\alpha}r$ off their line, gives a triangle of inradius at least $c'\lambda^{1-\alpha}r$. The inradius assertion follows by taking its longest side as base.

Translate the ball center to zero and let $V$ be the two-dimensional direction plane of this triangle. For each $y\in V^\perp$, $|y|\le r$, consider $F(y+z)$ on $V$. Its three supporting affine functions from the chosen points have values at $y$ within $C\lambda r^2$ of $F(y)$ by the Lipschitz bound on $\nabla F$. For any $q$ in the concentric half of the inscribed disk of the projected gradient triangle in $V$, we have
$$
 F(y+z)-q\cdot z\ge F(y)-C\lambda r^2+c''\lambda^{1-\alpha}r |z|.
$$
Thus the projected gradient covers that disk on the slice $|z|\le C'\lambda^\alpha r$, by minimizing the left side in its interior. The area formula on the slices and Fubini prove (9), since for a positive matrix the determinant of its restriction to $V$ is bounded by $e_2$. This includes $m=2$, with no transverse parameter.

Use dyadic cubes $Q$ of side $r\le1$ with center $x_Q$. Call a cube relevant if some $x\in Q$ has $D(x)\le 2r$ and some $y$ with $|y-x|\le Lr$ has $D(y)\ge r/L$. For such cubes $r\le C L\lambda^{-1/m}$ by (6). Put $B_Q=B(x_Q,C_m Wr)$ with a fixed sufficiently large $C_m$, and call $Q$ bad if $A$ is not thin on $B_Q$. We will use the two bounds
$$
 \sum_{Q\ {\rm relevant}} |Q|\le C L^{2m}(1+\log L)\lambda^{-1},\qquad
 \sum_{Q\ {\rm relevant,\ bad}} |Q|
 \le C L^{2m}(1+\log L)\lambda^{-2+(m+2)\alpha}.
\tag{10}
$$
Indeed the smaller ball $B'_Q=B(x_Q,C_m Lr)\subseteq B_Q$ contains a ball of radius $r/(2L)$ on which $r/(2L)\le D\le C Lr$, by the witness $y$ and the Lipschitz property of $D$. Hence $|Q|$ is bounded by $CL^m$ times the measure of that layer inside $B'_Q$. At a point in the layer there are at most $C(1+\log L)$ possible scales and at most $CL^m$ such balls per scale. Integration proves the first inequality. For the second, the union of the bad $B_Q$ has volume at most $C\lambda^{-2+(m+2)\alpha}$: apply (9) and select disjoint enlarged balls $C\lambda^\alpha B_Q$ whose fivefold expansions cover the union, using (7). The enlargements stay in a fixed ball because $\lambda^\alpha Wr\le C\lambda^{\alpha+(2m+3)\gamma-1/m}$. Repeat the layer counting on this union.

### 1.4. A summable defect at one truncation step

We claim some $\eta=\eta(m)>0$ satisfies
$$
 \|T_a D^2h-(\Psi_x(A_2)-\Psi_x(A_1))\|_{L^1(B_*)}\le C M\lambda^{-\eta}.
\tag{11}
$$
This is where evenness, rather than a bound on the Hessian mass alone, is used.

Let $P_r$ denote convolution with $r^{-m}P(\cdot/r)$, for a nonnegative Schwartz function of integral one whose Fourier transform has compact support (take a normalized squared modulus of a Schwartz function with compact Fourier support). We may and do take $P$ even. Set
$$
 F_0=T_a D^2h,\qquad
 J_r(x)=\Psi_x(P_r A_2(x))-\Psi_x(P_r A_1(x)),\qquad
 J_0(x)=\Psi_x(A_2(x))-\Psi_x(A_1(x)).
$$
The positivity of $P$ keeps the inputs positive semidefinite. For dyadic $0<r\le1/2$ use the pieces
$$
 U_r=(P_r-P_{2r})F_0-(J_r-J_{2r}).
$$
We record the kernel estimates used below. On an input matrix the kernel of $(P_r-P_{2r})T_a$ is bounded by
$$
 C M r^{-m}(1+|x-y|/r)^{-m-2}.
\tag{12}
$$
After transferring the two derivatives of $h$ to the kernel by integration by parts in $y$, the bound gets an additional factor $r^{-2}$ for $r\le1$. Indeed the radial frequency cutoff $\widehat P(r\xi)-\widehat P(2r\xi)$ vanishes to order two at zero. At scale one split the compact frequency support further into annuli of radii $2^j\lesssim1$. Integration by parts on each rescaled annulus gives
$CM 2^{j(m+2)}(1+2^j|z|)^{-m-5}$
for the inverse transform, $z=(x-y)/r$. Summing gives (12). Derivatives in the coefficient variable cost at most the same $M$, while derivatives on $z$ supply factors $r^{-1}$ and bounded powers of $2^j$. The kernel of $(I-P_r)T_a$ away from $|x-y|\le r$ satisfies the same bound (12), adding the annuli $2^j\gtrsim 1$ with $CM2^{jm}(1+2^j|z|)^{-m-5}$. In particular no pointwise singular kernel estimate at the origin is used for this last operator. All these estimates use only the indicated finite number of derivatives.

By the derivative version of (12), (5) for $J_r$ and $J_{2r}$, and the analogous elementary bounds for $D^2 P_r$, we have
$$
 |U_r(x)|\le C M\lambda\int
 r^{-m}(1+|x-y|/r)^{-m-2}(D(y)/r)^2\,dy.
\tag{13}
$$
For the part $P_1 F_0-J_1$ on $B_*$, the low-frequency inverse kernel and its derivatives in the input are bounded by $CM$ by compact Fourier support. Thus this part costs at most $CM\|h\|_1\le CM\lambda^{-2/m}$ using (6).

At $x\in\Omega_\lambda$ select $r_x$ dyadic with $r_x/2<D(x)\le r_x$ (so $r_x\le1/2$ for large $\lambda$). Telescope
$$
 F_0-J_0=(P_1 F_0-J_1)+\sum_{r_x\le r\le1/2} U_r
             +\big[(I-P_{r_x})F_0-(J_0-J_{r_x})\big].
\tag{14}
$$
For almost every $x\notin\Omega_\lambda$ use all dyadic pieces, without the bracketed term, by Lebesgue differentiation. Thus each ordinary piece is counted only where $D(x)\le r$ and each bracket only where $D(x)>r/2$ for its scale.

**Irrelevant cubes.** A bracket can only occur on a relevant cube at that scale, taking $y=x$. For the ordinary pieces we refine (13). At scale $r$ insert a smooth cutoff in the input variable $y$ separating $D(y)\le r$ from $D(y)\ge 3r$, obtained by convolving the indicator of $\{D\le 2r\}$ with a smooth probability bump of radius $r/2$. Its derivatives of orders $i\le2$ are bounded by $Cr^{-i}$. On the near-boundary part use the integrated estimate (13), including derivatives falling on the cutoff. On the other part use (12) directly with $|D^2h|\le C\lambda\,1_{\Omega_\lambda}$. For $J_r,J_{2r}$ perform the same split in $P_r D^2h,P_{2r}D^2h$, after taking the Lipschitz bound in (5). This replaces $(D(y)/r)^2$ in (13) by $C\min\{1,(D(y)/r)^2\}$.

On an irrelevant cube with $D(x)\le r$ either $D(y)<r/L$ or $|x-y|>Lr$. In the first case integrate in $x$ and sum $(D(y)/r)^2$ over $r>LD(y)$, costing $CL^{-2}$ at each $y\in\Omega_\lambda$ after removing $CM\lambda$. In the second case the tail integral in $x$ is bounded by
$$
 C\left(1+\max\{L,D(y)/r-1\}\right)^{-2}
$$
by $D(x)\le r$. Multiply by $\min\{1,(D(y)/r)^2\}$ and sum dyadic scales: for $r\ge D(y)$ it costs $C L^{-2}$, for $D(y)/L\le r<D(y)$ at most $CL^{-2}(1+\log L)$, and for smaller scales $CL^{-2}$. Integrating over $\Omega_\lambda$ proves the bound $CM L^{-2}(1+\log L)$ on all irrelevant contributions.

**Relevant cubes.** On each such $Q$ estimate both its ordinary piece and, on the subset where $r_x=r$, the bracket in (14). If bad, the total $L^1$ cost is at most
$$
 C M\lambda W^{m/2}|Q|.
\tag{15}
$$
Indeed $J_0,J_r,J_{2r}$ are bounded by $C\lambda$; restrict the input of the linear operators to $B_Q$, use (3), Plancherel for the output convolution, and Cauchy–Schwarz on $Q$. The tails cost at most $CM\lambda W^{-2}|Q|$ by (12), including the exterior kernel of $I-P_r$.

On each remaining cube, with $v$ furnished by (8) on $B_Q$, put $c=a(x_Q,v):(vv^t)$. The cost improves to
$$
 C M\lambda |Q|\left[W^{m/2}\big(\lambda^{-\alpha/2}+Wr\big)+W^{-2}\right].
\tag{16}
$$
To see the near-field terms in (16), first replace $J_r,J_{2r}$ by $c P_r\Delta h,c P_{2r}\Delta h$ and $J_0$ by $c\Delta h$. For $J_0$ use (5), Cauchy–Schwarz and (8) on $B_Q$. For $J_r,J_{2r}$ first restrict their convolutions to $B_Q$. Positivity preserves the trace bound $C\lambda$, and the integral over $Q$ of the transverse trace is at most $\lambda^{1-\alpha}|B_Q|$. Use (5) as before. The omitted convolution tails cost $CM\lambda |Q| W^{-N'}$ for any fixed $N'$ by Schwartz decay, using the Lipschitz bound. These replacements leave the same output convolution of $T_a D^2h-c\Delta h$ in each case.

On input $B_Q$ freeze the linear multiplier at $x_Q$, with $L^2$ error at most $CM Wr$ times the input $L^2$ norm by (3). For this frozen symbol the scalar on rank-one inputs $\theta\theta^t$ differs from $c$ by at most $CM|P_v\theta|$. Hence the remaining multiplier, when acting on a full Hessian, is controlled on $L^2$ by $CM\|P_v D^2h\|_2$. To use this locally one must respect the Hessian constraint: the sharp cutoff $1_{B_Q}D^2h$ need not be a Hessian. Instead factor the scalar
$$
 a(x_Q,\theta):(\theta\theta^t)-c
       =\sum_{j=2}^m(\theta\cdot v_j)b_j(\theta),
$$
where $v_1=v,v_2,\ldots,v_m$ is orthonormal. The $b_j$ are smooth with controlled derivatives by Taylor's formula near $\pm v$ in the perpendicular coordinates and division by $\sum_{j\ge2}(\theta\cdot v_j)^2$ away from those poles. Inserting $1=\sum_i\theta_i^2$ shows the full frozen operator on $D^2h$ is a sum of degree-zero homogeneous multipliers $b_j(\theta)\theta_i$ on $\partial_{v_j}\partial_i h$. Restrict **these** inputs to $B_Q$ and use (3) or Plancherel. Their squared norms sum to at most
$$
 \int_{B_Q}|P_v D^2h|^2
 \le C\lambda\int_{B_Q}\operatorname{tr}(P_v A)
 \le C\lambda^{2-\alpha}|B_Q|
$$
by positivity of $A_i$ and their eigenvalue bounds. The tails of the factored operators and of the difference from freezing satisfy (12) off $B_Q$. This proves (16).

Now (10) and (15) give total bad cost bounded by
$CM(1+\log L)L^{2m}W^{m/2}\lambda^{-1+(m+2)\alpha}$.
The near part of (16) sums to at most
$CM(1+\log L)L^{2m}W^{m/2}(\lambda^{-\alpha/2}+CWL\lambda^{-1/m})$.
The tail $W^{-2}$ sums to $CM(1+\log L)L^{2m}W^{-2}$ by (10). Together with the irrelevant and low-frequency bounds these are $O(M\lambda^{-\eta})$ for some $\eta>0$ with our chosen parameters. This proves (11).

### 1.5. Conclusion of the lemma

Start at a sufficiently large dyadic $\lambda_0\asymp C(1+M)^{2/\eta}$. On the fixed support of $a$, $\|D^2 f_{\lambda_0}\|_1\le C$ by convexity and the uniform gradient bound, and its essential supremum is at most $C\lambda_0$. Apply (4) there. Sum (11) up the dyadic sequence until $f_\lambda=f$, which occurs since $f$ is smooth with bounded Hessian. The nonlinear terms telescope; their endpoints have bounded $L^1(B_*)$ norm by the first inequality of (5) and the gradient bound. This proves (2) after restoring $A_0$.



### 1.6. A higher-integrability refinement

Write $\Psi^a$ for (5)'s extension to indicate its linear dependence on $a$. For $0<\theta\le \eta/(2\eta+1)$ and $1/p=1-\theta/2$, the preceding proof also gives
$$
 \|T_a D^2 f-\Psi^a_x(D^2 f)\|_{L^p(B_*)}
 \le C A_0(1+\log(M/A_0))^2(1+M/A_0)^{\theta/\eta}.
\tag{2a}
$$
Indeed again normalize $A_0=1$. The left-hand expression of (11) before taking the norm has $L^2(B_*)$ norm at most $C\sqrt{\lambda}$ by (3), the first bound of (5), and the $L^1$ and $L^\infty$ estimates on the Hessians on fixed balls. Interpolation gives $L^p$ cost at most
$CM^{1-\theta}\lambda^{-\eta(1-\theta)+\theta/2}\le CM\lambda^{-\eta/2}$.
Summing above $\lambda_0$ costs $O(1)$. At the starting height interpolate the $O((1+\log M)^2)$ estimate from (4) and (5) with the $O(\sqrt{\lambda_0})$ estimate in $L^2$, which proves (2a).

## 2. Application to the polar intersection body

Use the normalized equatorial mean $R$ and cosine transform $C$ on $S^m$ (both take $1$ to $1$), so $(\Delta_S+m)C=mR$. The even degree-$2j$ multiplier of $R$ is
$$
 (-1)^j\prod_{i=1}^j\frac{2i-1}{m+2i-2}
$$
by Funk–Hecke. Thus $R$ maps even $H^t$ isomorphically to even $H^{t+(m-1)/2}$ for any real $t$. Both transforms are bijective on smooth even functions.

First take $K$ smooth with smooth gauge $h=1/\rho_K$, and normalize by fixed inner and outer ball bounds. All constants below are uniform under these ball bounds. Put
$$
 f=h^{-m},\qquad G=R f,\qquad H=1/G .
$$
Polar integration gives $H=\omega_m h_{(IK)^\circ}$, with $\omega_m$ the unit $m$-ball volume, using Busemann's convexity theorem for $IK$. We seek a uniform bound on $\|C^{-1}H\|_1$.

The $C^{0,1}$ norms of $h,f,G,H$ are bounded: $h$ is a support function, rotation commutes with $R$ and the denominators are bounded away from zero. The spherical Hessian of $f$ is bounded **above** by $CI$, since $\nabla_S^2 h+hI\succeq0$, the scalar map $t\mapsto t^{-m}$ is decreasing, and first derivatives are bounded. Hence on compact subsets of smooth charts the full Euclidean Hessian of $f$ is bounded above, and all its components have uniformly bounded $L^1$ norm there (bound the positive part, then integrate the trace against a fixed larger cutoff). This gives
$$
 \|f\|_{H^{11/8}}\le C,\qquad
 \|G\|_{H^{m/2+7/8}}+\|H\|_{H^{m/2+7/8}}+
 \|H^2\|_{H^{m/2+7/8}}\le C.
\tag{17}
$$
For the first bound, localized gradients have $L^1$ translation differences $O(|z|)$ by the Hessian bound and are uniformly bounded, hence squared $L^2$ differences $O(|z|)$, giving $H^{3/8}$ for those gradients by the difference quotient characterization. The second assertion follows by the smoothing of $R$ and standard Sobolev composition on the compact range away from zero.

Apply $C^{-1}=m^{-1}R^{-1}(\Delta_S+m)$, to get
$$
 m C^{-1}H=-R^{-1}[H^2 R(\Delta_S f)]
                  +R^{-1}[2H^3|\nabla_S G|^2+mH].
\tag{18}
$$
The second term is bounded in $L^2$: its input lies uniformly in $H^{(m-1)/2}$ by (17), the Lipschitz bounds, and the standard product estimate that $H^t\cap L^\infty$ is an algebra for $t>0$. This computation isolates the only term involving second derivatives of a convex body.

### 2.1. Exact local form of the conjugated multiplier

We bound $R^{-1}[b\,R(\Delta_S f)]$ in $L^1$ for smooth even $b$ with $\|b\|_{H^{m/2+7/8}}\le C$, in particular $b=H^2$. Localize input and output in small antipodal patch pairs, using a fixed smooth even partition of unity. For each pair of input and output patches there is a projective chart containing both with room to spare: choose representatives of the two center directions having nonnegative dot product and use the normalized sum as pole. Take patches of fixed sufficiently small radius, and use compact subregions of that chart. Rotating the pole to $(1,0)$, write
$$
 U(y)=(1,y)/\sqrt{1+|y|^2},\qquad
 V(t,\theta)=(-t,\theta)/\sqrt{1+t^2},\qquad
 \theta\in S^{m-1}.
$$
For any even smooth input $q$ let $Q(y)=(1+|y|^2)^{-m/2}q(U(y))$. Coarea gives
$$
 R q(V(t,\theta))
 =\frac{2\sqrt{1+t^2}}{|S^{m-1}|}\int_{y\cdot\theta=t}Q(y)\,d\mathcal H^{m-1}(y).
\tag{19}
$$
Indeed the chart area factor is $(1+|y|^2)^{-(m+1)/2}$ and the equation of the equator is $(y\cdot\theta-t)/\sqrt{(1+|y|^2)(1+t^2)}=0$.

For $q$ supported in the input patch pair $Q$ is compactly supported. The chart representative $J$ (with the same weight) of $R^{-1}(b R q)$ satisfies exactly
$$
 \widehat J(\tau\theta)=
 \int e^{-i\tau y\cdot\theta} b(V(y\cdot\theta,\theta)) Q(y)\,dy .
\tag{20}
$$
Indeed by (19) its Euclidean Radon transform is the product of $b(V(t,\theta))$ and that of $Q$. Take the one-dimensional Fourier transform in $t$. For rigor $J$ decays like $O((1+|y|)^{-m})$ and its first derivatives like $O((1+|y|)^{-m-1})$. Apply Fubini to $\theta\cdot\nabla J$ to obtain (20) for $\tau\ne0$, by division by $i\tau$. The right side as a function of $\xi=\tau\theta$ is bounded near zero and rapidly decreasing at infinity by smooth compact support of the Radon data. Its inverse transform and $J$ both vanish at infinity; their difference is a polynomial by distributional support at zero, hence zero. This also explains why the input-frozen convention in (1) needs no commutator correction.

Take $q=\chi\Delta_S f$ for the even input cutoff $\chi$. In chart coordinates $Q$ is a sum of first derivatives of $f\circ U$ with smooth compactly supported coefficients and a fixed smooth matrix field contracted against $D^2(f\circ U)$. The first derivatives and any bounded terms are controlled by (3), since the smooth angular coefficient in (20) has uniformly bounded $H^s$ norm in $\theta$ as shown below. To handle the Hessian, choose a nonnegative smooth compactly supported cutoff $\chi_0$ equal to one on a neighborhood of the input region. On $\mathbb R^m$ the function
$$
 F(y)=C_0 |y|^2-\chi_0(y) f(U(y))
$$
is convex for a fixed sufficiently large $C_0$, by the upper Hessian and first derivative bounds. Its uniform bounds meet the hypotheses of (2). Thus, up to bounded terms, (20) is exactly of the form (1) on its Hessian.

### 2.2. Summing the angular coefficients

Decompose $b=\sum_{j\ge0} b_j$ into dyadic spherical harmonic bands (with constants in the first band). For any fixed smooth compactly supported matrix $L(y)$ the symbols
$$
 a_j(y,\theta)=L(y)b_j(V(y\cdot\theta,\theta))
$$
are even in $\theta$. They satisfy the bounds of (2) with
$$
 A_0=C\,2^{-j/8},\qquad M=C'\,2^{C'j}.
$$
Indeed the map $\theta\mapsto V(y\cdot\theta,\theta)$ parametrizes an equator with uniformly bounded smooth coordinate changes and inverse changes for $y$ in the fixed compact region. The Sobolev trace theorem bounds the angular $H^{m/2+1/8}$ norm by $C\|b_j\|_{H^{m/2+3/4}(S^m)}$, uniformly by rotational invariance and these coordinate bounds. The latter is at most $C 2^{-j/8}$ by the assumed regularity. The high-derivative estimate follows by Sobolev embedding on each band. Consequently (2) is summable, since $\sum 2^{-j/8}(1+j)^2<\infty$. Restrict the output to the chosen compact patch, where chart weights and Jacobians are harmless, and sum over the finitely many pairs. This proves the required uniform $L^1$ bound in (18).

### 2.3. Sign and regularity of the singular term

Take the partition of unity nonnegative. For $b=H^2$ apply (2a) to the same dyadic bands instead of (2). Take $\theta>0$ depending only on $m$, small enough that $\theta\le\eta/(2\eta+1)$ and $(1+M/A_0)^{\theta/\eta}\le C 2^{j/16}$ with the bounds of Section 2.2. The exponents in the high-derivative bound there can be taken to depend only on $m$ by fixed-order Sobolev embedding. Summing now gives a bounded $L^p$ error after subtracting the full $\Psi$ term. Indeed $\Psi$ is linear in the angular coefficient, and for each fixed smooth body the band decomposition converges in smooth norms.

More explicitly, for an input cutoff $\chi$ as in Section 2.1, the leading Hessian term in the chart representative of $-\chi\Delta_S f$ equals $L(y):D^2 F(y)$, where
$$
 L(y)=(1+|y|^2)^{-m/2}\chi(U(y))\,(g^{ij}(y))_{ij}
$$
and $(g^{ij})$ is the inverse metric in the chart. The omitted terms are bounded and their transformed contributions are bounded in $L^2$ by (3). Since $L,D^2F\succeq0$, for $a(y,\theta)=L(y)b(V(y\cdot\theta,\theta))$ the Gaussian definition gives
$$
 (\min b)\,L:D^2 F
 \le \Psi^a_y(D^2 F)
 \le (\max b)\,L:D^2 F.
$$
Return to spherical coordinates by dividing by the positive chart weight, and multiply by the corresponding nonnegative output cutoff. Summing over the pairs of patches, the terms obtained from $L:D^2 F$ sum to $-\Delta_S f+e$, with $\|e\|_\infty\le C$: for each pair the difference from the product of the cutoffs times $-\Delta_S f$ consists only of uniformly bounded terms. Thus for smooth approximants
$$
 m C^{-1}H=P+E,\qquad
 0\le(\min H^2)(-\Delta_S f+e)\le P\le
             (\max H^2)(-\Delta_S f+e),\qquad \|E\|_p\le C ,
$$
where $P$ collects the nonnegative Gaussian terms and $E$ includes the bounded $L^2$ remainder of (18). The total mass of $P$ is uniformly bounded because the Laplacian integrates to zero.

Approximate an arbitrary origin-symmetric $K$ by bodies with smooth gauges and the same fixed inner and outer bounds up to a constant factor (smooth the support function of the polar by rotations). The gauges, $f$ and $H$ converge uniformly. Pass along a subsequence to weak limits of $P$ as finite measures and of $E,e$ in $L^p$; the Laplacians converge distributionally. The displayed inequalities persist by testing with nonnegative smooth functions. In particular $-\Delta_S f$ is a finite measure with nonnegative singular part. The identity with $m C^{-1}H$ persists by testing against smooth even functions, or by applying $C$ and using its continuous kernel and injectivity. This proves the claimed finite signed generating measure after rescaling by $\omega_m$, with the negative part dominated by $|E|/m$ before rescaling. Taking singular parts gives the asserted two-sided comparison. $\square$

## Appendix. Independent check for Schneider’s creased examples

Let $n=m+1\ge3$, let $U$ be the Euclidean unit ball in $\mathbb R^n$, and take orthogonal unit vectors $u,z$ and $\varepsilon>0$. Consider exactly the bodies from [Schneider, *On the Busemann Area in Minkowski Spaces* (2001), pp. 268–269](https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.42/no.1/b42h1rsc.pdf#page=6):
$$
 K=\operatorname{conv}\big(U\cup(1+\varepsilon)(U\cap u^\perp)\big)+\varepsilon[-z,z].
$$

**Proposition.** The polar intersection body $(IK)^\circ$ is a generalized zonoid, but not a zonoid. Equivalently, the Busemann hypersurface area for this norm admits a **signed** Crofton measure but no positive one. Its even signed generating measure is a positive Lipschitz density on the great sphere $u^\perp\cap S^m$ plus an $L^2$ density on $S^m$.

The assertion about positivity is Schneider's original result. Our signed assertion conflicts with the [Remark, p. 269](https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.42/no.1/b42h1rsc.pdf#page=7), according to which the proof there works also in the signed setting. Compare [Schneider's CIME notes, Theorem 4.2(a)](https://home.mathematik.uni-freiburg.de/rschnei/CIME.R.S.29.11.04.pdf#page=54); the [Wuhan account, pp. 20–22](https://home.mathematik.uni-freiburg.de/rschnei/Wuhan.pdf#page=21) and [Oberwolfach 2010 report, p. 152](https://ems.press/content/serial-article-files/46262#page=12) give the obstruction for positive measures. The proof below treats the actual examples directly, without invoking any conjectural general measure theorem. By itself it is not a classification of all norms.

### Why the positive obstruction does not pass to signed measures

Every exposed face of a zonoid is a Minkowski summand up to translation: in its generating measure keep only directions perpendicular to the normal, and the complementary positive measure gives the other summand. In Schneider's examples one exposed face contains an $m$-ball as a summand, whereas the body has a vertex with a full-dimensional normal cone. This is impossible for a zonoid since the support function of an $m$-ball, $m\ge2$, is linear on no open cone; a convex sum linear on a cone forces each summand to be linear there.

For signed measures this reasoning fails. For instance let $P$ project orthogonally to $u^\perp$ and let $T$ have a smooth probability density compactly supported in $(3,4)$. Then
$$
 h_*(x)=\mathbb E\max\{|x|+|Px|,\ T|x\cdot z|\}
$$
is a support function. Moreover $h_*(x)-|Px|$ is smooth and even off zero: near $Px=0$ or $x\cdot z=0$ only the first entry wins, and elsewhere integration in $T$ smooths the crossing. Thus $h_*$ generates a generalized zonoid, by invertibility of the cosine transform on smooth even functions and the usual positive representation of $|Px|$. The exposed face at $u$ is a translated $m$-ball, but near $z$ the support function is linear. So even this specific obstruction does not extend.

### A.1. A single-crease calculation

Use spherical probability measure on $S^m$. Write $R$ for the equatorial mean and $C$ for the spherical cosine transform normalized to take $1$ to $1$. Thus
$$
 (\Delta+m)C=mR,\qquad
 C^{-1}H=m^{-1} R^{-1}(\Delta+m)H,
$$
where $\Delta$ is the spherical Laplacian with nonpositive eigenvalues. The first identity follows by applying $\Delta+m$ to $|v\cdot w|$ distributionally and normalizing on constants. The degree-$2j$ multiplier of $R$ by Funk–Hecke is
$(-1)^j\prod_{i=1}^j(2i-1)/(m+2i-2)$.
Hence $R$ maps even $H^a$ isomorphically to even $H^{a+(m-1)/2}$ for every real $a$, by the gamma ratio estimate. Both transforms are bijective on smooth even functions and even distributions. We use $R_k$ for the analogous equatorial mean on $S^k$, including $R_1$, which simply rotates even functions by a right angle.

Let $h$ be the gauge of a symmetric convex body, restricted to $S^m$, and put
$$
 f=h^{-m},\quad G=Rf,\quad H=1/G.
$$
Polar integration gives $H=\omega_m h_{(IK)^\circ}$, with $\omega_m$ the Euclidean unit $m$-ball volume. A finite even signed measure representing $H$ under $C$ gives the desired signed Crofton formula by [Schneider, Theorem 5.1](https://home.mathematik.uni-freiburg.de/rschnei/Wuhan.pdf#page=18). We prove a sufficient condition.

Suppose $h$ is $C^{1,1}$ up to the boundary on each closed hemisphere cut out by $E=S^m\cap u^\perp$, without requiring agreement of first derivatives across $E$. Then
$$
 \Delta f=q_0+q_1,\qquad q_0\in L^\infty(S^m),\qquad q_1=d\,\sigma_E,
 \qquad d\in C^{0,1}(E),
\tag{A.1}
$$
where $\sigma_E$ is probability area on $E$. Indeed integration by parts on the two sides gives the normal derivative jump in the direction of increasing $v\cdot u$, multiplied by $|S^{m-1}|/|S^m|$ to account for normalization. We claim
$$
 m C^{-1}H=-H(u)^2 q_1+L^2(S^m).
\tag{A.2}
$$

To see this, the bounded first derivatives of $f$ have local $L^1$ translation differences $O(|a|)$ for a shift $a$, by (A.1)'s piecewise regularity, hence squared $L^2$ differences $O(|a|)$. The Sobolev difference quotient characterization gives $f\in H^{11/8}$ and therefore $G,H,H^2\in H^{s}$ with $s=m/2+7/8$, by the smoothing of $R$ and the usual Sobolev composition theorem away from zero. These functions are also Lipschitz since $R$ commutes with rotations. Put $b=H^2$, $r=(m-1)/2$. The chain rule gives
$$
 m C^{-1}H
 =R^{-1}\left[-b R q_0-b R q_1+2H^3|\nabla G|^2+mH\right].
\tag{A.3}
$$
Indeed $\Delta G=R\Delta f$ is a finite measure by positivity of $R$; smoothing $G$ by rotations, passing uniformly in the coefficient and in $L^2$ in its first derivatives justifies the distributional identity. All terms inside brackets except $-b Rq_1$ belong to $H^r$, since $R q_0\in H^r$, $\nabla G\in H^r\cap L^\infty$, multiplication by an $H^s$ function is bounded on $H^r$ for $s>m/2$, $0\le r\le s$, and $H^r\cap L^\infty$ is an algebra. These terms thus give $L^2$ contributions in (A.2).

For $v=u\cos t+\theta\sin t$, $0<t<\pi$, $\theta\in E$, one has
$$
 R q_1(v)=c_m\frac{(R_{m-1}d)(\theta)}{\sin t}.
\tag{A.4}
$$
Indeed by duality integrate first over $w$ on $E$ with signed weight $d(w)\,d\sigma_E(w)$, and for each $w$ average over $v$ uniformly in $S^m\cap w^\perp$. Its angle $t$ has density proportional to $\sin^{m-2}t$ with independent uniform $\theta\in E\cap w^\perp$. Relative to area on $S^m$, of radial density proportional to $\sin^{m-1}t$, this gives (A.4), with no mass at the poles. The angular factor belongs to $H^{m/2}(E)$ since $d\in H^1(E)$ and $R_{m-1}$ gains $(m-2)/2$ derivatives.

It remains to show $(b-b(u))Rq_1\in H^r$. Away from the poles this follows by (A.4) and multiplication. Near $u$ use geodesic coordinates $x=t\theta$ in $\mathbb R^m$ and dyadic annuli $|x|\asymp\delta$ with rescaling $x=\delta y$. On a fixed annulus, after a smooth cutoff, the rescaled (A.4) has $H^r$ norm $O(\delta^{-1})$. The localized rescaled difference $b(\delta y)-b(0)$ has $H^s$ norm $O(\delta^{s-m/2})$. To verify the last assertion, extend the chart function using a cutoff to $H^s(\mathbb R^m)$ and split at frequency $1/\delta$. The high-frequency part rescaled has $H^s$ norm $O(\delta^{s-m/2})$ by change of variables, and its value at zero is bounded by the same quantity by Fourier Cauchy–Schwarz. For the low-frequency difference multiply by a fixed smooth cutoff $\chi(y)$, use $\|\chi(y)(e^{i\delta y\cdot\xi}-1)\|_{H^s}\le C\delta|\xi|$ when $\delta|\xi|\le1$, and integrate by Cauchy–Schwarz using $s<m/2+1$.

Thus on each rescaled annulus the localized product has $H^r$ norm $O(\delta^{-1+s-m/2})$. Returning to the original coordinates costs a factor at most $C\delta^{m/2-r}$, giving a summable $O(\delta^{3/8})$. The other pole is identical by evenness. This proves (A.2).

### A.2. Checking the exact body

Write $x=\ell u+t z+w$, $w\perp u,z$, and $a=1+\varepsilon$, $k=\sqrt{a^2-1}$. The convex hull before adding the segment has radius as a function of $|\ell|$ given by
$$
 p(\lambda)=
 \begin{cases}
 a-k\lambda &0\le\lambda\le k/a,\\
 \sqrt{1-\lambda^2} & k/a\le\lambda\le1 .
 \end{cases}
$$
This is the tangent line from $(0,a)$ to the unit circle followed by the circular arc. Adding the segment means that membership in $K$ is given by $|\ell|\le1$ and
$$
 |w|^2+(|t|-\varepsilon)_+^2\le p(|\ell|)^2.
$$
The gauge $c=h(x)$ therefore satisfies
$$
 |w|^2+(|t|-\varepsilon c)_+^2=c^2p(|\ell|/c)^2.
$$
On either side of $\ell=0$ this is a $C^{1,1}$ equation up to the seam, since $p^2$ is piecewise quadratic with matching derivative at $k/a$, continued as $1-\lambda^2$ past $1$ if necessary. The derivative of the left side in $c$ is nonpositive, and that of the right side equals $2a(ac-k|\ell|)>0$ on the linear branch and $2c>0$ on the circular branch. Thus implicit differentiation gives $C^{1,1}$ gauge on each closed hemisphere. At $\ell=0$, keeping $t,w$ fixed, its derivative with respect to $|\ell|$ is
$$
 \frac{ka c}{a^2 c+\varepsilon(|t|-\varepsilon c)_+}>0 .
$$
This is also the inward one-sided derivative along a unit meridian from $E$. Hence for $f=h^{-m}$ the density $d$ in (A.1) is strictly negative. Formula (A.2) proves the stated signed conclusion with strictly positive singular density. Schneider's argument recalled above gives nonexistence of a positive representation. $\square$
