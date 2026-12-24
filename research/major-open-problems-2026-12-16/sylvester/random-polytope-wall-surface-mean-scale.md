# Matching exponential concentration scale for surface loss in dimension three

Let $K$ be any full-dimensional polytope in $\mathbb R^3$, with positive bounded densities continuous on individual facets as in the [intrinsic-volume companion](random-polytope-wall-kubota.md). In either the fixed-size or Poisson boundary sampling model write $Q_n$ for the hull, $\Delta=V_2(K)-V_2(Q_n)$ and $M=\log n$.

**Theorem.** For every fixed $\eta>0$ there is $c_\eta>0$ such that
$$
         \Pr(|n\Delta-\mathbb E[n\Delta]|>\eta M)
                             \le \exp(-c_\eta M)
 \tag{1}
$
for all sufficiently large $n$. The upper-deviation probability is at least $\exp(-C_\eta M)$ for every fixed $\eta>0$. The lower-deviation probability is at least $\exp(-C_\eta M)$ for $0<\eta<m$, where $m=\lim_n\mathbb E[n\Delta]/M>0$ is given by the surface companion. This identifies the exponential order at the actual mean scale, not a sharp rate function. The Gaussian moderate-deviation companion covers a smaller window, while the exact surface loss rates concern thresholds asymptotically larger than $\mathbb E\Delta$.

## 1. Projection and negligible angles and endpoints

Work first in the Poisson model. Use the Cauchy–Kubota/radial identity (A) of the intrinsic-volume companion at $k=2$; its geometric derivation remains valid for $r=d-k=1$, with the projected facets the visible original edges. For a fixed projection $E$ and visible edge $F$ let $\nu$ be its exposing unit normal in $E$, $h=h_K(\nu)$, $J$ the projection factor on the edge, and $b(E,F)>0$ the lower bound for $-\nu$ on the unit transverse wedge. Retain the angles such that every visible edge has $J,b\ge\beta$ for a small fixed $\beta>0$. The measure of excluded projection planes tends to zero as $\beta\downarrow0$, by the finite edge list and almost-everywhere nondegeneracy. For every $E$ the missing projected region is contained in the projection of $\partial K\setminus Q_n$: choose any boundary preimage of a missing projection, which cannot lie in the hull. Its area is at most the unweighted missing wall area. Thus the excluded angle contribution is bounded by a constant times the Haar measure of the excluded angles times $U_n=\mu(\partial K\setminus Q_n)$. The fixed mesh vacancy estimate in the [surface tail theorem](random-polytope-wall-surface-tails.md) gives
$$
             \Pr(U_n>C_0M/n)\le e^{-cM}
$$
for a sufficiently large $C_0$. Choose $\beta$ so the normalized angle contribution on its complement is at most $\eta M/8$.

Let $u_0=n^{-1/2}M$. The Hausdorff distance $d_H(K,Q_n)$ is at most $u_0$ except on probability $O(e^{-cM^2})$: its maximum over $K$ is attained at a vertex, and the distance there is at most the distance to the nearest sample, with a radius-$u_0$ wall ball of sampling mass $\gtrsim u_0^2$. The good fixed interior-ball event of (A) fails exponentially in $n$. On these events every radial deficit $\delta_n$ in (A) is $O(u_0)$ by homothetic inclusion.

Consider a retained angle and a projected edge point $y$ within axial distance $u_0$ of its endpoint $v$. A missing point on its projected radial segment equals $(1-t)\pi_Ey$ with $0\le t\le C u_0$. For any preimage $x\in K$ the exposing slack $h-\nu\cdot x$ is $th$, so $x$ is within $C_\beta u_0$ of the edge's affine line by $b\ge\beta$. Its axial position differs from that of $y$ by at most $C_\beta u_0$, because the projection along the edge onto $E\cap\nu^\perp$ has length factor $J\ge\beta$. Choosing a boundary preimage shows that the projected missing region associated to all these endpoint segments is covered by projections of missing old-wall pieces in the balls $B(v,C_\beta u_0)$. Hence its contribution to $\Delta$ is at most a fixed constant times the old mass lost in those balls.

Here a localized vacancy grid bounds the probability that this mass exceeds $\eta M/(8Cn)$ by $e^{-c_\eta M}$. On each incident wall enlarge the vertex ball to a fixed affine coordinate box of side $C u_0$ about the vertex, inside its local corner chart. More explicitly triangulate the wall into fixed polygons/triangles with vertices among the old vertices, and on each incident triangle at $v$ take the box $0\le x_i\le C u_0$ in its nonnegative affine coordinates (for small $u_0$ the box lies in the triangle). These boxes cover the wall ball. Every missing region in the box is a union of empty affine half-space caps in the wall. Split the cuts by the signs of their two affine coefficients, and reflect the appropriate coordinates in the box to make each group's union a coordinatewise downset. Use the multiplicative inner grid of the surface tail theorem, now truncating side lengths below $c_\eta M/(n u_0)$, so the discarded thin strips contribute at most a small multiple of $\eta M/n$. Fix mesh fine enough also for the multiplicative area error. The number of grid levels is $O_\eta(\log M)$ because $n u_0^2=M^2$. Each possible downset is a two-dimensional staircase, giving total entropy $O_\eta(\log M)$. A sufficiently large missed mass then has an inner vacant grid union of mass $\gtrsim_\eta M/n$, which proves the bound. Nonincident walls stay away from the balls for large $n$. This controls all endpoint contributions, uniformly over retained angles.

## 2. A finite-range upper surrogate on logarithmic edge cells

Split each edge at its midpoint and measure its axial distance $u$ from the nearer endpoint $v$. Consider $u_0\le u\le L_F/2$. For a retained angle let
$$
                    H_n(E,u)=n u h\,\delta_n(E,y).
$$
By the finite radial programme of §2 of the intrinsic-volume companion, on the good interior event this is the minimum average height $D=-\nu\cdot Z$ with average scalar position $Y=1$. Here $u'$ is the tangential coordinate of an observation measured from $v$, $z$ its transverse displacement from $\operatorname{aff}F$, $Z=n u z$, and after converting the $B_i$ of that programme to normalized axial coordinates,
$$
            Y=u'/u+O_\beta(|Z|/(n u^2)),\qquad D\ge\beta |Z|.
 \tag{2}
$$
The correction includes the transverse projection and the radial term; both are linear in $z$ with uniformly bounded coefficients after dividing by $J u$ and using $h$ bounded below. For every observation in $K$ we further have
$$
                         Y\ge-C_\beta D/(n u^2).
 \tag{3}
$$
Indeed, a strictly positive functional on the vertex cone is positive on the edge ray, so $u'\ge-C|z|$ for all points of $K$. Use (2).

Choose a fixed ratio $1<r<6/5$ and cells $[a,ra]$ covering the half-edge interval, with the last cell shortened if necessary. In each cell, on one incident wall, take two bracketing axial strips with $u'\in[a/2,3a/4]$ and $u'\in[5a/4,3a/2]$. In each choose the point of minimum transverse distance among those with distance at most $c_1 a$, using small $c_1>0$ depending on $\beta,K$. These strips are in the wall product chart up to that transverse height (uniform for $a\le L_F/2$), and their two normalized positions bracket $1$ for every $u\in[a,ra]$ by (2). The implicit angular coefficients are uniform. The strip minima, scaled by $n a$, have tails $\le C e^{-ct}$ up to the cutoff on the success event, since the intensity below a transverse distance $t/(na)$ is at least $ct$. The probability either strip has no point is $\le C e^{-c n a^2}$; the probability of any cell failure is superexponentially small in $M$ by $a\ge u_0$ and $O(M)$ cells.

For a fixed $R>2$, on cell success define $\widehat H_{n,R}(E,u)$ as the smaller of the exact radial cost using those two bracketing points and the exact radial cost restricted to
$$
                      R^{-1}\le u'/u\le R,\qquad |Z|\le R .
 \tag{4}
$$
Use $+\infty$ for an infeasible restricted programme. On cell failure set $\widehat H=0$ for the cell; this is only an auxiliary statistic on the exceptional event. On success both costs are feasible costs for the actual programme (or are infinite), so $H_n\le \widehat H$. The good-angles bulk part of $n\Delta$ in (A) is at most the sum, over cells of all vertex–edge halves, of
$$
       T_{\rm cell}=c_{3,2}
           \int_{\text{retained }E:F\text{ visible}}
             J\int_{\rm cell}\widehat H_{n,R}(E,u)\,\frac{du}{u}\,dE .
$$
Here we simply upper-bounded the radial factor $(1-\delta_n/2)$ by one.

Each $T_{\rm cell}$ is nonnegative with a uniform exponential moment for a sufficiently small positive parameter: on success the bracket bound is at most a fixed times the maximum of the two scaled strip minima, and the cell's logarithmic length and angular measure are bounded. Failure outputs zero. It depends only on observations with axial positions in $[a/C_R,C_R a]$ relative to its endpoint. For each vertex–edge half color the logarithmic cells by a fixed number of residues such that these axial bands are disjoint within each color. Restrictions of the Poisson process to them are independent. There are finitely many vertex–edge halves, and hence finitely many groups of independent cells; no independence across groups is required. The uniform exponential moments imply $\log\mathbb E e^{t(T_{\rm cell}-\mathbb ET_{\rm cell})}\le C t^2$ for all sufficiently small $|t|$ (Taylor's inequality). Apply independence in each group and then Hölder across the groups. For their sum $T_{n,R}$ this yields, for any fixed $\eta'>0$,
$$
              \Pr(T_{n,R}-\mathbb ET_{n,R}>\eta' M)
                                      \le e^{-c_{\eta',R}M}.
 \tag{5}
$$
It remains essential to control its mean relative to the true surface mean.

## 3. Matching the bulk means by a limiting axial programme

Fix a retained angle, a vertex–edge half, and $p\in(0,1/2)$, and take $u=n^{-p}$. Then $u\to0$, $n u^2\to\infty$. In fixed $(Y,Z)$ windows, the observations on the two incident walls converge in total variation to independent homogeneous Poisson processes on $Y\ge0$ times the two transverse rays, with intensities $g_{H_i}(v)\,dY\,d|Z|$. Use first $Y_0=u'/u$: the surface Jacobian $u/(nu)$ cancels intensity $n$, membership indicators tend to the quadrant windows, and $Y-Y_0\to0$ uniformly on bounded sets by (2). Wall density convergence is uniform in such physical windows. Nonincident-wall contributions in bounded windows tend to zero: a wall through $v$ not containing $F$ has its axial coordinate $O(|z|)$ in the tube and therefore area $O((nu)^{-2})$, giving intensity $O((nu^2)^{-1})$; other walls stay away. This also covers any small negative axial coordinates.

Let $H_\infty$ be the infimum of average heights $D=-\nu\cdot Z$ over finite convex combinations of the limiting points with average scalar coordinate at most $1$. It is finite and positive almost surely: there is a point with $Y<1$ and finite height, and any combination with mean $Y\le1$ has at least half its weight on $Y\le2$, whose minimum height is strictly positive by the finite mass near height zero. The infimum is unchanged by requiring mean exactly $1$. There are points with arbitrarily large $Y$ and uniformly bounded height (use a fixed height strip of positive intensity), and such a point repairs the equality with arbitrarily small extra weight. For upper approximation, add if necessary an arbitrarily small mixture with a fixed bracketing pair of mean one to get a finite combination whose balance can be perturbed stably.

The dual value of the limiting relaxed programme equals $H_\infty$, maximizing $c+b$ over $b\le0$, $c+bY_i\le D_i$. For finite windows this is ordinary linear-programming duality once there is a fixed point with $Y<1$, and the nonnegative-valued optimizers remain bounded: feasibility at this point bounds the value above and bounds $b$ below, with $b\le0$. Passing to a subsequence of optimizers over expanding windows gives the infinite dual value. At a positive optimizer we have $b<0$, since the infimum of heights over all limiting points is zero by unbounded axial intensity.

These facts show $H_n(E,u)\Rightarrow H_\infty$. The upper bound follows from a finite stably balanced combination and the local coupling. For the lower bound, take a positive limiting dual optimizer $c+bY$, $b<0$, and reduce $c$ by any fixed slack. This affine function is feasible for every original point when the bounded windows couple and $n$ is large. For sufficiently large positive $Y$ it is nonpositive. For sufficiently large $D$ it is at most $D$ by (3), since $b$ is fixed, $n u^2\to\infty$. All remaining points are in a fixed bounded scaled window, by (2) and $D\ge\beta|Z|$, where the strict slack and coordinate convergence give feasibility. One may justify this for the random optimizer by a diagonal coupling on expanding windows and taking a further eventually agreeing subsequence, as in §2 of the intrinsic-volume companion. A direct finite-combination upper and finite-window lower therefore give the claimed distributional limit. Also $\delta_n\to0$ in probability, for example by Hausdorff inclusion as $n\to\infty$.

For a fixed $R$, the restricted cost in (4) converges to the corresponding finite-window limiting cost (including infeasibility), by local coupling and finite-dimensional continuity. Points lie on neither window boundaries nor exactly at $Y=1$ almost surely, so a feasible fixed-window programme has stable bracketing; an infeasible one stays infeasible. We need only an upper bound on the auxiliary cap mean at fixed $p$. Uniformly for all choices of the cell containing $u$, its bracketing cost has a uniform exponential tail as above, and can be coupled to a limiting bracketing cost along subsequences with $a/u$ converging in $[1/r,1]$. This uses bounded-height windows first, then the common exponential tail; the brackets remain separated uniformly from $1$. As $R\to\infty$, the upper surrogate's limiting value (the minimum of restricted and bracketing costs) tends to $H_\infty$, because the restricted costs decrease to the exact-mean limiting infimum. This convergence of expectations is uniform in $a/u$ for this fixed angle: the excess over the limiting value is bounded by the gap of the restricted cost truncated at any fixed large cutoff, plus an exponentially small expectation from the common bracketing tail. The bound is uniform over the possible limits of $a/u$. Both true and upper quantities are integrated over finitely many vertex–edge halves and the retained Haar angles.

To finish, substitute $u=n^{-p}$, so normalized logarithmic length $(du/u)/M$ is $dp$ and the $p$ range tends to $(0,1/2)$. In the actual expectation use nonnegativity in (A), the pointwise distributional limit above and Fatou's lemma; the factor $1-\delta_n/2$ tends to one. Thus
$$
 \liminf_n\frac{\mathbb E[n\Delta]}M
   \ \ge\ c_{3,2}\sum_{\text{vertex--edge halves}}
           \int_{\text{retained }E:F\text{ visible}} J
                      \int_0^{1/2}\mathbb EH_\infty\,dp\,dE .
$$
For the surrogate mean use the uniform bracket moment bound and bounded convergence with the limsup over $a/u$ as above. Its limsup divided by $M$, as $R\to\infty$, is at most the very same right-hand side. The $p$ intervals of length tending to zero at either end do not affect this by the uniform upper bound. These comparisons show that for fixed sufficiently large $R$ and all large $n$,
$$
                         \mathbb ET_{n,R}\le \mathbb E[n\Delta]+\eta M/4.
$$

Now (5), the superexponentially rare bracket and interior failures, and the angle and endpoint bounds in §1 give (1) for Poisson size. At fixed size the exact hull coupling of the [moderate-deviation companion](random-polytope-wall-gaussian-moderate.md) has failure probability $O(M n^{-1/4})$, exponentially small in $M$ with a positive rate, and the centered means differ by $o(1)$. This proves the upper part of (1).

## 4. Lower concentration: a finite dual surrogate and rare long overlaps

Fix $B>1$ and a small $\lambda>0$. At each retained angle and each bulk $u$ maximize the nonnegative value of an affine dual $c+bY$ with
$$
   |c|\le B,\qquad -B\le b\le-1/B
$$
subject only to the observations in a bounded normal window and axial band $\lambda\le u'/u\le B^2+2$. Call this score $L_{n,B,\lambda}(E,u)$, putting it equal to zero if there is no feasible positive objective. The normal window is $|Z|\le 2B/\beta$ and the objective is $c+b$, bounded above by $B$. The same notation $\beta>0$ as above bounds the retained angle margins.

By (2)–(3), for large $n$ any omitted observation that could violate such a dual constraint has
$$
      |Z|\le 2B/\beta,\qquad -O_\beta(B/(nu^2))\le u'/u<\lambda .
$$
Indeed, for $Y\ge B^2$ the affine value is nonpositive, and for $D\ge2B$ it is at most $B+BC_\beta D/(nu^2)\le D$, uniformly because $u\ge u_0$. The remaining bounds follow from $D\ge\beta|Z|$ and (2)–(3). Thus on a cell $[a,ra]$ we only need mark a failure if there is any observation in the deterministic box
$$
             B_a=\{|u'|\le 2\lambda a,\quad |z|\le C_B/(na)\}.
 \tag{6}
$$
For fixed $\lambda,B$, the lower endpoint bound is included there eventually, also at $a=u_0$. On a cell without a hit the score is a true lower bound on $H_n$; on a hit one loses at most $B$ of score.

Let $T^{\rm low}_{n,B,\lambda}$ be the integrated bulk sum of these local scores with the same $J$ weights as above. Each cell has bounded magnitude and depends only on the axial segment $[\lambda a,C_B a]$, so the finite-color concentration argument of (5) applies to it on the lower side. We may choose $B$ large enough and $\lambda$ small enough to have
$$
             \mathbb ET^{\rm low}_{n,B,\lambda}
                    \ge \mathbb E[n\Delta]-\eta M/4
 \tag{7}
$$
for all large $n$ (with a redrawn $\beta$ if necessary). Here are details of this mean assertion. For fixed $p\in(0,1/2)$ and retained angle, any strictly negative-slope limiting dual in §3, with parameters strictly inside these bounds, remains feasible for the local finite constraints after an arbitrarily small intercept slack, by the scaled window coupling. This does not require the omitted points to satisfy it for the mean comparison. Thus the limit inferior of its local mean is at least the mean of the corresponding limiting supremum with the strict parameter bounds. As $B\to\infty$ these suprema increase to $H_\infty$, since it has an optimizer of finite coefficients and strictly negative slope. This works for every fixed $\lambda>0$ and the lower bound is independent of it. Fatou in the angles and logarithmic axis gives the same integrated limiting mean as in §3. For the reverse bound on the actual mean, the angle contribution is $O(\mu(\text{excluded angles})M)$ using $\mathbb E U_n=O(M/n)$. The endpoint contribution is $O(\log M)=o(M)$ after multiplication by $n$: use the same local box vacancy grid with minimum side $1/(n u_0)$ and fixed mesh to obtain a tail at most $\min(1,\exp[C\log M-cn s])$ for localized mass threshold $s$, and integrate. The rare Hausdorff and interior exceptions are negligible even in expectation since $\Delta$ is bounded. The upper surrogate comparison of §3 bounds the remaining mean by the retained-angle limiting integral plus $o(M)$ in the iterated surrogate-window limit. These bounds prove (7), with the angle cutoff chosen sufficiently small.

It remains to show that only a small fraction of the cells hit (6), with exponentially high probability in $M$. For a fixed half-edge, index its successive cells by $a_i=u_0r^i$. For a boundary point $x$ let $J(x)$ be the number of boxes (6) containing it. These indices are consecutive: the axial allowance grows with $a_i$ and the normal allowance shrinks. For any $\ell\ge1$, the set $J(x)\ge\ell$ is contained in the union of intersections $B_{a_i}\cap B_{a_{i+\ell-1}}$. On an incident wall their intensity is at most $C_B\lambda r^{-\ell}$ per pair by multiplying the smaller axial interval and smaller transverse interval. On any nonincident wall meeting $v$, the wall equation eliminates the axial coordinate (its edge slope is nonzero), giving intensity at most $C_B/(n a_{i+\ell-1}^2)$. These bounds cover all walls: for sufficiently small $\lambda$ and large $n$ the boxes are in a fixed conical neighborhood at this vertex, so no wall not through $v$ contributes. Summing over cells gives
$$
 \int {\bf1}_{\{J(x)\ge\ell\}}\,d(n\mu)(x)
       \le C_B\lambda M r^{-\ell}+C_B M^{-2}r^{-2\ell}.
$$
The number of hit cells is at most the Poisson sum of $J(x)$. For any fixed $0<t<\log r$, the Poisson Laplace functional and the preceding tail sum bound its log moment generating function by $C_{B,t}\lambda M+O(M^{-2})$. Consequently the probability the hit-cell count exceeds $\eta' M$ is $\le e^{-cM}$ for any fixed $\eta'>0$ after taking $\lambda$ sufficiently small. A union bound over the finitely many half-edges suffices. This argument pays explicitly for one possible observation influencing many cells.

The actual radial factor $(1-\delta_n/2)$ is $1-o(1)$ on the good Hausdorff event and the lower scores are uniformly bounded. Thus $n\Delta$ is bounded below by $T^{\rm low}_{n,B,\lambda}$ minus a fixed multiple of the hit-cell count minus $o(M)$; contributions of removed angles and endpoints are nonnegative and may be discarded here. Apply (7), the lower-side Chernoff estimate and the hit bound. This proves the lower part of (1) for Poisson size. As before the fixed-size transfer uses the exact hull coupling at failure $O(M n^{-1/4})$ and negligible mean difference.

Finally, a fixed-direction truncation of a vertex has surface loss $c_1 h^2$ and wall cost at most $C_1 h^2$ at small depth $h$, as in the surface tail theorem. At $h^2=C M/n$ with sufficiently large fixed $C$, its vacancy forces the upper deviation in question and costs only $\exp(-O_\eta(M))$. For the reverse deviation when $\eta<m$, require that each original vertex have a sample within distance $t=c(m-\eta)M/n$, with small fixed $c>0$. The hull then has Hausdorff error at most $t$ and contains the corresponding homothetic inner copy of $K$. Its surface deficit is at most $C_K t$, small enough for the asserted lower deviation. The finitely many disjoint vertex windows have masses comparable to $t^2$, hence simultaneous occupancy has probability at least $\exp(-C_\eta M)$ in the Poisson model. At fixed size split observations into finitely many independent groups, each charged with occupying one vertex window, to get the same order. This proves all assertions. $\square$

The paper uses $d=3$ in the two-dimensional corner vacancy grids at scale $u_0$ and the one-dimensional tangential bracketing along visible edges. It does not identify a sharp pressure or a limiting mean-scale rate function.

**Prior scope.** [Reitzner–Schütt–Werner](https://arxiv.org/abs/1911.05917) identify expectations of faces and ordinary missing volume under boundary sampling on simple polytopes. [Reitzner–Sonnleitner](https://arxiv.org/abs/2509.20058) give optimal scalar normal approximation for some face counts on smooth positively curved boundaries. These models or statistics do not give the present logarithmic mean-scale surface concentration on polytopes. The underlying mean coefficient and central fluctuations are credited to the preceding surface companion.


## A higher-dimensional obstruction on the lower side

For $d\ge4$ the matching lower concentration at speed $M=(\log n)^{d-2}$ is impossible for this surface statistic, even with wallwise constant densities. Let $m=\lim_n \mathbb E[n\Delta_{d-1}]/M>0$ from the surface companion, and fix $0<\eta<m$. Force an observation within $t=cM/n$ of each original vertex, with $c>0$ sufficiently small. This gives $d_H(K,Q_n)\le t$, so the support-function inclusion of a homothetic copy implies $\Delta_{d-1}\le C_K t$ and hence $n\Delta_{d-1}<\mathbb E[n\Delta_{d-1}]-\eta M$ for large $n$. Every vertex ball has probability mass comparable to $t^{d-1}$. In the Poisson model use the disjoint windows; for fixed size partition the observations into finitely many independent groups, each responsible for one window. Either way
$$
 \log\Pr\{n\Delta_{d-1}<\mathbb E[n\Delta_{d-1}]-\eta M\}
 \ge -(d-2)|\operatorname{vert}K|\log n+O(\log\log n).
$$
Since $M/\log n\to\infty$ for $d\ge4$, the logarithm divided by $M$ tends to zero, not a strictly negative rate. For the same reason the quadratic *lower* Gaussian moderate-deviation rate cannot hold if $a_n=o(\sqrt M)$ and $a_n^2/\log n\to\infty$: the displayed event implies a deficit of $a_n\sqrt M$, but its log-probability divided by $a_n^2$ again tends to zero. This supplies no matching upper bound on the $\log n$ scale in those dimensions.