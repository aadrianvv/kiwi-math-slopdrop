# Gaussian moderate deviations for the boundary face and surface block

Use the hypotheses of the [flag theorem](random-polytope-wall-fluctuations.md) for a fixed full-dimensional polytope $K\subset\mathbb R^d$, $d\ge3$. Thus the boundary sampling density is bounded and bounded below, with limits along each facet at each of its vertices. No simplicity or polynomial-density condition is assumed. Let
$$
 M=(\log n)^{d-2},\qquad B_n=(\mathbf f(Q_n),n[V_{d-1}(K)-V_{d-1}(Q_n)]).
$$
Write $\Sigma$ for the shared covariance limit of $B_n/\sqrt M$ from the [surface supplement](random-polytope-wall-surface.md), and $L=\operatorname{im}\Sigma$. It has dimension $d-1$.

**Theorem.** For any sequence $a_n\to\infty$ with
$$
                     a_n=o\big(M^{1/(2+40d)}\big),
 \tag{1}
$$
in both the Poisson and fixed-size sampling models, the laws of
$$
             \frac{B_n-\mathbb EB_n}{a_n\sqrt M}
$$
satisfy a large-deviation principle with speed $a_n^2$ and good rate
$$
 I(z)=
 \begin{cases}
  \tfrac12\langle z,(\Sigma|_L)^{-1}z\rangle,&z\in L,\\
  +\infty,&z\notin L.
 \end{cases}
 \tag{2}
$$
In particular for a scalar direction of positive limiting variance this gives the quadratic logarithmic Gaussian tail above the central-limit scale. The displayed window is deliberately not optimized; it does not reach deviations comparable to the mean and is separate from the [large surface-loss tails](random-polytope-wall-surface-tails.md).

## 1. Factorial cumulant bounds in the Poisson model

Use the patches and scores of §§1–3 of the flag theorem, including the radial area score of §1 of the surface supplement. Fix a scalar linear combination and denote its score at a frame and label $t$ by $X(t)$; fixed scalar coefficients only affect constants. In this section set $b=|t_{d-1}-t_d|$, denoted $a$ in the flag theorem, to distinguish it from $a_n$. Write $y=ne^{-T}$. We first quantify (6) from that paper. For all integers $q\ge1$ there are constants $C,c>0$ independent of $q,n,t$ such that
$$
 \|X(t)\|_q\le C q^{d+1}y^{(d-1)/q}
                     \exp[-(cy+b)/q].
 \tag{3}
$$
Indeed, the patch has intensity at most $Cy$ and the score is bounded by $C(1+y)N^d$, with $N$ its count. A nonzero mixed score requires a vacant inner patch of intensity at least $cy$, and $d$ distinct anchors, one in the rare part of intensity at most $Cy e^{-b}$. A pure wall score uses $d-1$ anchors, a vacant inner wall patch of intensity at least $cy$, and has $b$ uniformly bounded. These facts are exactly the patch and rare-part estimates of the flag theorem. To verify (3), bound the indicator of the necessary anchors by the ordered distinct-point count, designating the rare anchor for mixed terms. Factorial moment integration supplies at most $C y^d e^{-b}$ or $C y^{d-1}$, respectively. Condition that no other points fall in the inner patch; whether any anchors there would themselves violate the test can only lower this bound. This supplies $e^{-cy}$ and leaves a Poisson count of mean at most $Cy$ plus at most $d$ inserted anchors. For $p\ge1$ the $L^p$ norm of such a count is at most $C(y+p+d)$: use $x^p\le(p/(eu))^p e^{ux}$ and the Poisson moment-generating function at $u=p/(y+p)$. With $p=dq$, absorb $(1+y)^q(y+q+d)^{dq}$, and the extra factor $y$ for a mixed term, by half the vacancy exponential at cost at most $(C q^{d+1})^q$. To see this uniformly, use $y+q+d\le C_d q(1+y/q)$ and $(1+y)^q\le q^q(1+y/q)^q$; the bounded function $(1+x)^{d+1}e^{-cx/4}$ controls each factor with $x=y/q$. A fixed extra $y$ is absorbed in another fraction of the exponential. Sum the finitely many score types by the triangle inequality. This proves (3), with $c$ reduced but still fixed.

For $r\ge3$ label/frame data $t^1,\ldots,t^r$, let $D=\max_{i,j}\|t^i-t^j\|_\infty$, and denote their score parameters by $y_i,b_i$. Split the scores into two nonempty groups along a largest label gap in a coordinate realizing $D$, so all cross-distances are at least $D/(r-1)$. Replace points of one group's observation regions on their intersection with the other group's union by an independent Poisson copy. The groups are now independent, and their joint cumulant is zero. The change occurs only when one of the two processes hits their intersection. By (8) of the flag theorem the event probability is bounded by 1 and by
$$
 C\sum_{(i,j)\ {\rm cross}}\sqrt{y_i y_j}
          \exp[-cD/(r-1)+C'(b_i+b_j)].
 \tag{4}
$$
In the moment-partition formula for the original cumulant subtract the zero cumulant from the independent groups and telescope changes of each product and each affected moment. Apply Hölder with exponent $2r$ per variable and keep power $\theta=c_*/r$ of the probability of change, where $c_*>0$ is fixed sufficiently small and $\theta\le1/2$. This works for every block of every partition, since at most $r$ variables are multiplied at once; unused Hölder exponents can be spent on the constant one. The replaced variables have the same marginal moments. Raise the sum in (4) to that power by subadditivity, with at most $r^2$ terms. For every cross-pair the $b_i,b_j$ penalty is paid by (3), because $C'\theta\le1/(4r)$. The extra powers of $y_i,y_j$ for $y\ge1$ are absorbed by a fixed fraction of $\exp(-cy/(2r))$ at bounded cost, and for $y\le1$ those powers are at most one. Thus there are absolute positive constants (depending on geometry and scalar direction but not $r,n$) with
$$
 |\kappa(X(t^1),\ldots,X(t^r))|
  \le (C r^{d+5})^r e^{-c D/r^2}
       \prod_{i=1}^r
       y_i^{(d-1)/(2r)}\exp[-c'(y_i+b_i)/r].
 \tag{5}
$$
For the combinatorial constant, $\sum_{\pi}(|\pi|-1)!\le 2^{r-1}r!$ by encoding an ordered partition as a permutation with cuts and canonical order within each block. Telescoping costs at most $r$ terms, the cross-pair sum $r^2$, and the $r$ factors in (3) at $q=2r$ contribute at most $(C r^{d+1})^r$. These are dominated by the stated prefactor.

Now integrate (5) over all labels and sum the finite frames per variable. Drop all moment factors except that for $t^1$ at cost $C^r$, since $\sup_{y>0} y^{(d-1)/(2r)}e^{-c'y/r}$ is uniformly bounded. The integral of the diameter factor in the $d(r-1)$ difference coordinates from $t^1$ is at most
$$
 (C r^2)^{d(r-1)}\,(d(r-1))! \ \le\ (C r^{3d})^r,
$$
by integrating the sup-norm radial volume. The remaining label integral is at most $CM r^{2d}$ by (7) of the flag theorem. Explicitly its $b$ integral contributes $O(r)$, and after bounding $(\log n-\log y)^{d-2}\le C M(1+|\log y|)^{d-2}$ the $0<y\le1$ integral is $O(r^{d-1})$ by substituting $-\log y$, while the $y\ge1$ integral is bounded by a gamma integral of a fixed power of $y$ against $e^{-c'y/r}$, with total degree at most $2d-2$ even after the $b$ integral. Consequently, for the scalar auxiliary score sum $T_n$,
$$
                       |\kappa_r(T_n)|
              \le M C^r(r!)^{1+10d},\qquad r\ge3.
 \tag{6}
$$
We used $r!\ge(r/e)^r$ and the spare exponent $10d$; the deliberately loose constant is dimension-only in the factorial exponent. Integrability of the finite-order moments for Fubini also follows from (3) and (7). Deterministic additions to $T_n$ do not affect (6).

## 2. Scalar and vector deviations

The auxiliary scores agree with the actual hull quantities except on an event of probability $O(e^{-cn})$ as in the flag and surface companions, with discrepancies exponentially small in each fixed moment. If the chosen scalar direction has nonzero limiting variance, then $\operatorname{Var}(T_n)\asymp M$ by those companions. Apply [Döring–Eichelsbacher, Theorem 1.1](https://arxiv.org/pdf/1012.5027#page=3) to the centered variance-one auxiliary scalar. Indeed (6) gives their bound with $\gamma=10d$, $\Delta_n=c\sqrt M$ after decreasing $c$ (absorb $C^r$ using $3(r-2)\ge r$). Their permissible window is precisely (1). The difference from the actual scalar is exponentially negligible at speed $a_n^2$, since $a_n^2=o(\log n)$, and the normalization by $\sqrt M$ rather than the auxiliary standard deviation gives the limiting variance in the scalar quadratic rate.

On the good event, §4 of the flag theorem places the face vector in a fixed affine space of dimension at most $d-2$ by its Dehn–Sommerville and stacking relations. Adding one surface coordinate gives an affine space of dimension at most $d-1$. The covariance rank $d-1$ identifies its direction space as $L$. Centering can add only an exponentially small shift orthogonal to $L$, by the exponentially small errors in fixed moments. Thus we may project onto $L$ with superexponentially small error at the present speed. Whiten there by $(\Sigma|_L)^{-1/2}$; every unit projection of the scaled whitened vector has scalar rate $x^2/2$.

For completeness these scalar deviations imply (2) jointly without a multivariate moment-generating function. A finite fine net of directions on the unit sphere, union bound, and then decreasing the net spacing give the radial upper bound at rate $-R^2/2$ for the probability of norm at least $R$. This proves the upper bound for any closed set using its distance from zero. For the lower bound fix a nonzero $w$ in an open set in whitened coordinates and take its ball of radius $\epsilon$ in that set. Write $e=w/|w|$. On the half-space $e\cdot x>|w|-\delta$, points outside the ball satisfy
$$
        |x|^2=|x-w|^2+2|w|(e\cdot x)-|w|^2
                 \ \ge\ |w|^2+\epsilon^2-2|w|\delta.
$$
For sufficiently small $\delta>0$ this gives a strictly larger radial cost than the scalar half-space cost $(|w|-\delta)^2/2$. Subtract that smaller-probability event and then let $\delta\downarrow0$. At zero the lower bound follows from bounded variance and $a_n\to\infty$. Undoing the whitening yields (2).

## 3. Fixed-size transfer by exact hull coupling

The wall-mass estimate has the elementary uniform consequence
$$
             \mathbb E U_m=O((\log m)^{d-2}/m).
 \tag{7}
$$
In fact the grid proof of §1 of the [surface-tail companion](random-polytope-wall-surface-tails.md) yields $\mathbb P(U_m>s)\le\min(1,\exp[C(\log m)^{d-2}-c m s])$ by fixing its mesh parameter, because the lost mass is $O(m^{-2})$. Integrating gives (7). This argument needs only bounded positive density on each wall and so applies to the present assumptions.

Couple a Poisson count $N$ of mean $n$ independently of one iid sequence and take both hulls from its first $N$ and first $n$ observations. Except on probability $\exp(-c\sqrt n)$ we have $|N-n|\le n^{3/4}$. Conditionally on the count, the hulls can differ only if some added point falls outside the smaller hull. The union bound and (7), with the original sampling law on $\partial K$, give
$$
               \mathbb P(Q_N\ne Q_n)
                     \le C M n^{-1/4}+\exp(-c\sqrt n).
$$
Use the deterministic normalizing factor $n$ in both surface coordinates. The entire vectors agree when the hulls agree, and their means differ by $o(1)$: their second moments are $O(M^2)$ by the preceding companions, so apply Cauchy–Schwarz times the square root of the displayed failure probability. Since $a_n^2=o(\log n)$, this is exponential equivalence at speed $a_n^2$ after centering. The fixed-size assertion follows.

**Antecedents.** [Grote–Thäle](https://arxiv.org/abs/1508.04994) use factorial cumulant bounds for moderate deviations of convex hulls sampled in the interior of a Euclidean ball, and [their Gaussian-polytope paper](https://arxiv.org/abs/1602.06148) treats Gaussian samples. [Reitzner–Sonnleitner](https://arxiv.org/abs/2509.20058) establish central limit estimates for samples on smooth positively curved boundaries. The present joint quadratic window and exact hull transfer concern the different polytopal boundary regime with logarithmic variance; no optimal window is claimed.