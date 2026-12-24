# Euclidean variances of random hulls from arbitrary log-concave laws

Research draft.

## 1. The formula

Let $d\ge2$. Let $\mu$ be any full-dimensional log-concave probability law on $\mathbb R^d$, with its upper semicontinuous density $f$. Take $P_n$ to be the convex hull of $n$ iid observations or of a Poisson process of mean count $n$. We allow the actual sampling law $\nu$ to satisfy
$$
                        B^{-1}\mu\le\nu\le B\mu,\qquad B\ge1 .
$$
In particular $\nu=\mu$ is allowed. Consider the statistic
$$
             F(P)=\int|\pi_E P|_j\,d\omega(E),\qquad j=\dim E ,
$$
where $\omega$ is any finite nonnegative Borel measure on the disjoint union of Grassmannians of dimensions $1,\ldots,d$, $\pi_E$ is orthogonal projection, and $|\,\cdot\,|_j$ is Lebesgue volume in the projected space. Set $F(\varnothing)=0$. This includes **Euclidean** intrinsic volumes of all positive indices via Cauchy–Kubota; it is not a statement about $\nu(P)$.

For a closed halfspace $C$ of $\mu$-mass $t\in(0,1)$ put
$$
              m_C=\max_C f,\qquad Q_C=C\cap\{f\ge m_C/e\}.
$$
Even when the support of the law is unbounded this **effective cap** is a convex body. Define
$$
 \begin{split}
 A_t^E(x)&=\sup\{|\pi_E Q_C|_j:\mu(C)=t,\ C\text{ has normal in }E,\
                                                       x\in Q_C\},\\
 A_t(x)&=\int A_t^E(x)\,d\omega(E),
 \end{split}\tag{1}
$$
using zero for the empty supremum. The cap mass and the effective cap both use the reference law $\mu$.

**Theorem A.** Uniformly in the laws and $\omega$, in both sampling models, for all sufficiently large $n$ depending only on $d,B$,
$$
              \boxed{\operatorname{Var}F(P_n)
                         \asymp_{d,B} n\int A_{1/n}(x)^2\,d\mu(x).}
 \tag{2}
$$
The integral over planes precedes the square. There is no claim about a separate off-diagonal covariance, or about signed mixtures.

**Theorem B (radial evaluation).** Suppose the reference law is rotationally invariant. Let $u=1/n$ and use the unique $a>0$ with $\mu\{x:x_1\ge a\}=u$. Write $f(r)$ also for the radial density value at distance $r$ (not the density of the radius), and set
$$
       a+b=\max\{r:f(r)\ge f(a)/e\},\qquad \delta=\sqrt{b/a}.
$$
Then $b>0$, $\delta^2\lesssim_d 1/\log n$, and
$$
     \boxed{\operatorname{Var} V_j(P_n)
              \asymp_{d,B} a^{2j}(b/a)^{(d+3)/2},\quad 1\le j\le d.}
 \tag{3}
$$
This includes bounded and unbounded radial supports. More generally, for a unit vector $\theta$, put
$$
 G(\theta)=\int a^j\delta^{j+1}\mathbf1_{\{\operatorname{dist}(\theta,E)\le\delta\}}
                                                        \,d\omega(E).
$$
With normalized spherical measure,
$$
                   \operatorname{Var} F(P_n)
                         \asymp_{d,B}\delta^{1-d}\|G\|_2^2 .
 \tag{4}
$$

[Pafis–Pandis, Theorem 1.1 and Lemma 3.3](https://arxiv.org/pdf/2608.21663#page=4) give the **lower** side of (3) for iid samples from a fixed full-support radial log-concave law in equivalent scales (see §6). Their introduction also records two-sided antecedents for specific radial families, including Gaussian and beta models. Here the upper estimate and the unrestricted geometric formula are central. The proof extends the common-cap method of [R191](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bf5420c06a19073eefddb28db46e9990d4a23128/results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) and the shared-insertion argument of [the bounded-container variance proof](../../../projects/random-convex-hulls/r550-random-hull-intrinsic-deficit/VARIANCE.md). The density-level block argument for that operator also occurs in the work on sampling-probability fluctuations. We include the details. Unlike a bounded uniform cap, an entire halfspace can have infinite projected volume, and the unbounded tails in the upper estimate cannot be covered by simply enlarging finitely many bounded caps.

Below $B^d$ denotes the Euclidean unit ball. Constants $c,C$ may change from line to line and depend only on $d,B$. Exponents written $C$ in polynomial bounds can also be increased by fixed amounts.

## 2. Normalization and a weighted common-halfspace estimate

Write $f=M e^{-\varphi}$ with $M=\max f$, $\varphi$ convex and lower semicontinuous, possibly infinite, and $\min\varphi=0$. The same form applies to a restriction to any closed halfspace of positive mass. Indeed any positive density level with interior is bounded by convexity and integrability, and then upper semicontinuity gives attainment of the maximum. An infinite value is precluded by interpolation with a positive open set; each level strictly below the maximum and above zero has interior by the same interpolation.

Use the notation $m_C,Q_C$ also for $C=\mathbb R^d$ of mass one. For any such $C$ of mass $t>0$ choose affine coordinates $\Xi_C$ taking the John ellipsoid of $Q_C$ to the unit ball. Call the inverse image of the half unit ball the **core** of $C$. Put $J_C=|\det D\Xi_C^{-1}|$. We have
$$
 \begin{gathered}
 B^d\subset \Xi_C Q_C\subset d B^d,\qquad m_C J_C\asymp t,\qquad
 f(y)\le C_0 m_C e^{-c_0|\Xi_C y|}\quad (y\in C),\\
 \mu\{y\in C:f(y)\le m_C e^{-L}\}\le C_0 t e^{-L/2}\quad(L\ge0).
 \end{gathered}\tag{5}
$$
Indeed the superlevel in $C$ at $m_Ce^{-L}$, $L\ge1$, lies in the $L$-dilate of $Q_C$ about a maximizer by log-concavity. This gives the exponential bound; integrate it and use the lower bound on the unit ball to compare masses. For the last estimate use the geometric mean of the two density upper bounds in that region. In particular the core has mass $\gtrsim t$.

Enlarging a halfspace $C$ outward by distance $L\ge0$ **in these coordinates**, in the sense of moving the cutting plane to include more points, gives mass at most $C_0 t e^{C_0 L}$. In fact $C$ has inequality $b_0\cdot z\ge a_0$ in these coordinates with $b_0$ unit, $a_0\le-1$. If $b_0\cdot z\ge a_0-L$ then $z/(1+L)$ lies in the original halfspace. For $\psi(z)=-\log(f(\Xi_C^{-1}z)/m_C)$ use
$$
        \psi(z)\ge(1+L)\psi(z/(1+L))-L\psi(0)
                       \ge c|z|-C(1+L),
$$
by $\psi(0)\le1$ and (5). Integration proves the assertion.

For measurability of (1), at fixed $0<t<1$ the cutoff giving mass $t$ is unique in each oriented direction and continuous in the unit normal, by absence of hyperplane atoms, positivity in the support interior and dominated convergence. The maximum $m_C$ and body $Q_C$ vary continuously, the latter in Hausdorff distance. Indeed any maximizer can be approached along a segment toward a strict-side interior point of positive density, giving the lower bound for limits of maxima by log-concavity; use compact superlevels for the upper bound. Similarly there are strict-side points of density strictly above $m_C/e$, and mixing with one of these approximates every point of $Q_C$. Upper semicontinuity and compactness give the reverse containment in the limit. Projection volumes are continuous on this bundle. Taking the supremum over the closed constraint on the compact normal sphere gives an upper semicontinuous function of $(E,x)$ for fixed dimension, as is also seen by taking subsequences of maximizing directions. This gives measurability and boundedness at each fixed scale for fixed $\mu$.

Let $R_s(x,y)$ indicate membership in a common closed halfspace of $\mu$-mass at most $s$, and put
$$
 T_s g(x)=s^{-1}\int R_s(x,y)(1+|\log(f(x)/f(y))|)^d g(y)\,d\mu(y).
$$
Only positive-density points matter. With $W_s=\{x:R_s(x,x)=1\}$ we claim
$$
       \|T_s\|_{L^2(\mu)\to L^2(\mu)}\le C_d,\qquad
                 \mu(W_s)\le C_d s^{1/d}\quad(s>0).
 \tag{6}
$$
The tests are measurable by minimizing over unit directions, cutting at the smaller required scalar projection.

For clarity, two Lebesgue-measure facts behind the first bound are
$$
 \begin{split}
   L_K g(\xi)&=\int_K e^{x\cdot\xi-h_K(\xi)}g(x)\,dx,\qquad
       \|L_K\|_{L^2(K,dx)\to L^2(d\xi)}\le(2\pi)^{d/2},\\
   \int e^{z\cdot\xi-h_K(\xi)}\,d\xi&\gtrsim_d 1/v_K(z)
                         \qquad(z\in\operatorname{int} K),
 \end{split}
$$
where $K$ is any convex body, $h_K$ its support function and $v_K$ its least cap volume through the point, not normalized. As in R191, insert a complex multiplier $\zeta$ on the exponent and pair with a compactly supported $L^2$ test function. The pairing is entire and bounded on the closed right half-plane by the product of the $L^1$ norms. For $\zeta=i\tau\ne0$ it is bounded by $(2\pi/|\tau|)^{d/2}$ times the product of the $L^2$ norms by Plancherel. Multiply by $\zeta^{d/2}/(1+\epsilon\zeta)^d$ with the branch positive on the positive axis, use maximum modulus on growing right half-disks, evaluate at one and send $\epsilon\downarrow0$. The second integral equals $d!|(K-z)^\circ|$ by layer integration. For $A=K-z$ take $d$ vectors of maximal absolute determinant $D$ in $A^\circ$. Their simplex with zero has volume $D/d!$. Every polar vector has coefficients of magnitude at most one in this basis, so the signed dual basis lies in $A$, giving $|A\cap(-A)|\ge2^d/(d!D)$. As $|A\cap(-A)|\le2v_K(z)$, the second estimate follows.

Let $K_i=\{\varphi\le i\}$ for integers $i\ge1$, $S_1=K_1$, $S_i=K_i\setminus K_{i-1}$ otherwise. On $x\in S_i,y\in S_l$ with $i\le l$, put $\lambda=(2+l-i)^{-1}$, $z=(1-\lambda)x+\lambda y$. Convexity gives
$$
  z\in K_{i+1},\qquad
  h_{K_{i+1}}\ge(1-\lambda)h_{K_i}+\lambda h_{K_l}.
$$
When $R_s=1$, the same halfspace cuts $K_{i+1}$ in volume $\le e^{i+1}s/M$. Thus, off boundary null sets,
$$
 R_s(x,y)\lesssim \frac{e^i s}{M}
       \int e^{(1-\lambda)(x\cdot\xi-h_{K_i}(\xi))}
               e^{\lambda(y\cdot\xi-h_{K_l}(\xi))}\,d\xi .
$$
The integral kernel has bilinear $L^2(dx)$ norm at most $C_d[\lambda(1-\lambda)]^{-d/2}$ by the transform bounds, dilation and Cauchy–Schwarz. To pass to $L^2(\mu)$ multiply the kernel by $\sqrt{f(x)f(y)}$ in Lebesgue coordinates. Including the logarithmic weight and using symmetry, each $T_s$ block has norm at most
$$
                C_d(2+|i-l|)^{3d/2}e^{-|i-l|/2}.
$$
Sum by fixed difference $i-l$ (disjoint input and output blocks at each difference).

For the second assertion in (6), the fraction of a convex body's volume in caps of relative volume $\le q$ is at most $C_d q^{1/d}$, where we mean the volume of their union relative to the body. Indeed normalize the John ball to be the unit ball. On the concentric $(1-\rho)$-dilate of the body every point admits a centered ball of radius $\rho$ inside, so depth in relative volume is at least $c_d\rho^d$. Use the remaining shell for the bound. On $S_i\cap W_s$ apply this to $K_i$ with cap volume $e^i s/M$, then multiply volumes by the density upper bound $Me^{1-i}$. Since $M|K_i|\lesssim i^d$ by (5) for the full law and level dilation, the sum is bounded by
$$
                   C_d s^{1/d}\sum_{i\ge1}i^{d-1}e^{-i(1-1/d)} .
$$
This proves (6).

## 3. Covers at two scales

Fix a $j$-plane $E$ and $u=1/n\le t\le1$, writing $r=t/u$. Consider all mass-$t$ halfspaces with normal in $E$; for $t=1$ take just the whole space. Choose a maximal family $C_i$ with disjoint cores. This is finite by (5). Write $Q_i,m_i,\Xi_i$ for their data and $a_i=|\pi_E Q_i|_j$. Assign each mass-$t$ halfspace $C$ to any $i$ whose core meets its core.

For such a pair, $m_C\asymp m_i$ by the density at the intersection. Moreover the affine transition maps between their normalized coordinates have bounded translation and linear parts in both directions. To see this, let $y$ be in the intersection and put
$$
                      K=\{f\ge e^{-1}\min(m_i,m_C)\}.
$$
In $\Xi_i$ coordinates $K$ contains the radius-$1/2$ ball about $y$. For any $x\in Q_C$ the symmetric region of $K$ at $(x+y)/2$ contains, relative to its center, the radius-$1/4$ ball and the vectors $\pm(x-y)/2$, writing points here in these coordinates. Its normalized-coordinate volume is at least $c_d|x-y|$ by convexity, but at most twice that of $K\cap C$, which is bounded by $C_d t/(m_i J_{C_i})\lesssim1$. Thus $Q_C$ is bounded in $\Xi_i$ coordinates and conversely $Q_i$ in $\Xi_C$ coordinates. Since each normalized body contains the unit ball, this gives the asserted bounds. In particular
$$
 |\pi_E Q_C|_j\asymp a_i,\qquad
       f(y)\lesssim m_i e^{-c|\Xi_i y|}\quad(y\in C).
 \tag{7}
$$
No conclusion about boundedness of $C$ is used.

Shrink each $C_i$ in the parallel direction to mass $u$, obtaining $C_i'$ with data $Q_i',m_i'$. When $t=1$ use an arbitrary normal in $E$. Then
$$
 \frac{m_i'}{m_i}\gtrsim r^{-2},\qquad
       \Xi_i Q_i'\subset C_d(1+\log r) B^d,\qquad
                  a_i'=|\pi_E Q_i'|_j\gtrsim r^{-C}a_i .
 \tag{8}
$$
Indeed $C_i'$ has mass $u$ and there $f\le m_i'$, so apply the last bound in (5) inside $C_i$. The radius bound follows by (5) again. Also $|Q_i'|_d/|Q_i|_d\gtrsim u/t$ by (5) since $m_i'\le m_i$. In $\Xi_i$ coordinates project onto the orthogonal complement of the kernel of the linear part of $\pi_E\Xi_i^{-1}$. The fibers in $\Xi_i Q_i'$ have $(d-j)$-volume at most $C_d(1+\log r)^{d-j}$, and $\Xi_i Q_i$ is between the unit and $d$-balls. Fubini, with the common projection Jacobian canceling in the ratio, proves (8).

Let $\mathcal X$ be an old sample, either $n-1$ iid points of law $\nu$ or a Poisson process of intensity $n\nu$. Denote the increment of $|\pi_E\operatorname{conv}\mathcal X|_j$ upon adding $x$ by $\Delta_x^E\ge0$, and put $g_E(x)=\mathbb E\Delta_x^E$. In the core of each $C_i'$ there is a set $S_i'$ of $\mu$-mass at least $c u$ on which
$$
                      A_u^E(y)\ge a_i',\qquad g_E(y)\gtrsim a_i' .
 \tag{9}
$$
The first statement follows from (1). For the second, normalize using $\Xi_{C_i'}$ and let $L_0$ be the linear part of the projection in these coordinates. In $(\ker L_0)^\perp$ use an orthonormal basis with first axis the transformed unit cap normal pointing into the halfspace. This is possible since the original normal is in $E$. The cutting coordinate is $\le-1$. Take $S_i'$ to be a small full-dimensional ball about $e_1/4$ inside the half unit ball. Choose $j$ further disjoint small full-dimensional balls inside the unit ball centered at first coordinate $-1/4$ on a fixed nondegenerate $(j-1)$-simplex in $(\ker L_0)^\perp$, one point if $j=1$. By (5) their probabilities are $\gtrsim u$, while $\nu(C_i')\le B u$. Require one old point in each of the latter balls and none elsewhere in $C_i'$. The Poisson or multinomial formula gives probability bounded below uniformly for large $n$. The old hull then has first coordinate below $-1/8$. The simplex from any $y\in S_i'$ to the $j$ chosen points, projected first onto $(\ker L_0)^\perp$, has volume bounded below above first coordinate zero, by taking small enough balls. Applying the remaining linear isomorphism multiplies this volume by a factor comparable to $a_i'$, since the normalized effective cap is between the unit and $d$-balls. This proves (9).

The multiplicity of the $S_i'$ is at most $C r^C$. Indeed fix $y$ in one of them, say $S_l'$, and use the coordinates of $C_l'$. For all $i$ with $y\in S_i'$ we have
$$
                  f(y)\le m_i\lesssim r^2 f(y),\qquad
                         J_{C_l'}\asymp u/f(y)
$$
by (8) and the core condition. The level body $K=\{f\ge f(y)/e\}$ contains every such $Q_i$, as well as $Q_l'$ and thus a ball of radius $1/2$ about $y$ in the current coordinates. As $y\in C_i$, the same symmetric-midpoint argument with arbitrary $x\in Q_i$ puts all $Q_i$ in a ball of radius $O(r)$: the normalized-coordinate volume of $K\cap C_i$ is at most $e t/(f(y)J_{C_l'})$. The original disjoint cores have volumes $\gtrsim(t/m_i)/J_{C_l'}\gtrsim r^{-1}$ there, proving the multiplicity bound.

For $x$ of positive density let $\mathcal I_t(x)$ consist of all $i$ for which $x$ belongs to a mass-$t$ halfspace assigned to $i$. We obtain
$$
 \sum_{i\in\mathcal I_t(x)}a_i(1+\log^+(m_i/f(x)))^j
          \ \le\ C r^C T_{s_t} b_E(x),\qquad
       s_t=C_1t r^{C_1},\qquad b_E=A_u^E\ \text{or }g_E .
 \tag{10}
$$
Here $\log^+z=\max(0,\log z)$. Indeed if $x\in C$ assigned to $i$, all $y\in S_i'$ lie in a ball of radius $O(1+\log r)$ in the coordinates of $C$, by (8) and the bounded transitions. Enlarge $C$ by this distance to obtain a common halfspace of mass at most $s_t$ by §2, with a fixed sufficiently large $C_1$. This also holds for $t=1$. Moreover for these $y$,
$$
       1+\log^+(m_i/f(x))
            \lesssim (1+\log r)(1+|\log(f(y)/f(x))|).
$$
Integrate on $S_i'$ using (8)–(9) and $\mu(S_i')\gtrsim u$, then sum with the multiplicity bound, absorbing $s_t/u$ into the polynomial. This proves (10). In particular, by (7) and (10) at $t=u$,
$$
                          A_u^E(x)\lesssim T_{C_1 u}g_E(x).
 \tag{11}
$$
The argument is pointwise: neither the choice of coverings across planes nor the assignments need to be measurable, as only inequalities between intrinsic measurable functions such as (11) are integrated.

## 4. Empty halfspaces and tails of contributing vertices

For each fixed $E$ the increase of projected volume is covered by the pyramids joining $\pi_E x$ to the old visible facets. Indeed follow segments from $\pi_E x$ to the old hull up to first contact. Each contributing pyramid has an associated closed exterior halfspace $H$ lifted from $E$ containing $x$ and all its old base points, with no old point in the open side. If the old projected hull has dimension $j-1$ use it as the single base, with the side toward $\pi_E x$; a lower-dimensional or empty old hull gives zero volume increment. Here and below a point in a base may be represented using just its old vertices.

Group the masses $\mu(H)$ by upper endpoints
$$
     t_l=\min(2^l u,1),\qquad l=0,\ldots,\lceil\log_2 n\rceil ,
$$
using $t_0=u$ for all masses at most $u$. Each later bin has $\mu(H)\ge t_l/2$. For a fixed bin $t=t_l$, enlarge $H$ parallel to itself to a mass-$t$ halfspace $C$ (the full space if $t=1$) and use its assigned index $i$. Then $i\in\mathcal I_t(x)$.

Use a fixed choice of constants in the exponential bound in (7). Let $R_i$ be the largest $|\Xi_i y|$ among the old points satisfying this density upper bound, or zero if none. Then
$$
                 \Pr(R_i>L)\le C n t e^{-c L}\qquad(L\ge0),
$$
because the expected number satisfying both tests is bounded by integrating the exponential upper bound with the Jacobian from (5), using $\nu\le B\mu$. All old vertices of all pyramids assigned to $i$ satisfy the density bound. Also $|\Xi_i x|\lesssim 1+\log^+(m_i/f(x))$ whenever $i\in\mathcal I_t(x)$, by (7). Hence the **union** of those projected pyramids has volume at most
$$
               C a_i(1+\log^+(m_i/f(x)))^j(1+R_i)^j .
 \tag{12}
$$
Indeed their vertices all project from the same ball of the indicated order of radius in $\Xi_i$ coordinates, and the projected unit ball has volume comparable to $a_i$.

For $l>0$ any such contribution requires an event of probability at most $C e^{-c n t}$ for the given $i$, without any union bound over halfspace directions. In fact,
$$
               H\cap\{f\ge m_C e^{-L_0'}\}
$$
has $\mu$-mass at least $t/4$ for a fixed sufficiently large $L_0'$, by (5) for $C$. This convex set is in a bounded ball in $\Xi_i$ coordinates by (5) and (7), has normalized-coordinate volume bounded below, and $f\asymp m_i$ there. It contains a ball of fixed radius by John's theorem: the product of the semiaxes of its John ellipsoid is bounded below and all semiaxes are bounded above. A fixed finite grid thus gives a smaller ball in its interior, of $\mu$-mass $\gtrsim t$, which must be empty of old points since it is in the open side of $H$. Use the union of the emptiness events of all grid balls of at least that mass. For $l=0$ use the sure event, absorbing a constant since $nt=1$.

Multiply (12) by the relevant event indicator. Cauchy–Schwarz and the tail bound on $R_i$ give an $L^2(\mathcal X)$ bound of
$$
             C e^{-c n t}(nt)^C a_i (1+\log^+(m_i/f(x)))^j .
$$
This step does not require independence of the grid and vertex events. Sum in $i$ by (10), then sum over bins. Since $r=nt$, we obtain
$$
       \|\Delta_x^E\|_{L^2(\mathcal X)}
              \le C\sum_l e^{-c n t_l}(nt_l)^C T_{s_{t_l}} A_u^E(x).
 \tag{13}
$$

## 5. Variance comparison

Put $\Delta_x=\int\Delta_x^E\,d\omega(E)$, $g(x)=\mathbb E\Delta_x$, and let $\|\cdot\|_2$ on point functions refer to $L^2(\mu)$. The operators in (11) and (13) are independent of $E$. Integrate **before** taking the point-function norm, using Minkowski for the increment. Then (6), dyadic summability and comparability of the laws show
$$
       \|A_u\|_2\lesssim\|g\|_2,\qquad
               \int\mathbb E\Delta_x^2\,d\nu(x)\lesssim\|A_u\|_2^2 .
 \tag{14}
$$
Moreover each operator output at scale $s$ is supported on $W_s$. By Cauchy–Schwarz in $x$ and (6), the integrated version of (13) gives
$$
                   \int g\,d\nu\lesssim u^{1/(2d)}\|A_u\|_2 ;
 \tag{15}
$$
the extra polynomial in $nt_l$ from $s_{t_l}^{1/(2d)}$ after removing $u^{1/(2d)}$ is absorbed in the sum. In (11) the individual events used to lower-bound $g_E$ need not hold simultaneously, because each is averaged over the old sample with the inserted point held fixed.

For iid samples Efron–Stein with the deletion predictor bounds the variance above by $n\int\mathbb E\Delta_x^2\,d\nu(x)$. Orthogonal projection onto the sum of centered one-coordinate functions gives the lower bound
$$
            n\left(\int g^2\,d\nu-\left(\int g\,d\nu\right)^2\right),
$$
since conditioning on one observation gives a constant plus $g$ there. In the Poisson model the upper bound is the same and the lower bound is $n\int g^2\,d\nu$. For example, take $M'$ independent trials, each present with probability $n/M'$ and of law $\nu$ when present. The lower subtraction term for the trials is $(n^2/M')(\int g_{M'}\,d\nu)^2$ with the old sample made of the other $M'-1$ trials. Pass to the limit by count convergence; the necessary moments are uniformly integrable for fixed $n$ and laws, since $F$ is bounded by a constant times one plus the $d$th power of the largest sample norm, and the expectation of any positive power of that maximum is bounded by the corresponding sum expectation. All such moments of the sampling law are finite by (5). Equations (14)–(15) now prove (2).

## 6. Radial reference laws

The effective cap in any direction is the ordinary round cap of the ball of radius $a+b$ cut at distance $a$. Its probability is comparable to $u$ by (5). The part above $a+b/2$ in that direction has at least a fixed fraction of the cap volume, by dilation by $1/2$ about its tip; density on the cap is between $f(a)/e$ and $f(a)$. On the other hand the directional survival function is log-concave by Prékopa's theorem, equals $1/2$ at zero and $u$ at $a$. Thus
$$
          c_d u\le\mu\{x_1\ge a+b/2\}\le
                            u\exp[-(b/(2a))\log(1/(2u))].
$$
This proves $b/a\lesssim_d1/\log n$. The cutoff $a$ lies inside the support, so $b>0$.

Slicing the round cap, with radius of order $\sqrt{ab}$ on its lower half, gives
$$
           u\asymp f(a)b(ab)^{(d-1)/2}.
$$
Each projected cap with normal in $E$ is the same round cap in dimension $j$, and some such cap contains $x$ in the full space precisely when $|x|\le a+b$ and $|\pi_E x|\ge a$. Hence
$$
     A_u^E(x)\asymp b(ab)^{(j-1)/2}
                        \mathbf1_{\{|x|\le a+b,\ |\pi_E x|\ge a\}} .
$$
The prefactor equals $a^j\delta^{j+1}$. The shell $a\le|x|\le a+b$ and its outer half both have probability comparable to $f(a)a^{d-1}b\asymp u\delta^{1-d}$. On the shell $|\pi_E x|\ge a$ requires $\operatorname{dist}(x/|x|,E)\le2\delta$; on its outer half distance at most $\delta/2$ suffices for large $n$.

Let $G_c$ denote $G$ with the tube radius changed from $\delta$ to $c\delta$, keeping the prefactor unchanged. Then $\|G_2\|_2\lesssim_d\|G_{1/2}\|_2$. Indeed whenever $\operatorname{dist}(\theta,E)\le2\delta$, a spherical neighborhood of chordal radius $\delta/4$ about the normalized projection of $\theta$ onto $E$ is in the narrower tube, and lies inside the spherical neighborhood of radius $5\delta$ about $\theta$ for small $\delta$. It occupies a fixed fraction of the latter by spherical area comparison. Thus $G_2$ is bounded by a constant times the local spherical average of $G_{1/2}$ at radius $5\delta$, which is an $L^2$ contraction by Jensen and rotational invariance. Using polar integration in (2) gives (4).

For Haar probability on the $j$-planes the probability of the tube condition for any fixed unit vector is comparable to $\delta^{d-j}$, with value one if $j=d$. This follows by taking a uniform unit vector and a fixed plane: the squared distance for $j<d$ has beta parameters $(d-j)/2,j/2$, by normalizing independent standard normal coordinates. Thus the Kubota version of $G$ is comparable to $a^j\delta^{d+1}$ everywhere. Equation (4) yields (3).

To relate this to [Pafis–Pandis, Lemma 3.3](https://arxiv.org/pdf/2608.21663#page=9) for full-support radial log-concave laws, their radius $r_n$ and next-level width $h_n$ satisfy $h_n/r_n\to0$ by concavity of the inverse level radius at high levels and
$$
                    f(r_n)(r_n h_n)^{(d-1)/2}h_n=c_{\mu,d}/n.
$$
Thus the cap mass at $r_n$ is comparable to $1/n$ by (5) and round-cap slicing. For any two such comparable small masses, with radii $a_1\le a_2$ and next-level widths $b_1,b_2$, the width is nonincreasing: if $\phi(r)=-\log(f(r)/f(0))$ is radial convex then $\phi(r+s)-\phi(r)$ is nondecreasing in $r$ for fixed $s\ge0$. Moreover $a_2-a_1=O(b_1)$, because in the coordinates of (5) at the first cap the functional measuring radial-axis displacement has linear norm at most $b_1$ (its width on the John ball is at most $b_1$), and the second cap has a fixed fraction of the first mass. The exponential tail in (5) gives the bound. Thus $a_2\asymp a_1$; comparing the two mass formulas and using $f(a_2)\le f(a_1)$ forces $b_2\gtrsim b_1$. This proves scale equivalence, with constants allowed to depend on the fixed law for this comparison alone.
