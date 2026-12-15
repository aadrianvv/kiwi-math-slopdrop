# Sharp variances for intrinsic volumes and positive projection mixtures in arbitrary containers

Research draft.

## 1. Results

Fix $d\ge2$. Let $K\subset\mathbb R^d$ be any convex body and $\mu$ normalized Lebesgue measure on $K$. We allow a sampling law $\nu$ with
$$
                    B^{-1}\mu\le\nu\le B\mu,\qquad B\ge1 .
 \tag{1}
$$
The case $B=1$ is uniform sampling. Take $P_n$ to be the hull of $n$ iid observations or the hull of a Poisson process of intensity $n\nu$. Write $\pi_E$ for orthogonal projection onto a linear subspace $E$. Let $\omega$ be any finite **nonnegative** Borel measure on the disjoint union of Grassmannians of dimensions $1,\ldots,d$, and put
$$
            F(P)=\int |\pi_E P|_j\,d\omega(E),\qquad j=\dim E
$$
inside the integral. Use $F(\varnothing)=0$. This includes individual projections, sums of their volumes, and all intrinsic volumes of positive index via the Cauchy–Kubota formula. No uniformity of the directions or absolute continuity of $\omega$ is assumed.

Define $Q_E=\pi_E K$. A projected cap is the intersection of $Q_E$ with a closed halfspace in $E$, and its **mass** is the probability of that cap under $(\pi_E)_\#\mu$, i.e. the normalized volume of its full lift in $K$. Put
$$
 \begin{split}
 A_t^E(x)&=\big|\{z\in Q_E:\ \pi_E x,z\text{ belong to a common projected cap of mass }\le t\}\big|_j,\\
 A_t(x)&=\int A_t^E(x)\,d\omega(E).
 \end{split}
 \tag{2}
$$
The outside $|\cdot|_j$ in (2) is **Lebesgue volume**, not projected probability. The mass convention uses the uniform reference law even in (1). For measurability, the least common mass is obtained by minimizing over unit normals in $E$, cutting at the smaller of the two scalar projections on that normal. This is continuous on the relevant bundle by compactness, local orthonormal frames and continuity of cap volume. Thus (2) is measurable.

**Theorem A (geometric variance formula).** Uniformly in $K,\nu,\omega$, for $n$ sufficiently large depending only on $d,B$, in both models,
$$
                \boxed{\operatorname{Var} F(P_n)
                   \asymp_{d,B} n\int_K A_{1/n}(x)^2\,d\mu(x).}
 \tag{3}
$$
The square here is **after integrating over directions**, and captures the mixed terms with a common inserted point. We do not claim a corresponding equivalence for an individual off-diagonal covariance or a signed combination.

**Theorem B (worst-case order and fixed polytopes).** For $1\le j<d$ and $r=d-j+1$,
$$
             \boxed{\sup_K\frac{\operatorname{Var}V_j(P_n)}{V_j(K)^2}
                              \asymp_{d} n^{-2/r}}
 \tag{4}
$$
for uniform samples. In fact every fixed full-dimensional polytope attains this order, with constants allowed to depend on it. The upper bound and fixed-polytope order remain valid under (1) with additional dependence on $B$. For a fixed polytopal container, the corresponding centered, variance-standardized intrinsic volume cannot converge to a standard Gaussian. The statement excludes $j=d$; the volume variance has a different order.

For context, [Bárány–Fodor–Vígh, Theorems 1–2](https://www.renyi.hu/~barany/cikkek/123.pdf#page=3) give the smooth positive-curvature variance order $n^{-(d+3)/(d+1)}$, and [Böröczky–Fodor–Reitzner–Vígh, Theorem 1.2](https://www.renyi.hu/~carlos/meaninrandom.pdf#page=2) treat mean width with a rolling ball. See [Thäle–Turchi–Wespi, Theorem 1.1](https://www.ams.org/proc/2018-146-07/S0002-9939-2018-14000-9/S0002-9939-2018-14000-9.pdf#page=2) for a smooth-body CLT. Planar polygonal perimeters already have non-Gaussian limit laws, notably [Bräker–Hsing, §4, Theorems 4–5](https://link.springer.com/content/pdf/10.1007/s004400050176.pdf#page=11) and, for Poisson sampling, [Khamdamov–Chay–Sharipova (2022)](https://www.mathnet.ru/php/archive.phtml?jrnid=vtgu&option_lang=eng&paperid=948&wshow=paper). [Bárány (1989), Theorem 4](https://www.renyi.hu/~barany/cikkek/34.pdf#page=4) is the fixed-polytope **mean** order used below. The present argument uses the common-cap operator of the repository's [wet-part variance proof](../../../results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md); it is not a new proof claim for ordinary volume alone.

## 2. Two full-dimensional tools

Write $R_s(x,y)$ for the indicator of membership in some common cap of $K$ with $\mu$-mass at most $s$, and
$$
             \mathcal R_s g(x)=s^{-1}\int_K R_s(x,y)g(y)\,d\mu(y).
$$
We use the common-cap estimate
$$
                 \|\mathcal R_s\|_{L^2(\mu)\to L^2(\mu)}\le C_d
                           \qquad (s>0).
 \tag{5}
$$
To recall its proof, normalize volume to one by homothety and put $h(\xi)=\sup_K x\cdot\xi$. The transform $Lf(\xi)=\int_K e^{x\cdot\xi-h(\xi)}f(x)\,dx$ has $L^2$ norm at most $(2\pi)^{d/2}$. Indeed pair with a compactly supported $L^2$ test function and insert a complex multiplier $\zeta$ on the exponent. The pairing is entire and bounded by the product of the $L^1$ norms on the closed right half-plane. At $\zeta=iu\ne0$ Plancherel bounds it by $(2\pi)^{d/2}|u|^{-d/2}$ times the product of the $L^2$ norms. Multiply by $\zeta^{d/2}/(1+\varepsilon\zeta)^d$ using the branch positive on the positive axis; apply maximum modulus on growing right half-disks (decay on the semicircle and continuity at zero). Evaluate at one and send $\varepsilon\downarrow0$.

The resulting positive kernel of $L^*L$ at $x,y$ is
$$
     \frac{d!}{2^d}|(K-z)^\circ|,\qquad z=(x+y)/2 ,
$$
by integrating the exponential of minus twice the support function of $K-z$. For interior $z$, this is at least $1/(d!\,m(z))$, where $m(z)=|(K-z)\cap(z-K)|$. Indeed choose $d$ vectors in the polar of maximal absolute determinant $a$. Their simplex with zero has volume $a/d!$. Each coordinate of every polar vector in this basis has magnitude at most one, so the signed dual basis lies in $K-z$ and its crosspolytope has volume $2^d/(d!a)$. If $R_s(x,y)=1$, then $m(z)\le2s$ by symmetry. Testing against nonnegative functions now gives (5); boundary points are null.

We also use the classical uniform wet-volume bound
$$
 W_s=\{x:\text{some cap through }x\text{ has mass }\le s\},\qquad
             \mu(W_s)\lesssim_d s^{2/(d+1)}
 \tag{6}
$$
([Bárány–Larman as stated in Bárány's survey, Theorem 6.3](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=6)), extending trivially to all $s>0$.

Here is an elementary cap comparison used repeatedly. For a cap $C$ of mass $u$ choose a John ellipsoid and call its concentric half the core. If $y$ is in this core and $y,x$ lie in some cap of mass $\le C_0t$ with $t\ge u$, then in the affine coordinates carrying the John ellipsoid of $C$ to the unit ball,
$$
                            |x-y|\lesssim_{d,C_0} t/u .
 \tag{7}
$$
Indeed the symmetric region of $K$ at $(x+y)/2$ contains, relative to that midpoint, a ball of radius $1/4$ and the two vectors $\pm(x-y)/2$. Its volume in these coordinates is at least $c_d|x-y|$ but at most twice the common cap volume, which is $O_{d,C_0}(t/u)$ since $C$ has normalized-coordinate volume between $|B^d|$ and $d^d|B^d|$. This proves (7).

## 3. Projection-adapted covers and insertion regions

Fix a plane $E$ of dimension $j$ and $u=1/n\le t\le1$. All caps in this section are full lifts with normal in $E$. For each unit normal in $E$ choose the unique height giving mass $t$ (for $t=1$ take the full width). Take a maximal collection $C_i$ of these caps with pairwise disjoint John cores. Such a finite collection exists since the cores have mass $\gtrsim_d t$. Write $D_i=\pi_E C_i$ and $a_i=|D_i|_j$.

There is a dimensional height multiplier $\Lambda$ such that the corresponding enlarged caps $\widehat C_i$ contain every lifted cap of mass at most $t$, in the sense of containment in some one $\widehat C_i$. Indeed enlarge first to mass $t$ along the same normal. Its core meets a selected core; applying (7) with both masses $t$ puts the whole cap in a bounded ball in the coordinates of the selected John ellipsoid. The selected cap has width at least two along its transformed normal, proving the assertion. By homothety about a support point,
$$
                  \mu(\widehat C_i)\lesssim t,\qquad
                  |\pi_E\widehat C_i|_j\lesssim a_i.
 \tag{8}
$$

For each $i$ shrink $C_i$ along the same normal to mass $u$, obtaining $C_i'$. Its height is at least $u/(dt)$ times that of $C_i$: the maximum parallel section area of $C_i$ is at most $d$ times its average section area, by taking cones to both ends. A homothety about a support point then gives
$$
                  |\pi_E C_i'|_j\ge (u/(dt))^j a_i .
 \tag{9}
$$
We need subsets $S_i$ of the John cores of $C_i'$ of mass $\gtrsim u$ with two properties. Let $\mathcal X$ be a Poisson sample of intensity $n\nu$ or an iid sample of size $n-1$, and write
$$
   g_E(y)=\mathbb E\left[
      |\pi_E\operatorname{conv}(\mathcal X\cup\{y\})|_j-
      |\pi_E\operatorname{conv}(\mathcal X)|_j\right].
$$
For $y\in S_i$ we have
$$
              A_u^E(y)\ge|\pi_E C_i'|_j,\qquad
              g_E(y)\gtrsim_{d,B}|\pi_E C_i'|_j .
 \tag{10}
$$
The first assertion is immediate. To verify the second, normalize the full John ellipsoid of $C_i'$ to the unit ball. In these coordinates the projection is an affine map with rank-$j$ linear part $L$. Use orthonormal coordinates in $(\ker L)^\perp$ with first axis the transformed cap normal, pointing toward its tip. It belongs to this subspace because the original normal belongs to $E$. The cutting coordinate is $\le-1$ as the ball lies inside the cap, and outside the cap all points have first coordinate below that cut.

Take $S_i$ to be a small full-dimensional ball about $e_1/4$ inside the half unit ball. Choose $j$ disjoint small full-dimensional balls inside the unit ball about points at first coordinate $-1/4$ forming a fixed nondegenerate $(j-1)$-simplex in $(\ker L)^\perp$ (one point if $j=1$). Each ball, including $S_i$, has mass $\gtrsim_d u$. Require exactly one old point in each of the $j$ latter balls and no others in $C_i'$. This has probability bounded below in either model: the ball probabilities are $\gtrsim_{d,B}1/n$, and $\nu(C_i')\le B/n$; use the Poisson or multinomial formula. All old points then have first coordinate $<-1/8$. For every $y\in S_i$ the simplex joining its projection to the $j$ old projected points has a fixed fraction above first coordinate zero. Its volume there is at least a constant times $|\det(L|_{(\ker L)^\perp})|$, meaning the absolute $j$-Jacobian of that restriction, by taking the balls small. This is comparable to $|\pi_E C_i'|_j$ since the normalized cap lies between the unit and $d$-balls. That portion is disjoint from the old projected hull. This proves (10).

At any $y$ the number of $S_i$ containing it is $O_d((t/u)^d)$. Indeed use (7) in the coordinates of just one such $C_i'$: all $C_l$ for which $y\in S_l$ lie in a ball of radius $O_d(t/u)$ there. Their disjoint John cores have normalized-coordinate volumes $\gtrsim t/u\ge1$. Together with (8)–(10) this gives the useful simultaneous bounds, with fixed dimensional $C_1$ and $m$ (e.g. $m=2d+1$):
$$
 A_t^E(x)\lesssim\sum_i a_i\mathbf1_{\widehat C_i}(x)
       \lesssim_{d,B}(t/u)^m \mathcal R_{C_1t} b_E(x),
       \qquad b_E=A_u^E\ \text{or}\ g_E .
 \tag{11}
$$
In fact for $x\in\widehat C_i$ every $y\in S_i$ shares that cap with $x$, and $\int_{S_i} b_E\,d\mu\gtrsim u (u/t)^j a_i$. Sum using the just established multiplicity. No simultaneous choice of coverings as $E$ varies is needed below: (11) bounds intrinsic measurable quantities independently of those choices.

## 4. Insertion bounds and the shared-point variance estimate

Let $\Delta_x^E$ be the random nonnegative increment whose expectation is $g_E(x)$, and write $\Delta_x=\int\Delta_x^E\,d\omega(E)$, $g=\int g_E\,d\omega(E)$. All $L^2(K)$ norms below use $\mu$, and the random-variable norm uses the law of $\mathcal X$.

For a newly covered projected point $z$, there exists a halfspace in $E$ containing $z,\pi_E x$ and no old projected point: strictly separate $z$ from the old compact hull and use that $z$ belongs to the enlarged hull. If the old sample is empty use any halfspace containing both. Contributions admitting such a witness of mass at most $u$ are bounded in total by $A_u^E(x)$. For the rest split the possible witness masses into bins with upper endpoints $t_l=\min(2^l u,1)$, $l=1,\ldots,\lceil\log_2 n\rceil$. Each witness in the bin has mass at least $t_l/2$, and lies in some $\widehat C_i$ at scale $t_l$ by §3. Its contribution is confined to $\pi_E\widehat C_i$, and $x\in\widehat C_i$ since the cap is a full lift.

For a given $\widehat C_i$, the probability of **any** such empty witness is $O_{d,B}(e^{-c n t_l})$. Normalize $\widehat C_i$ by its John ellipsoid. The witness has normalized-coordinate volume bounded below by a positive dimensional constant by (8) and lies in a fixed ball. Thus it contains a ball of dimensional radius bounded below: its John ellipsoid has product of semiaxes bounded below and all semiaxes bounded above. A fixed finite grid of small balls therefore contains one lying inside that witness. Each grid ball contained in $\widehat C_i$ has $\nu$-mass $\gtrsim t_l$, and the asserted estimate follows by a finite union bound. This argument can use the union of the grid-ball emptiness events directly.

Minkowski's inequality for the random-variable norm, (8) and (11) now give
$$
 \|\Delta_x^E\|_{L^2(\mathcal X)}
       \le A_u^E(x)+ C\sum_l e^{-c n t_l}(nt_l)^m
                   \mathcal R_{C_1t_l} A_u^E(x),
 \tag{12}
$$
adjusting the exponential constant after taking square roots. The bound holds pointwise, with no covering choices left on the right. Since the operators in (12) are independent of $E$, integrate against $\omega$ and apply Minkowski once more. We obtain (12) for $\Delta_x,A_u$ as well. By (5) and summability at dyadic scales,
$$
   \left(\int\mathbb E\Delta_x^2\,d\nu(x)\right)^{1/2}
             \lesssim \|A_u\|_2 .
 \tag{13}
$$
Moreover $A_u$ is supported on $W_u$, and each operator term at scale $t_l$ on $W_{C_1 t_l}$. Hence by Cauchy–Schwarz, (5) and (6) in (12),
$$
               \int g\,d\nu \lesssim u^{1/(d+1)}\|A_u\|_2.
 \tag{14}
$$
Indeed the extra factors $(nt_l)^{1/(d+1)}$ introduced after extracting $u^{1/(d+1)}$ are absorbed by the exponential.

In the other direction apply (11) with $t=u$ and $b_E=g_E$ and integrate over $E$ **before** taking the norm. Thus $A_u\lesssim\mathcal R_{C_1u}g$ and
$$
                    \|A_u\|_2\lesssim\|g\|_2 .
 \tag{15}
$$
This is why separate projecting directions need not have disjoint witnessing events, or even have compatible witnessing events: the first projection of the statistic uses a common inserted point and an expectation over the old sample.

For fixed size $n$, Efron–Stein with the deletion predictor gives $\operatorname{Var}F(P_n)\le n\int\mathbb E\Delta_x^2\,d\nu(x)$. Projecting onto the sum of centered one-coordinate functions of the observations gives the lower bound $n(\int g^2\,d\nu-(\int g\,d\nu)^2)$, since the conditional expectation given one point is a constant plus $g$ at that point. This and (13)–(15) give (3) for large $n$, using (1). In the Poisson case the same upper bound and the lower bound $n\int g^2\,d\nu$ follow, for example, by taking $M\to\infty$ independent trials each present with probability $n/M$, with law $\nu$ if present. For the sum of one-coordinate variances the subtraction term is now only $(n^2/M)(\int g_M\,d\nu)^2$, with $g_M$ the mean increment against the other $M-1$ trials. All limits follow by convergence of the counts and boundedness by $F(K)$ for this fixed instance. This proves Theorem A.

## 5. A projected shadow bound

Fix $1\le j<d$, $k=d-j\ge1$, $r=k+1$, one $E$ and the scale-$u$ cover from §3. First,
$$
                   \|A_u^E\|_2^2\lesssim_d u\sum_i a_i^2.
 \tag{16}
$$
Indeed put $f=\sum_i a_i\mathbf1_{\text{core of } C_i}$. The cores are disjoint and have mass between $c u$ and $u$, so $\|f\|_2^2\le u\sum_i a_i^2$. The first inequality of (11) and (8) give $A_u^E\lesssim\mathcal R_{C_1u} f$ by integrating over these cores. Apply (5).

We claim the following uniform deterministic estimate:
$$
             \sum_i a_i^2\ \lesssim_d\ |Q_E|_j^2\, u^{2/r}.
 \tag{17}
$$
Make an affine change in the projected space alone so that $B^j\subset Q_E\subset jB^j$. The cap preimages and all probability masses are unchanged; the volumes $a_i$ and $|Q_E|_j$ scale together. In these coordinates write $h_i$ for the height of $D_i$. For the projected probability density $f_E$, there is an interior $y_0$ with $f_E(y_0)\ge1/(2|Q_E|_j)$. On $\rho y_0+(1-\rho)Q_E$ the density is at least $\rho^k/(2|Q_E|_j)$ by the fiber homothety used in §1 of the mean-deficit proof: each fiber contains a translated $\rho$-dilate of the fiber at $y_0$.

Let $D_i^0$ be the image of the full John core of $C_i$. It has volume at least $c_d a_i$, and every point in it is at distance $\gtrsim_d h_i$ from $\partial Q_E$. To check the latter, $D_i$ contains a ball of radius $c_d h_i$ by homothety of $Q_E$ about a support point, since its total width is at most $2j$. On the other hand $D_i$ lies inside $d$ times the projected John ellipsoid, concentrically dilated. This ellipsoid therefore has least semiaxis $\gtrsim_d h_i$ and its half $D_i^0$ lies that far inside $D_i$. In particular $D_i^0\subset \rho y_0+(1-\rho)Q_E$ for $\rho=c'_d h_i$: from any such point a displacement of length $O_d(\rho)$ away from $y_0$ still stays in $Q_E$. We conclude that
$$
                         u\gtrsim h_i^k a_i .
 \tag{18}
$$
In particular $u\gtrsim h_i^d$ since $a_i\gtrsim h_i^j$, so all heights are $<1/2$ for large $n$.

Project each $D_i^0$ radially from zero onto $S^{j-1}$ to obtain its shadow $\Omega_i$ (use counting measure for $j=1$). Its measure is $\gtrsim_d a_i/h_i$. Indeed the cap plane lies at distance at least $1-h_i\ge1/2$ from zero, so each ray hitting $D_i$ has direction cosine with its normal at least $1/(2j)$ and intersects the cap in radial length $O_d(h_i)$. Now the shadows have **bounded multiplicity**. On any one ray select an outermost point of the finite union of the cores $D_i^0$ on that ray. This point belongs to every $D_i$ whose core hits the ray, since the halfspace defining the cap extends outward on that ray. Take one full lift of the selected point belonging to the corresponding full John core. That same lift lies in every one of these $C_i$. By (7) in the selected core coordinates their union lies in a bounded ball. Their full cores are disjoint with volumes bounded below there, so their number is bounded. Thus
$$
                       \sum_i a_i/h_i\lesssim_d 1 .
 \tag{19}
$$
Finally $a_i\lesssim h_i$ by slicing in a bounded body. If $h_i\le u^{1/r}$ then $h_i a_i\lesssim u^{2/r}$; otherwise (18) gives $h_i a_i\lesssim u h_i^{1-k}\le u^{2/r}$, including $k=1$. Multiply this maximum by (19) and undo the projected affine normalization to get (17).

By (16)–(17) and Minkowski,
$$
             \left\|\int A_u^E\,d\omega(E)\right\|_2
                \lesssim \sqrt u\,u^{1/r}\int |Q_E|_j\,d\omega(E)
$$
for any $\omega$ on $j$-planes. Applying Theorem A to the Kubota measure yields the upper bound in (4).

## 6. Matching lower bound at any fixed polytope

Let $K$ be a fixed polytope. Choose a $(j-1)$-face $L$, put $U=\operatorname{lin}(L-L)$, and take a unit normal $\theta_0$ in the relative interior of its normal cone. In a neighborhood of $E_0=U+\mathbb R\theta_0$, $E\cap U^\perp$ is a line, with a continuously chosen unit vector $\theta_E$ close to $\theta_0$. This follows by full rank of the projection $E\to U$ at $E_0$. All these normals support $K$ along $L$ and have a uniform positive support gap to the other vertices, after shrinking this open neighborhood. The cap of height $h$ in any such normal has $\mu$-mass at most $C_K h^r$: in any expression of a cap point as a convex combination of vertices the total coefficient on vertices outside $L$ is $O_K(h)$, so the point has distance $O_K(h)$ from $L$, a face of codimension $r$.

Take a fixed interior ball $B_0\subset K$ and $S=(1-\rho)L+\rho B_0$, with $\rho=c_K u^{1/r}$. Then $\mu(S)\gtrsim_K u$ and $|\pi_E S|_j\gtrsim_K u^{1/r}$ on the same open set of planes. Indeed $L$ contains a relative ball of dimension $j-1$ on which $\pi_E$ is uniformly nonsingular; the added ball gives width of order $\rho$ in every complementary direction. For $j=1$ the face is a vertex and the same calculation uses just the added ball. Every point of $S$ lies in the cap of height $\rho\,\operatorname{diam}K$ in each indicated direction, and this cap has mass at most $u$ for $c_K$ small. Thus for all $x\in S$ we have $A_u^E(x)\gtrsim_K u^{1/r}$ on the entire open family. Integrating and then squaring gives $n\|A_u\|_2^2\gtrsim_K u^{2/r}$ for the Kubota measure. Theorem A gives the required lower bound. Fixing a cube for each $d$ proves (4) with dimensional constants.

Lastly, by [Bárány's Theorem 4](https://www.renyi.hu/~barany/cikkek/34.pdf#page=4), the uniform iid mean deficit on this fixed polytope is $O_K(n^{-1/r})$. The same upper bound holds under (1) and in the Poisson case by extracting the uniform component of weight $1/B$, whose count is at least $n/(2B)$ except with exponentially small probability. Hence
$$
 \frac{V_j(P_n)-\mathbb E V_j(P_n)}
      {\sqrt{\operatorname{Var}V_j(P_n)}}
          \ \le\ \frac{V_j(K)-\mathbb E V_j(P_n)}
      {\sqrt{\operatorname{Var}V_j(P_n)}}\ \le C_{K,B}.
$$
This rules out convergence to a standard Gaussian. No particular non-Gaussian limit distribution is assumed in this argument.
