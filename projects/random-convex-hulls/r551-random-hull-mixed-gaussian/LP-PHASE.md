# Gaussian and non-Gaussian regimes for a random polytope pinned to a smooth boundary

Research manuscript. This is a self-contained companion; it does not assume the earlier disk or interior-origin drafts. The proof uses no computational certificate.

## 1. Setting and result

Let $K\subset\mathbb R^d$, $d\ge2$, be a convex body with $C^2$ boundary and everywhere positive Gauss curvature. Assume $0\in\partial K$. Let $g$ be a continuous, strictly positive probability density on $K$. Use either a Poisson process of intensity $n g(x)\,dx$ or $n$ independent observations with density $g$. Write $P_n$ for the convex hull **with the origin adjoined**. Sampling is by volume, not from the boundary. Put
$$
 A_p=\sum_{F\ {\rm facet\ of}\ P_n}|F|_{d-1}h_F^{1-p},
 \quad h_F=\operatorname{dist}(0,\operatorname{aff}F),\qquad 0\le p\le1.
$$
Here $t^0=1$ also at zero; set all values to zero for deficient hulls. Thus $A_0=d|P_n|$ and $A_1$ is surface area. We use the usual supporting-plane convention of [Hoehner, Li, Roysdon and Thäle, §1](https://doi.org/10.1002/mana.202200495). A nonnormalized positive continuous density in the Poisson statement is equivalent after a constant rescaling of $n$.

[Schulte and Trapp, EJP 29 (2024), no. 72, Theorems 4.1 and 4.5](https://doi.org/10.1214/24-EJP1129) treat pairs in a ball centered at zero. Their [published Remark 4.6](https://tore.tuhh.de/dspace-cris-server/api/core/bitstreams/8b5ae0f8-fdd4-4333-8ef5-cad70d91fa14/content#page=28) suggests an extension to smooth bodies. At a boundary origin the answer depends on the exponent; our result is not a contradiction of their centered-ball theorem. The proof builds on the usual parabolic scaling of random hulls, e.g. [Calka, Schreiber and Yukich](https://arxiv.org/abs/0912.4339), and on guarded insertion charts and a shared-Poisson interpolation used in the companion random-hull project. Here the singular powers require a second localization at the pinned point.

Set
$$
 D=d-1,\quad a=n^{-1/(D+2)},\quad q_p=1-p,\quad
 \gamma_p=\begin{cases}p,&p<1,\\0,&p=1.\end{cases}
$$
Call $p$ regular, critical or singular according as $4\gamma_p<D$, $4\gamma_p=D$ or $4\gamma_p>D$. In particular **both endpoints are regular**. Define
$$
 s_p=
 \begin{cases}
 a^{D/2+2}, &4\gamma_p<D,\\
 a^{D/2+2}\sqrt{\log(1/a)}, &4\gamma_p=D,\\
 a^{D+2q_p}, &4\gamma_p>D .
 \end{cases}
 \tag{1}
$$

**Theorem.** For every fixed finite list of distinct $p\in[0,1]$, in both sampling models the centered vector
$$
 \left((A_p-\mathbb E A_p)/s_p\right)_p
$$
converges jointly in law and in covariance to the same limit. Its covariance is positive definite. The regular block is Gaussian, the single critical coordinate when present is Gaussian, and these two blocks and the singular block are mutually independent. Every singular marginal is non-Gaussian. Therefore $\operatorname{Var}A_p\sim c_p s_p^2$ with a finite positive constant. The singular vector has a common explicit centered Poisson-paraboloid representation in §6; apart from coordinate factors it is universal. There are singular exponents only in dimensions $2,3,4$. This statement concerns centered statistics, not an uncentered approximation error or a uniform rate as $p$ varies.

## 2. Local changes and a weighted bound

We first work in the Poisson model, with intensity measure $\lambda_n$. At $y\in\partial K$ write $\nu_y$ for the outward unit normal, $h=y\cdot\nu_y$ and $\tau=y-h\nu_y$. In an orthonormal tangent frame use
$$
 x=y+a u-a^2 z\nu_y,\qquad u\in\mathbb R^D .
$$
Frames may be chosen locally continuously and globally measurably. Here $n\,dx=du\,dz$. Positivity of the second fundamental form and compactness give a uniform global bound $z\ge c|u|^2$ in the chart domain, by the local quadratic lower bound and strict convexity away from the point of contact. In a common physical neighborhood the lower boundary is at most $C|u|^2$ in these coordinates. The domain converges in measure on every fixed bounded box to
$$
 \mathcal D_y=\{(u,z):z\ge B_y[u,u]/2\},
$$
where $B_y$ is the positive second fundamental form in graph coordinates. Convergence of these charts holds also along convergent sequences of boundary points with continuous frames. We have
$$
 h\asymp |y|^2,\qquad |\tau|\le |y| .
 \tag{2}
$$
Indeed near zero write the boundary as $(\xi,\phi(\xi))$ with vertical direction inward, $\phi(\xi)=B_0[\xi,\xi]/2+o(|\xi|^2)$. Then $h=(\xi\cdot\nabla\phi-\phi)/\sqrt{1+|\nabla\phi|^2}$, and elsewhere strict convexity gives $h>0$.

Insert $x_s=(0,s)$ in the chart. For any $R\ge\max(1,\sqrt s)$ with $aR$ small enough, require a point in each of $d$ boxes with horizontal centers the vertices of a regular simplex of circumradius $R$ about zero, horizontal radii $\delta R$, and heights $[A R^2,(A+1)R^2]$. Add a box centered horizontally at zero with heights $[(A+2)R^2,(A+3)R^2]$ and the same radius. For small $\delta$, large fixed $A$ and then small $aR$ the boxes fit and are disjoint. Guard failure has probability at most $Ce^{-c R^{D+2}}$. On success there is a full-dimensional local hull almost surely.

Every closed halfspace containing $x_s$ with no guard strictly inside is then of the form
$$
 z\le b+w\cdot u,\qquad s\le b\le CR^2,\quad |w|\le CR .
 \tag{3}
$$
The horizontal guard hull contains a ball about zero of radius $cR$, and all guards are deeper than $s$. Thus the vertical coefficient in the superlevel inequality is negative; normalize it to $-1$ and evaluate on a guard maximizing $w\cdot u$. This gives (3). By the global lower quadratic bound, this halfspace meets the domain only in
$Q_{C_0R}=\{|u|\le C_0R,\ 0\le z\le(C_0R)^2\}$, chosen also to include the guards. All visible old facets and all new facets have such exterior halfspaces. This works globally and in the restricted box, so the lists of changed facets agree. Retain the deterministic origin if it lies in that box. This assertion holds also with one other deterministic observation present for almost every pair of insertion locations: degeneracies have measure zero, by absolute continuity. All estimates below apply off those null sets.

For a changed facet let $T$ be its horizontal projection in the scaled chart, and let $w,b$ be as in (3). Its contribution to $A_p$, divided by $a^D|T|_D$, is
$$
 \sqrt{1+a^2|w|^2}\ f_p\left(
 \frac{h+a\tau\cdot w-a^2b}{\sqrt{1+a^2|w|^2}}\right),
 \qquad f_p(t)=t^{q_p}.
 \tag{4}
$$
This uses the normal $(\nu_y+a w)/\sqrt{1+a^2|w|^2}$ and the support is nonnegative because the origin belongs to the hull. For the difference of the new and old sums,
$$
 \Delta\sum |T|_D=0,\qquad \Delta\sum |T|_D w=0 ,
 \tag{5}
$$
by the normal and tangential components of the vanishing area-weighted sum of outer normals of a closed polytope. Thus the constant and linear terms in (4) cancel in the insertion.

Write $r=|y|$. If $r\ge C_1 aR$ with a large fixed $C_1$, the support in (4) is comparable to $r^2$ throughout the expansion in $a$ from zero to its specified value. For $p<1$ the quadratic coefficient is
$$
 J_p(y;b,w)=- f_p'(h)b+\tfrac12(f_p(h)-h f_p'(h))|w|^2
                 +\tfrac12 f_p''(h)(\tau\cdot w)^2 .
 \tag{6}
$$
It is $O(r^{-2p}R^2)$, and the remainder after the quadratic term is $O(a^3 r^{-1-2p} R^3)$. For example divide (4) by $r^{2q_p}$ and differentiate three times with respect to $aR/r$: the scaled support ranges over a fixed compact positive interval, and $|\tau|/r,|w|/R,|b|/R^2,r$ are bounded. For $p=1$ one has $J_1=|w|^2/2$ and remainder $O(a^4R^4)$ for every $r$. If $r<C_1 aR$ and $p<1$, (4) is simply $O((aR)^{2q_p})$.

In a fixed small inner tube use $x=y-a^2 s\nu_y$ and define
$$
 U_x=(\operatorname{dist}(x,\partial K)/a^2)^{(D+2)/2},\qquad
 b_p(x)=a^{D+2}(r+a)^{-2\gamma_p}.
$$
Use the same definition of $U_x$ everywhere and set $r=1$ outside the tube when defining $b_p$. Write $D_x A_p$ for the add-one increment. We obtain, for every fixed $k\ge1$,
$$
 \mathbb E|D_x A_p|^k\le C_k b_p(x)^k e^{-c_k U_x}.
 \tag{7}
$$
The same holds with one extra point present. Moreover if $s\le R^2$ and $aR$ is sufficiently small, an increment restricted to $Q_{C_0R}$ on guard success and set to zero on failure differs from the actual increment in $L^k$ by at most $C_k b_p(x)e^{-c_k R^{D+2}}$.

Here are details. On guard success (4)–(5) and the preceding two cases bound the absolute increment by $b_p(x)$ times a fixed polynomial in $R$ and the local count: each projected facet has area at most $CR^D$, and their number is at most polynomial in the count. In the small-$r$ case use $(r+a)^{2p}\le C(aR)^{2p}$. The count has mean $O(R^{D+2})$, up to the fixed additional points. For large $s$ in the tube a full-dimensional simplex enclosing $x_s$ is forced by boxes about points surrounding $(0,1)$ strictly inside $z>C|u|^2$, scaled by $(\sqrt{s},s)$; they fit upon reducing the tube. Failure has probability at most $Ce^{-cU_x}$, and the insertion is zero otherwise. Outside the tube use boxes in a fixed ball, at cost $Ce^{-cn}$. In the tube try dyadic guard scales from $\max(1,\sqrt s)$ to a sufficiently small constant times $1/a$; choose the tube thin enough that such scales exist. At the first successful scale use Cauchy–Schwarz with the enclosure failure if it is the initial scale, and otherwise with the preceding guard failure. Polynomial moments are absorbed by the exponential bounds. The last possible scale is comparable to $1/a$, and on its failure the global bound polynomial in the total count suffices. This proves (7). The restricted assertion follows from guard locality and Hölder's inequality with (7). These proofs work also for independent samples of any size between $n/2$ and $2n$ by the same empty-box bounds and binomial count moments.

## 3. A positive covariance formula

For $v\in[0,1]$ let two copies consist of a shared Poisson process of intensity $v\lambda_n$ and independent private processes of intensity $(1-v)\lambda_n$. For the statistics used here,
$$
 \operatorname{Cov}(F,G)=\int_K\int_0^1
       \mathbb E[D_xF^1 D_xG^2]\,dv\,\lambda_n(dx).
 \tag{8}
$$
Differentiate the expectation of $F^1G^2$ with respect to the common fraction: the derivative of the shared input inserts into both copies, while the two private derivatives subtract the one-sided changes, leaving the product of increments. The finite Poisson series justifies differentiation by polynomial growth; endpoints give the identity. In particular for $F=G$ the integrand is nonnegative by conditioning on the shared process, and
$\operatorname{Var}F\le\int\mathbb E|D_x F|^2\,d\lambda_n$ by Cauchy–Schwarz.

The tubular Jacobian is $a^2(1+O(a^2s))$ with $na^2=a^{-D}$. Near zero surface area in radius $r$ is comparable in polar coordinates to $r^{D-1}dr\,d\theta$, by the graph representation (for $D=1$ the sphere has two points). In particular for any fixed $c>0$
$$
 \int_K b_p(x)^2 e^{-cU_x}\,\lambda_n(dx)
 \le C a^{D+4}\left(1+\int_0^1 (r+a)^{-4\gamma_p}r^{D-1}\,dr\right)
 \le C' s_p^2 .
 \tag{9}
$$
This gives all upper variance bounds. Similarly two distinct coordinates with $2(\gamma_p+\gamma_{p'})<D$ have covariance $O(a^{D+4})$, hence the critical coordinate and regular ones are asymptotically uncorrelated after their separate normalizations.

## 4. The regular and critical covariance limits

For $y\ne0$ fixed take the coupled Poisson processes on $\mathcal D_y$ with marginal density $g(y)$ and common fraction $v$. Define
$$
 L_p(y,s)=\Delta\sum |T|_D J_p(y;b,w)
$$
at insertion $(0,s)$ into each process, using the first successful dyadic guard scale $R\ge\max(1,\sqrt{s})$. There is no deterministic origin in these limiting charts. The finite-box prescription is consistent on enlargement by (3), and the guard and enclosure bounds have no upper cutoff. Thus $L_p$ has all moments, bounded in order $k$ by $C_k r^{-2k\gamma_p} e^{-c_k s^{(D+2)/2}}$ up to fixed constants.

In any fixed box the scaled Poisson intensities converge in $L^1$; couple by taking their minimum and adding the two remainders, separately for common and private inputs. The deterministic origin is outside the box eventually. Hence
$a^{-D-2}D_x A_p$ converges locally to $L_p$ by (4)–(6); use a fixed large guard scale, then let it grow. Bound (7) for fourth moments gives convergence of expected products. For regular pairs the integrability at zero in (9) allows dominated convergence in (8). Their normalized limiting covariance entries are
$$
 \int_{\partial K} g(y)\int_0^\infty\int_0^1
       \mathbb E[L_p^1(y,s)L_{p'}^2(y,s)]\,dv\,ds\,dS(y).
 \tag{10}
$$

For a critical coordinate $p=D/4<1$ use $\xi=t\theta$ in the graph near zero, $|\theta|=1$, and set $\kappa_\theta=B_0[\theta,\theta]/2$. When $t\to0$ and $a/t\to0$ we have $h/t^2\to\kappa_\theta$ and $\tau/t\to\theta$ in frames continuous at zero. The origin escapes each fixed local box. In (6), $t^{2p}J_p$ tends to
$$
 J_{p,\theta}^*(b,w)
 =-q_p\kappa_\theta^{-p}
       \left(b+\frac{p}{2\kappa_\theta}(\theta\cdot w)^2\right).
 \tag{11}
$$
The scaled remainder tends to zero on fixed boxes by the $a/r$ factor in §2. Let $L^*_{p,\theta}(s)$ be the corresponding signed sum with the two limiting processes now on $\mathcal D_0$, marginal density $g(0)$. The limiting critical variance is
$$
 g(0)\int_{\mathbb S^{D-1}}\int_0^\infty\int_0^1
   \mathbb E[(L^*_{p,\theta})^1(s)(L^*_{p,\theta})^2(s)]\,dv\,ds\,d\theta .
 \tag{12}
$$
Indeed $t<a$ and the region outside a fixed small graph have variance contributions $O(a^{D+4})$ in (8) by (7). On $a\le t\le t_0<1$, after weighting each increment by $t^{2p}a^{-D-2}$, the polar factor in the normalized integral is $dt/(t\log(1/a))$ up to a graph Jacobian tending to one. Substitute $t=a^\beta$ for $0<\beta<1$ and extend by zero where $t>t_0$. For each such $\beta$ the two-scale limit above applies. Equation (7) bounds the product by an integrable exponential in $s$ uniformly after expectation; tube and graph Jacobians are bounded. Dominated convergence proves (12).

**Positivity.** The integrands for variances and all linear combinations in (10)–(12) are nonnegative by conditioning. For each fixed chart and insertion they approach the corresponding second moment at $v=1$: on a fixed large guarded box the copies coincide with probability tending to one as $v\uparrow1$, and the tails are controlled by the guard and moment bounds. It suffices to give a nonzero insertion with positive probability on an open set of parameters.

In the limiting chart take a small horizontal regular $D$-simplex of inradius $\rho$ centered at $(0,2)$ in the plane $z=2$, and insert $(0,2-H)$ for small $H>0$. Require one point in a small box around each vertex and no others in $z\le4$. The boxes are strictly inside the domain for small fixed $\rho$ and the event has positive probability. Every segment from the insertion to an outside point crosses the relative interior of the wall: the horizontal displacement there is bounded by $CH\sqrt z/(z-2+H)$ for $z>4$. This remains true under small wall perturbations, as an affine error of size $\delta(1+|u|)$ in the wall height is at most $C\delta z$ outside. The crossing for a convex combination is a convex combination of crossings, with weights proportional to the respective total normal distances between the insertion and far endpoints. Mixing in wall points preserves the crossing condition. Thus only the wall is replaced, by the facets of the pyramid. Full dimension is assured almost surely by the deeper process. In the ideal picture the new horizontal projections have equal areas and slopes $(H/\rho)u_i$ where the $u_i$ are the unit facet normals of the regular simplex, with $\frac1d\sum_i u_i u_i^\top=I_D/D$ by regularity.

For any linear combination $f$ of the regular functions, the response from (6), divided by wall area, is
$$
 f'(h)H+\frac{H^2}{2\rho^2}
 \left(f(h)-h f'(h)+|\tau|^2 f''(h)/D\right).
 \tag{13}
$$
If this vanishes for all $y\ne0$ and small $H$, then $f'$ vanishes on the interval of positive support values because the support function ranges continuously from zero to a positive maximum. The quadratic coefficient forces the resulting constant to be zero. Distinct powers of $h$ are independent on every positive interval, by setting $h=e^v$ and taking successive derivatives at an interior point. Thus a nonzero combination has a nonzero response somewhere. For (11) the linear term in the response is $q_p\kappa_\theta^{-p}H$, also nonzero. Continuity gives the required open sets of $y$ or $\theta$, insertion depths and small wall perturbations. This proves positive definiteness of (10) and positivity of (12).

## 5. Gaussian convergence, including the logarithmic scale

Fix a real linear combination $Z$ of the regular and critical coordinates centered and normalized by (1). Write $I_x=D_x Z$ and let $b(x)$ be the sum of $b_p(x)/s_p$ for the participating exponents, times a fixed constant absorbing the coefficients. For nonzero combinations
$$
 \sup b=:\epsilon_n\longrightarrow0,\qquad
 \int b(x)^2 e^{-cU_x}\,\lambda_n(dx)\le C_c .
 \tag{14}
$$
The first assertion uses $a^{D/2-2\gamma_p}$ in the regular case and $1/\sqrt{\log(1/a)}$ at criticality, and the second follows from (9). Bound (7) holds for $I_x$ with envelope $b(x)$.

Using the coupling in (8), condition on $\eta_n^2=\eta$ and write
$$
 G_x(\eta)=\int_0^1 \mathbb E[I_x^1 I_x^2\mid\eta_n^2=\eta]\,dv,\qquad
 G=\int G_x\,d\lambda_n .
$$
The conditional first copy is obtained by independently keeping points of the second with probability $v$ and adding an independent process of intensity $(1-v)\lambda_n$. We have $\mathbb E G=\operatorname{Var}Z$ and
$$
 |\operatorname{Cov}(G_x,G_{x'})|
 \le C b(x)^2 b(x')^2
 e^{-c(U_x+U_{x'}+(|x-x'|/a)^{D+2})}.
 \tag{15}
$$
To see this, Jensen and (7) give $\|G_x\|_2\le C b(x)^2 e^{-c U_x}$ by fourth moments. Replacing both increments by their guarded box versions gives an $L^2$ error at most $Cb(x)^2 e^{-cR^{D+2}}$ by §2, using the fourth moment of each factor. This conditional approximation is a function only of $\eta$ in the box, since thinning and independent addition restrict locally. Take $R=c_0|x-x'|/a$ with $c_0$ small. For $R\ge1$, both points in the tube and both depths $s\le R^2$, the boxes are disjoint since their physical radii about the insertion are at most $CaR$. The approximations are independent. If either depth exceeds $R^2$, or a point is deeper than the tube, its enclosure exponential already gives the distance factor, since $K$ is bounded. For $R<1$ that factor costs a constant. Combining the distance and individual bounds by a geometric mean proves (15).

Uniformly in $x$,
$$
 \int_K e^{-c(U_{x'}+(|x-x'|/a)^{D+2})}\,\lambda_n(dx')=O(1).
$$
Indeed the area of each parallel surface in the tube inside a ball of radius $t$ is $O(t^D)$ uniformly by finitely many $C^2$ graph charts and a small tube. Distance annuli of width $a$ give $O(a^D)$ on each surface, and depth integration gives $O(a^2)$. Now $na^{D+2}=1$; the deep interior is exponentially negligible. Thus (14)–(15) yield $\operatorname{Var}G=O(\epsilon_n^2)$.

For $\psi(t)=\mathbb E e^{itZ}$, apply (8) to $Z,e^{itZ}$ and expand the second increment to first order. The absolute error before multiplying by $i$ in $\psi'$ is at most
$$
 \tfrac12 t^2\int\!\!\int_0^1
      \mathbb E[|I_x^1||I_x^2|^2]\,dv\,\lambda_n(dx)
 \le C t^2\epsilon_n
$$
by (7) and (14). Hence
$$
 \psi'(t)=-t\mathbb E[G e^{itZ}]+O(t^2\epsilon_n)
         =-t\operatorname{Var}(Z)\psi(t)+O((|t|+t^2)\epsilon_n).
$$
Integrating this scalar differential equation on compact intervals and using §§3–4 proves convergence to the corresponding Gaussian. Cramér–Wold gives joint convergence and independence of the regular and critical blocks by their zero limiting cross covariance.

## 6. The singular block

Use the chart at zero with inward direction vertical, writing physical points as $(a u,a^2 z)$ and adjoining zero. We explain the centered limit, which need not be the limit of the uncentered defect. A lower facet in scaled coordinates has plane $z=b+w\cdot u$, polytope above it. We have $b\le0$. Its contribution to $A_p/s_p$ for singular $p$ is exactly
$$
 |T|_D(-b)^{q_p}(1+a^2|w|^2)^{p/2}.
 \tag{16}
$$
Choose a smooth compactly supported cutoff $\chi$ on $\mathbb R^D$, equal to one near zero, zero off a fixed ball and taking values in $[0,1]$. For $R\ge1$ let $F_{p,a,R}$ sum (16) times $\chi(w/R)$ over lower facets only. The cutoff in ordinary physical normals $N$ equals
$$
 c_{a,R}(N)=\chi\left(\frac{N_{\rm tan}}{aR\,N\cdot\nu_0}\right)
 \quad(N\cdot\nu_0>0)
$$
and is zero otherwise. Here $N_{\rm tan}$ is the projection onto the tangent space at zero.

For fixed $R$, only a bounded box $Q_{CR}$ at zero matters: $z\ge c|u|^2$ and $z\le w\cdot u$ on each contributing facet or in its exterior portion of the domain. Thus $|u|\le CR$, $z\le CR^2$. Also $|b|\le CR^2$ and the projected lower facets have disjoint relative interiors. The sum is deterministically bounded for fixed $R$ and small $a$. To determine the list from the box even if its hull is deficient, enumerate affinely independent $d$-tuples of the available observations and the pin, without requiring that a tuple contain the pin. Test their lower supporting planes with slopes in the cutoff support for emptiness on the outer side, using all box points and the pin. No outside point can invalidate the test or lie on the plane. The algorithm agrees almost surely for a globally full-dimensional sample. On global deficiency it may instead produce a single spurious simplex if all available observations are coplanar, in which case use the local version for approximation; the $L^2$ error for fixed $R$ is exponentially small in $n$. General position holds almost surely.

Let $\Pi$ be Poisson on $\mathcal D_0$ with density $g(0)$ and pin zero. Define
$$
 F_{p,R}=\sum_{\text{lower facets of }\Pi\cup\{0\}}
     |T|_D(-b)^{q_p}\chi(w/R)
$$
by the same finite-box rule. One can couple the scaled input and this process simultaneously for all fixed boxes by thinning a common marked system with the chart intensity densities. Those densities converge in $L^1$ on fixed boxes. With probability tending to one all points in the box agree, and the last factor of (16) tends to one uniformly. This proves $F_{p,a,R}\to F_{p,R}$ in $L^2$ for fixed $R$.

We claim the tail estimate
$$
 \limsup_{a\to0}\operatorname{Var}\left(A_p/s_p-F_{p,a,R}\right)
 \le C R^{D-4p},\qquad 4p>D,\quad p<1.
 \tag{17}
$$
The cutoff must be smooth: bounding an uncanceled sum of separate facet areas across a sharp cutoff would not justify this estimate.

Here are the details. In the chart of §2, write $L$ for the guard scale, reserving $R$ for the cutoff radius. The normal of a changed facet lies within $CaL$ of $\nu_y$; also $|\nu_y-\nu_0|\asymp r$ by the positive shape operator near zero and compactness and strict convexity elsewhere. The cutoff equals one in an angular ball about $\nu_0$ of radius $c aR$ and vanishes outside one of radius $CaR$, with first and second derivatives bounded by $C/(aR)$ and $C/(aR)^2$ in smooth normal coordinates, for $aR$ small. Multiply (4) by $1-c_{a,R}(N)$, with the physical normal $N$ from (4). The same polynomial guard bound as in §2 holds, uniformly in $R$. For $r<C_1 aL$ use the direct size bound there. For $r\ge C_1 aL$ interpolate the normal through
$N(\lambda)=(\nu_y+\lambda w)/\sqrt{1+\lambda^2|w|^2}$, $0\le\lambda\le a$. If a derivative of the cutoff is active on the path, then $r\asymp aR$, taking $C_1$ sufficiently large. Derivatives along this path of orders one and two are therefore bounded by $CL/r$ and $CL^2/r^2$. The uncut expression and its first two derivatives in $\lambda$ are bounded by $Cr^{2q_p}(L/r)^i$, $i=0,1,2$, as in §2. The value at $\lambda=0$ is constant across the facets and the first derivative is linear in $w$, so (5) still cancels both and the quadratic bound is $Ca^2L^2 r^{-2p}$.

Consequently (7) continues to hold for the tail statistic $A_p-s_p F_{p,a,R}$. If $r\le c_1 aR$ in the tube, its increment vanishes on guard success at $L=c_2 R$ whenever $s\le L^2$: take $c_1,c_2>0$ small enough that all the changed normals lie where the cutoff is one. For $R$ sufficiently large this scale is admissible for small $a$. On the complement use the fourth moment bound and the guard failure probability, or the enclosure bound when $s>L^2$. The second moment in this region thus has the additional factor $Ce^{-cR^{D+2}}$ after decreasing the constant in the depth exponential. Integrate the second moments using (8)–(9). Outside this region
$$
 a^{D+4}\int_{c_1 aR}^{C} (r+a)^{-4p} r^{D-1}\,dr
 \le C' a^{2D+4q_p} R^{D-4p}.
$$
Inside it the exponential improvement beats every power. Contributions away from the local graph are $O(a^{D+4})$, negligible after normalization. This proves (17); bounded $R$ are absorbed in the constant.

Since the right side of (17) tends to zero, the centered variables $F_{p,R}-\mathbb E F_{p,R}$ are Cauchy in $L^2$ by comparison at two fixed radii with the same finite-$a$ input and then passing to the limit. The centered normalized singular coordinates converge in $L^2$ under the coupling to
$$
 X_p=\lim_{R\to\infty}(F_{p,R}-\mathbb E F_{p,R}).
 \tag{18}
$$
The proof applies to any smooth cutoff with the stated properties, and comparison to the same full statistic shows that the limit is independent of the choice.

For universality, write $B=B_0$ and $\ell=(\sqrt{\det B}/g(0))^{1/(D+2)}$. Set $u=\ell B^{-1/2}u'$, $z=\ell^2 z'$. This converts the limiting process to one of intensity one on $z'\ge |u'|^2/2$. The intercept is multiplied by $\ell^2$, the projected area by $\ell^D/\sqrt{\det B}$, and the slope undergoes a fixed invertible linear transformation. By cutoff independence, the joint limit is the standard-paraboloid vector times the positive coordinate factors
$$
 \ell^{D+2q_p}/\sqrt{\det B}.
 \tag{19}
$$

**Independence from the Gaussian block.** For fixed $R$ take the local versions of $F_{p,a,R}$, measurable in the physical box about zero of mean count $O_R(1)$. In (8) compare a characteristic function of a linear combination $Z$ in §5 with that of any real combination of these local variables. The second increment is uniformly bounded and is zero outside this box. The first has absolute expectation at most $C_t\epsilon_n$ by (7) and (14). Hence the covariance of the characteristic functions tends to zero. Letting $R\to\infty$ using (17) proves independence in the joint distributional limit. The same calculation for the unexponentiated variables works because a fixed-box statistic is uniformly bounded for fixed $R$; (17) and Cauchy–Schwarz remove the cutoff. Thus the limiting cross covariances vanish as well.

## 7. Positivity and non-Gaussianity of the singular limit

We work on the standard paraboloid of §6. A two-copy local perturbation both proves positive definiteness of the singular covariance and gives the non-Gaussian tail comparison in most dimensions. Fix a unit vector $e\in\mathbb R^D$ and $L\ge1$. Use parabolically translated coordinates
$$
 u=L(e+U),\qquad z=L^2(1/2+e\cdot U+Z).
$$
The domain is $Z\ge |U|^2/2$, the pin lies at $(-e,1/2)$, and the intensity in $(U,Z)$ is $L^{D+2}$. Choose a small fixed $b_0\in(0,1/8)$ and a regular horizontal simplex of inradius $\rho$ centered at $U=0$ in $Z=b_0$, with $\rho$ small enough that all vertices are strictly in the domain. Introduce a potential apex at $(0,b_0-H)$ for sufficiently small fixed $H>0$. Take disjoint small boxes about the vertices and the apex. Couple two processes to agree everywhere except inside the apex box where each process has an independent fresh Poisson input.

Require one point per wall box, no other shared points in $Z\le 2b_0$, no apex in the first process and exactly one in the second. The event has probability at least $\exp(-C L^{D+2})$ by the bounded positive box volumes and bounded volume of the cap in $(U,Z)$ coordinates. All outside points including the pin are on the far side, and the crossing argument of §4 applies with depth separation $b_0$, so just the wall is replaced. The changing facets have slopes bounded by $C L$ in the original scaled coordinates. For any cutoff radius sufficiently large compared with $L$, their weights are all one and the difference of the centered sums is exactly the local difference. This equality passes to the coupled $L^2$ limits on the event by (18).

For the ideal wall its original intercept is $L^2(b_0-1/2)$. A new plane $Z=b_0-H+w_i\cdot U$, $w_i=(H/\rho)u_i$, has original intercept $L^2(b_0-H-1/2-w_i\cdot e)$. Thus after division by the wall area in $U$ and by $L^{D+2q_p}$ the ideal change is
$$
 \frac1d\sum_i(1/2-b_0+H+w_i\cdot e)^{q_p}
            -(1/2-b_0)^{q_p}.
$$
It is strictly positive for sufficiently small $H$, because $\sum_i w_i=0$ and the derivative at zero is $q_p(1/2-b_0)^{q_p-1}>0$. For any finite list of singular exponents choose $H$ and then the boxes so all changes lie between positive constant multiples of $L^{D+2q_p}$ uniformly. If a nonzero linear combination of the centered limit coordinates vanished almost surely, its coupled difference would also vanish. But for large $L$ the term of highest $q_p$ with nonzero coefficient dominates on this event, a contradiction. This proves positive definiteness.

If $2(D+2q_p)>D+2$, Gaussian marginals in the coupling would imply that the probability of a difference at least $cL^{D+2q_p}$ is bounded by $4\exp(-c'L^{2(D+2q_p)})$, by a union bound without any independence assumption. This contradicts the event just constructed. It applies to every singular exponent for $D\ge2$ and to $q_p>1/4$ for $D=1$.

**Remaining planar exponents.** By (19) it suffices to work with the unit disk centered at $(1,0)$ and any constant positive density. Let $q=q_p\in(0,1/4]$, and write $k(\theta)=1-\cos\theta$ for disk support in normals $(-\cos\theta,\sin\theta)$, $-\pi\le\theta\le\pi$. For any full-dimensional inscribed polygon containing zero let $h$ be its support and $\delta=k-h$. We claim
$$
 A_p(K)-A_p(P)\ge 2q^2\int k^{q-1}\delta\,d\theta\ge0,
 \qquad A_p(K)=\int k^q\,d\theta .
 \tag{20}
$$
Indeed its curvature measure $h''+h$ in angle is the sum of edge lengths at their normals, by differentiating the active-vertex pieces and using the jumps of $h'$. Integration by parts gives
$$
 A_p(P)=\int(h^{1+q}-q h^{q-1}(h')^2)\,d\theta .
$$
Set the energy to zero on intervals of zero support. A nontrivial vertex piece vanishes linearly at a zero, so $h^q$ is absolutely continuous and this identity holds; the disk formula follows identically. The map $(s,t)\mapsto s^{q-1}t^2$ is convex on $s>0$ by its Hessian, and the tangent inequality extends to $(0,0)$ with value zero. With $k^{1+q}-h^{1+q}\ge k^q\delta$ this gives
$$
 \begin{aligned}
 A_p(K)-A_p(P)
 &\ge \int \big[k^q\delta
       +q((1-q)k^{q-2}(k')^2\delta-2k^{q-1}k'\delta')\big]\,d\theta\\
 &=\int \big[(1-q-q^2)k^q+2q^2 k^{q-1}\big]\delta\,d\theta .
 \end{aligned}
$$
Use $(k')^2=2k-k^2,\ k''=1-k$ and integration by parts; $k^{q-1}k'\delta=O(|\theta|^{1+2q})$ vanishes at zero since $\delta\le k$. This proves (20). Nonnegativity of the deficit is automatic for deficient samples.

For the Poisson process at real parameter $t\to\infty$ the expected $A_p$ tends to the disk value. Couple by increasing $t$: the sample becomes dense, so supports converge uniformly. The curvature measures converge against smooth tests by the distributional formula and against continuous tests by bounded total mass $\int h\,d\theta\le\int k\,d\theta$; this proves the asserted convergence also in expectation. Differentiating the finite Poisson series gives
$$
 \left|\frac{d}{dt}\mathbb E A_p(P_t)\right|
 \le\int_K\mathbb E|D_x A_p(P_t)|g(x)\,dx
 \le C a_t^{D+4}\left(1+\int_0^1(r+a_t)^{-2p}\,dr\right)
 \le C t^{-1-(1+2q)/3}
$$
by (7), with $D=1$, $a_t=t^{-1/3}$ and $2p>1$. Integrating from $n$ to infinity yields an expected deficit $O(a^{1+2q})$. Hence the centered normalized coordinate is uniformly bounded **above** by (20) and (1). Its positive-variance limit cannot be Gaussian. This completes all singular cases.

## 8. Fixed-size transfer in second moment

Take an infinite iid sequence with density $g$, independent of $N\sim\operatorname{Poisson}(n)$. Compare the pinned hulls of the first $N$ and the first $n$ points. Fix a coordinate and let
$$
 J_n=\int_K b_p(x)e^{-cU_x} g(x)\,dx ,
 \qquad \text{with }c>0\text{ sufficiently small}.
$$
Conditional on $N$ between $n/2$ and $2n$, telescope over $k=|N-n|$ insertions in order of increasing sample size. Each squared increment has expectation $O(s_p^2/n)$ by the binomial version of (7) and (9). For two distinct increments, condition on the two inserted locations. For the earlier one the later location is irrelevant, and for the later one the earlier location is just one deterministic extra point. The conditional second-moment bounds (7), followed by Cauchy–Schwarz and independence of the two locations, bound the expected absolute product by $C J_n^2$. Thus
$$
 \mathbb E|A_p(P_N)-A_p(P_n)|^2
 \le C\left(s_p^2/\sqrt n+n J_n^2\right)+O(e^{-c'n}),
$$
where the notation here refers to the two iid prefixes. We used $\mathbb E k\le\sqrt n,\ \mathbb E k^2=n$ and the exponential Poisson tail with polynomial global growth off the indicated interval.

Finally,
$$
 J_n\le C a^{D+4}\left(1+\int_0^1 (r+a)^{-2\gamma_p}r^{D-1}\,dr\right).
$$
If $2\gamma_p<D$, the ratio $\sqrt n J_n/s_p$ is $O(a)$, since $s_p\ge a^{D/2+2}$. Equality costs at most an extra logarithm. For $2\gamma_p>D$ the coordinate is singular and the ratio is $O(a^{(D+2)/2})$ by (1). It tends to zero in all cases. The two normalized vectors, with their respective centers subtracted, therefore differ by $o(1)$ in $L^2$. This transfers all covariance and distributional conclusions, completing the proof.

## Scope

The non-Gaussian representation uses the deterministic pin and positive sampling density at the origin. It is not a theorem for a random origin, uniform sampling on the boundary, arbitrary nonsmooth containers, or the unpinned version of the functional. Earlier ball and diagonal variance results are precedents, not claimed as new. The [planar tangent-disk argument](LP-TANGENT.md) has a stronger uncentered limit in its stated range; that special case should not be counted twice. Targeted searches did not locate a prior version of the full phase diagram, but this is not a priority certificate.
