# The rank transition and all fluctuation scales of Poisson $L^p$ surface areas

Research manuscript. This concerns origin-based surface areas, not ordinary intrinsic volumes or the mixed volume–face law. It has received an independent mathematical read.

## 1. Question, model and results

[Schulte and Trapp, EJP 29 (2024), no. 72, Theorems 4.1 and 4.5](https://doi.org/10.1214/24-EJP1129) prove a variance lower bound and quantitative Gaussian approximation for two distinct $L^p$ surface areas of a Poisson hull in a Euclidean ball. Their [published Remark 4.4, p. 26](https://tore.tuhh.de/dspace-cris-server/api/core/bitstreams/8b5ae0f8-fdd4-4333-8ef5-cad70d91fa14/content#page=26) notes that their method already covers combinations of more than two with nonzero coefficient sum, but flags the zero-sum case as a difficulty. Their [Remark 4.6, p. 28](https://tore.tuhh.de/dspace-cris-server/api/core/bitstreams/8b5ae0f8-fdd4-4333-8ef5-cad70d91fa14/content#page=28) proposes replacing the ball by a smooth positively curved body. Use the published version: the [preprint](https://arxiv.org/pdf/2212.11896#page=30) has different numbering and lacks the first remark.

Let $K\subset\mathbb R^d$, $d\ge2$, be a fixed convex body with $C^2$ boundary, everywhere positive Gauss curvature and **the origin in its interior**. Take a Poisson process $\eta_n$ on $K$ with intensity $\lambda_n(dx)=n g_n(x)\,dx$, where $0<c_*\le g_n\le C_*<\infty$ almost everywhere. Write $P_n=\operatorname{conv}(\eta_n\cup\{0\})$. For a continuous function $f$ on $[0,\max_K|x|]$, put
$$
 L_f=\sum_{F\ \mathrm{facet\ of}\ P_n}|F|_{d-1} f(h_F),\qquad
 h_F=\operatorname{dist}(0,\operatorname{aff}F).
$$
Set $L_f=0$ for a deficient hull. We use the supporting-plane convention as in [Hoehner, Li, Roysdon and Thäle, §1](https://doi.org/10.1002/mana.202200495). Write $A_p=L_{t^{1-p}}$, $0\le p\le1$, with $t^0=1$ even at zero. Thus $A_0=d|P_n|$ and $A_1$ is surface area. Adjoining zero has exponentially small effect here: place finitely many disjoint balls inside $K$ whose arbitrary representatives strictly enclose zero.

Fix $m\ge1$ distinct parameters $p_1,\ldots,p_m\in[0,1]$. Let
$$
 D=d-1,\quad a=n^{-1/(d+1)},\quad M=a^{-D},\quad
 \mathbf A=(A_{p_1},\ldots,A_{p_m}).
$$
All constants below may depend on the fixed body, parameters and density bounds. Variance comparisons are for sufficiently large $n$.

**Theorem.**

1. If $K$ is not an origin-centered ball, then
$$
 c a^{D+4} I_m\preceq\operatorname{Cov}\mathbf A
 \preceq C a^{D+4} I_m .
 \tag{1}
$$
This includes balls with a different center, provided the origin is interior.

2. In the origin-centered unit ball, for any coefficients $\alpha_i$ define
$$
 t_j=\sum_i\alpha_i(-1)^j\binom{1-p_i}{j},
 \qquad e_j=\max(1,j),\qquad 0\le j<m .
$$
Then, uniformly even for coefficients depending on $n$,
$$
 \operatorname{Var}\Big(\sum_i\alpha_i A_{p_i}\Big)
 \asymp\sum_{j=0}^{m-1}t_j^2\, a^{D+4e_j}.
 \tag{2}
$$
An origin-centered ball of radius $R$ reduces to this by dividing coordinates by $R$ and multiplying the coefficients by $R^{d-p_i}$, with $R^d$ absorbed in the density. Thus for $m>2$ the extension of the usual two-coordinate lower bound to **all** nonzero combinations is false. For fixed coefficients on the unit ball, the first scale is lost exactly when $\sum\alpha_i=\sum\alpha_i p_i=0$. For a ball of radius $R$, use the rescaled coefficients $\alpha_i R^{d-p_i}$ in these two sums. For coefficients depending on $n$, use the uniform comparison (2). For a fixed canceled direction the next nonvanishing Taylor coefficient gives the exact order. In particular the ordered covariance eigenvalues have scales $a^{D+4e_j}$ in decreasing order, by the fixed invertible Taylor transform and the min-max characterization.

3. If $g_n=g$ is continuous on $K$, the covariance in (1) divided by $a^{D+4}$ converges to a positive definite matrix. In (2), the corresponding matrix in the original coordinates at this common scale converges with rank $\min(m,2)$. In the Taylor basis with its separate normalizations the limit is positive definite; an integral is given in (9). No convergence of the densities is required for the estimates in equations (1)–(3); continuity is assumed for the covariance limit.

4. In both geometries one has the matching-covariance approximation
$$
 d_{\rm convex}\big(\mathbf A-\mathbb E\mathbf A,
       N(0,\operatorname{Cov}\mathbf A)\big)
 \le C\,M^{-1/2}
 =C\,n^{-(d-1)/(2(d+1))},
 \tag{3}
$$
where distance is the supremum of probability differences over Borel convex sets. In (2) the approximating Gaussian is still nonsingular for large finite $n$. Replacing it in (3) by a Gaussian collapsed onto the leading subspace would be a different assertion.

The origin assumption matters if one keeps adjoining the origin: §7 gives an exterior-origin disk for which even scalar area fails the matching-Gaussian assertion. We do not classify the case $0\in\partial K$.

## 2. Choice of coordinates

Write $f_i(t)=t^{1-p_i}$. In the nonball case take the list of these functions with all exponents $e=1$. In the unit ball choose $b_0,\ldots,b_{m-1}$ in their span such that
$$
 b_j(1-q)=q^j+O(q^m),\qquad q\to0.
$$
They exist because the coefficient matrix $\big((-1)^j\binom{1-p_i}{j}\big)_{j,i}$ is invertible: it is polynomial evaluation on distinct nodes with nonzero successive leading coefficients. Then $\sum_i\alpha_i f_i=\sum_j t_j b_j$. Use $b_j$ with exponent $e_j$ in (2). If $m=1$ this retains the single original function.

For each function $f$ of the chosen list form $Y_f=a^{-D-2e}L_f$. Denote the resulting vector by $Y$ and put
$$
 Z=M^{-1/2}(Y-\mathbb E Y),\qquad \Sigma_n=\operatorname{Cov} Z .
$$
The claims about variance reduce to
$$
 cI_m\preceq\Sigma_n\preceq CI_m. \tag{4}
$$
Indeed each coordinate of $Z$ is centered and divided by $a^{D/2+2e}$. The transformation from the original vector is invertible, so convex-set distance to the matching Gaussian is unchanged.

## 3. Insertion geometry and cancellation

Fix $y\in\partial K$, outward unit normal $\nu$, support $h=y\cdot\nu>0$ and tangent vector $\tau=y-h\nu$. Identify the tangent space with $\mathbb R^D$ and use
$$
 x=y+a u-a^2 z\nu.
$$
Here $n\,dx=du\,dz$. The chart domain satisfies $z\ge c|u|^2$ uniformly. In a common neighborhood in physical space its lower boundary is bounded above by $C|u|^2$ in scaled coordinates. These estimates follow from the uniform positive second fundamental form, compactness and strict convexity away from the contact. In every fixed bounded box the chart domain converges in measure to
$$
 \mathcal D_y=\{z\ge\tfrac12 B_y[u,u]\},
$$
where $B_y$ is the second fundamental form in these graph coordinates. Use measurable local orthonormal frames.

Insert $x_s=(0,s)$ in the chart. For $R\ge\max(1,\sqrt s)$ with $aR$ sufficiently small, demand points in $d$ boxes with horizontal centers the vertices of a regular simplex of circumradius $R$ centered at zero, horizontal radii $\delta R$ and vertical range $[A R^2,(A+1)R^2]$. Add a box centered horizontally at zero at heights $[(A+2)R^2,(A+3)R^2]$ of the same radius. For small fixed $\delta$, large fixed $A$ and then small $aR$, these disjoint boxes lie in the domain. Failure has probability at most $C\exp(-cR^{d+1})$. On success we have a full-dimensional local hull almost surely.

Any closed halfspace containing $x_s$ with no guard point strictly inside must be
$$
 z\le b+w\cdot u,\qquad s\le b\le CR^2,\quad |w|\le CR.
$$
Indeed all guards are deeper than $s$ and their horizontal hull contains a ball of radius $cR$ about zero. The vertical coefficient of the superlevel inequality is therefore negative. Normalize it to $-1$ and evaluate on a guard maximizing $w\cdot u$. By the lower quadratic bound this halfspace meets the domain only in
$Q_{C_0R}=\{|u|\le C_0R,\ 0\le z\le(C_0R)^2\}$. The constant also includes the boxes. The origin is outside the box once $aR$ is small enough. All removed facets are visible old facets, all new facets contain the insertion, and both have their empty exterior halfspaces among those just considered. This applies both globally and to the restricted sample. Thus the changed facets agree and are determined by this box. The assertion holds with one more arbitrary point present, off the measure-zero degeneracies.

For such a facet let $T$ denote its horizontal projection in the scaled chart. Its physical facet contribution divided by $a^D|T|_D$ is exactly
$$
 \sqrt{1+a^2|w|^2}\,
 f\left(\frac{h+a\tau\cdot w-a^2 b}{\sqrt{1+a^2|w|^2}}\right).
 \tag{5}
$$
Indeed the physical outward normal is $(\nu+a w)/\sqrt{1+a^2|w|^2}$. In the signed sum over changed facets, new minus old, denoted by $\Delta\sum$, we have
$$
 \Delta\sum |T|_D=0,\qquad \Delta\sum |T|_D w=0 .
$$
These identities are respectively the normal and tangential parts of cancellation of the area-weighted outward normals on each closed polytope, by the divergence theorem. This is why terms of both orders zero and one in (5) may be discarded **before** bounding an insertion.

For $e=1$, Taylor expansion of (5) gives its quadratic coefficient
$$
 J_f(y;b,w)= - f'(h)b
 +\tfrac12(f(h)-h f'(h))|w|^2
 +\tfrac12 f''(h)(\tau\cdot w)^2 .
 \tag{6}
$$
The error after subtracting the constant, linear and quadratic terms is $O(a^3 R^3)$ since support stays away from zero and $aR$ is small. For the higher ball modes $j\ge2$, use $h=1,\tau=0$ and
$$
 1-\frac{1-a^2 b}{\sqrt{1+a^2|w|^2}}
 =a^2(b+|w|^2/2)+O(a^4R^4).
$$
After dividing (5) by $a^{2j}$ the result is
$$
 J_{b_j}(y;b,w)=(b+|w|^2/2)^j
 \quad\text{up to }O(a^2R^{2j+2}).
 \tag{7}
$$
In particular the insertion $I_x=D_xY=Y(\eta_n+\delta_x)-Y(\eta_n)$ is bounded on guard success by a fixed polynomial in $R$ and the number of points in the box, and for a fixed local sample it approaches $\Delta\sum |T|_D J$ as $a\to0$. For the bound, each $|T|_D\le CR^D$ and there are at most a polynomial number of facets.

## 4. Localization estimates and covariance limit

Put $s_x=\operatorname{dist}(x,\partial K)/a^2$, $U_x=s_x^{(d+1)/2}$. For any fixed $k\ge1$,
$$
 \mathbb P(I_x\ne0)+\mathbb E|I_x|^k\le C_k e^{-c_k U_x}.
 \tag{8}
$$
The same holds with an additional deterministic sample point present, for almost every pair. Here and below statements about $x$ use Lebesgue almost every $x$.

Indeed there is a fixed tubular neighborhood of $\partial K$ with normal coordinates $x=y-a^2 s_x\nu$. For large $s=s_x$ in this neighborhood a simplex surrounding $x_s$ is obtained by taking boxes around $d+1$ points enclosing $(0,1)$ strictly in the region $z>C|u|^2$, then scaling by $(\sqrt s,s)$. The boxes fit by reducing the thickness of the neighborhood. Their failure probability is $O(e^{-cU_x})$ and an enclosed insertion has no effect. Farther inside $K$ use boxes in a fixed ball around $x$, with failure probability $O(e^{-cn})$. For moments in the tube try guard scales $R$ dyadically increasing from $\max(1,\sqrt s)$ to a sufficiently small constant times $1/a$; reduce the tube so the first scale is available. On each success the polynomial bound of §3 has any fixed moment at most polynomial in $R$ since the local mean is $O(R^{d+1})$. At the first scale use Cauchy–Schwarz with the enclosure failure and at subsequent scales with the preceding guard failure. The last scale is comparable to $1/a$; even if all guards fail the global bound is polynomial in $1/a$ and the total count, and its contribution by Cauchy–Schwarz is exponentially small in $n$. This proves (8), unaffected by adding one point. The same proof in $\mathcal D_y$ with intensity between the same positive constants uses no upper cutoff and holds for the limiting signed sum in §3, defined on the first successful scale. Enlarging that box cannot change the increment, by the halfspace argument.

For $v\in[0,1]$ form copies $\eta_n^1,\eta_n^2$ from a common Poisson process of intensity $v\lambda_n$ and independent private ones of intensity $(1-v)\lambda_n$. Then
$$
 \Sigma_n=M^{-1}\int_K\int_0^1
     \mathbb E[I_x^1\otimes I_x^2]\,dv\,\lambda_n(dx).
$$
Differentiate the expected outer product of $Y$ on the two processes in the shared fraction: differentiating the shared input inserts into both; the two private derivatives subtract the individual changes, leaving just the product of increments. The finite Poisson series permits differentiation by polynomial growth; endpoints give the second moment and the product of means. In particular the matrix integrand is positive semidefinite by conditioning on the shared process. By (8) and $na^2=M$ the upper bound in (4) follows.

When $g_n=g$ is continuous, for any fixed $y,s,v$ the local shared and private processes converge by direct coupling in each fixed box to their counterparts on $\mathcal D_y$ with total marginal density $g(y)$. The intensity densities converge in $L^1$ on that box, so one can couple by using the pointwise minimum and adding the two remainders. Guard failure tends to zero as the box grows. Equations (5)–(8), including the fourth moment bound for uniform integrability, give convergence of the expected product. Denote by $I_{y,s}^{i,\infty}$ the signed sum of the vector $J$ with weights $|T|_D$ on the limiting coupled processes. The tube Jacobian is $a^2(1+O(a^2s))$; (8) dominates the tails and makes the deep interior negligible. Thus
$$
 \lim_n\Sigma_n=\int_{\partial K}g(y)
 \int_0^\infty\int_0^1
 \mathbb E[I_{y,s}^{1,\infty}\otimes I_{y,s}^{2,\infty}]
 \,dv\,ds\,dS(y).
 \tag{9}
$$

## 5. Simultaneous positivity

In a chart take a small regular $D$-simplex of inradius $r$ centered horizontally at zero in the plane $z=2$. Insert at $(0,2-H)$ with $0<H<\epsilon$. Insist on one Poisson point around each simplex vertex and no others in the cap $z\le4$. The wall boxes can be very small and still lie strictly inside the domain for all large $n$ by the quadratic bounds. This event has probability bounded below, as the cap has bounded scaled volume and the density is bounded above and below. The deterministic origin is outside the cap. In the ideal unperturbed picture the insertion replaces just the wall with the facets of the pyramid on it: each such plane has intercept $2-H$ and slope of magnitude $H/r$. All outside points lie strictly on the inner side of all these planes for $\epsilon$ small, since $|u|\le C\sqrt z$ and $z>4$. Equivalently, the segment from the insertion to every outside point crosses the relative interior of the wall: its horizontal displacement there is at most $H C\sqrt z/(z-2+H)$. Convexity of the wall extends this to the hull of the outside points, and mixing in old wall points preserves the crossing. Thus no other visible facet is involved. Both properties persist for sufficiently small perturbations of the wall and insertion depth about each fixed $H>0$, since at the old wall plane the displacement bound is uniform with a strict margin; an affine perturbation of size $\delta(1+|u|)$ is $O(\delta z)$ for $z>4$.

Divide the ideal limiting insertion vector by the horizontal area of the wall. Let $u_\ell$ be the unit outward facet normals of the horizontal simplex. The new projected facets have equal areas and slopes $(H/r)u_\ell$, with $\frac1d\sum_\ell u_\ell u_\ell^T=I_D/D$ by regularity. The response for an ordinary $e=1$ function, from (6), is
$$
 f'(h)H+\frac{H^2}{2r^2}
 \left[f(h)-h f'(h)+\frac{|\tau|^2}{D} f''(h)\right].
 \tag{10}
$$

For a nonball, $h(y)$ ranges over a nontrivial interval: the support function on the sphere is continuous and constant only for an origin-centered ball. If a linear combination annihilates all responses then the derivative of $f=\sum_i\alpha_i f_i$ vanishes throughout this interval by the linear term in $H$. Thus $f$ is constant there; the quadratic term forces this constant to be zero. The functions $t^{1-p_i}$ are independent on every positive interval, as follows by setting $t=e^v$ and differentiating at an interior point to get a Vandermonde system. Hence the responses span $\mathbb R^m$.

For the unit ball with $m\ge2$, write $c_r=1/(2r^2)$. Equations (6)–(7) give for the Taylor basis
$$
 c_rH^2,\qquad -H+c_rH^2,\qquad
 (2-H+c_rH^2)^j-2^j\quad(2\le j<m).
 \tag{11}
$$
These polynomials are independent by degree, using the first two to span $H,H^2$. For $m=1$ the original function gives $(1-p_1)H+p_1 c_rH^2$, which is not zero identically. This proves spanning also in the ball.

Select finitely many ideal responses spanning the space. In every unit direction some response has absolute projection at least a common $\gamma>0$. By the local expansions, continuity and sufficiently small wall boxes, each selected response yields open neighborhoods of its $y$ and $s$ where that direction has projected actual increment of magnitude at least $\gamma/2$ on the specified event, absorbing the common wall area into $\gamma$. Use local continuous frames there. This is uniform over all large $n$ and allowed densities. Consequently, writing $\theta$ for a unit direction, $\mathbb E(\theta\cdot I_x)^2\ge c>0$ on at least one of finitely many such neighborhoods.

The conclusion persists for the coupled product whenever $v$ is sufficiently close to 1. In fact on a common fixed large guard scale, the probability of either guard failing or of any private point in the localization box is at most $Ce^{-cR^{d+1}}+C(1-v)R^{d+1}$. Otherwise the two increments coincide. By (8) for fourth moments, $\mathbb E|I_x^1-I_x^2|^2$ is uniformly small on these neighborhoods by choosing $R$ large and then $1-v$ small. Use the identity
$$
 \mathbb E[(\theta\cdot I_x^1)(\theta\cdot I_x^2)]
 =\mathbb E(\theta\cdot I_x)^2
 -\tfrac12\mathbb E(\theta\cdot(I_x^1-I_x^2))^2.
$$
The covariance integrand is nonnegative in that direction everywhere else. Integration over the selected neighborhood and this fixed interval of $v$, using $na^2=M$ and the density bounds, proves the lower bound in (4).

Together with (9) this proves convergence and positive definiteness in the chosen coordinates. In the unit ball, returning to the original common scaling multiplies the centered normalized Taylor coordinates by $a^{2(e_j-1)}$ and applies a fixed invertible matrix. Precisely the first $\min(m,2)$ coordinates survive, establishing the rank assertion.

## 6. Convex-set distance

We apply [Schulte and Yukich, EJP 24 (2019), Theorem 4.5(c), p. 36](https://www.lehigh.edu/~jey0/SY2-EJP.pdf#page=36) without marks to $Z$ and its own covariance. Write $D_{x,y}^2Y=D_xY(\eta_n+\delta_y)-D_xY(\eta_n)$. By (8), its version with another point present and symmetry in $x,y$,
$$
 \mathbb P(D_{x,y}^2Y\ne0)
 \le C\exp\{-c[U_x+U_y+(|x-y|/a)^{d+1}]\}.
 \tag{12}
$$
To see the distance factor put $R=\epsilon_0 |x-y|/a$ for a fixed sufficiently small $\epsilon_0$. For $R<1$ the factor costs a constant. Outside the fixed tube the enclosure estimate suffices since $K$ has bounded diameter. In the tube, if $s_x>R^2$ the enclosure estimate again suffices; otherwise successful guards put the entire insertion computation inside a box at physical distance at most $C a R$ from $x$, excluding $y$. Choose $\epsilon_0$ to ensure this and $aR$ small. The second difference then vanishes. Combine the separate bounds by taking their geometric mean.

For every fixed $q>0$ and $\ell=1,2$, (8) and (12) imply
$$
 \int_K\mathbb P(D_xY\ne0)^q\,d\lambda_n(x)
 +\int_K\left(\int_K\mathbb P(D^2_{x,y}Y\ne0)^q
               \,d\lambda_n(y)\right)^\ell d\lambda_n(x)
 \le C_q M .
 \tag{13}
$$
Indeed in the inner integral retain $Ce^{-c_q U_x}$. The remaining integral is bounded uniformly in $x$: in the tube use $y=z-a^2s\nu_z$ and integrate over the parallel surfaces at each depth. Their area inside a ball of radius $t$ is at most $Ct^D$ uniformly, by the compact $C^2$ charts with a small tube. The distance exponential therefore gives $O(a^D)$ at each depth (split into annuli of width $a$), and $e^{-c_q U_y}$ gives a depth integral $O(a^2)$. Now $na^{D+2}=1$, and the part outside the tube is exponentially small. The final integral in $x$ uses $na^2=M$.

The first and second differences of each coordinate of $Z$ have eighth moments at most $C M^{-4}$ by (8), including the one-extra-point version. The finite-volume polynomial bounds put the coordinates in the difference-operator domain. Thus take the theorem's moment parameter $p=4$ and bound $c_{\rm SY}=C M^{-4}$ in its (4.5)–(4.6). By (13) all probability integrals in the five quantities preceding that theorem are $O(M)$. Explicitly the orders of $\Gamma_1,\ldots,\Gamma_5$ are at most
$$
 M^{-1} M^{1/2},\quad M^{-3/2}M,\quad M^{-1}M^{1/2},
 \quad M^{-5/6}M^{1/3},\quad M^{-3/4}M^{1/4},
$$
respectively. Each is $M^{-1/2}$. The covariance discrepancy term vanishes and the inverse-covariance factors are bounded by (4). This proves (3).

## 7. Why adjoining an exterior origin changes the question

Let $d=2$, $K$ the disk of radius one centered at $(2,0)$ and $g_n=1$. Put $Q=\operatorname{conv}(K\cup\{0\})$ and $T_n=|Q|-|P_n|\ge0$. We claim
$$
 \mathbb E T_n\le C n^{-2/3},\qquad
 \operatorname{Var} T_n\asymp n^{-4/3}.
 \tag{14}
$$
Thus the centered variance-one version of $T_n$ is uniformly bounded below. It cannot approach a standard Gaussian even in half-line distance. Since $A_0=2|P_n|$, a matching-Gaussian convex-set estimate tending to zero for any vector containing $A_0$ is impossible.

Write $\theta_*=\arcsin(1/2)$ and
$$
 r_\pm(\theta)=2\cos\theta\pm\sqrt{1-4\sin^2\theta},
 \qquad |\theta|\le\theta_* .
$$
On such a ray the disk occupies $[r_-,r_+]$. For a nonempty sample let $\delta_+,\delta_-$ be the gaps between the extreme sample angles and the corresponding two endpoints; for the empty sample define both gaps as $2\theta_*$. The angular range of the sample hull is the full interval between its extreme angles, by convexity and continuity of angle on the disk. Hence the part of $Q\setminus P_n$ **outside** $K$ is exactly the missing angular sectors out to radius $r_-(\theta)$, up to a null set. Because $r_-$ is bounded above and away from zero, that part has area comparable to $\delta_++\delta_-$, also on the empty event.

For small $u>0$,
$$
 \mathbb P(\delta_+>u)
 =\exp\left(-\tfrac n2\int_{\theta_*-u}^{\theta_*}
 (r_+^2-r_-^2)\,d\theta\right)
 =\exp(-\Theta(nu^{3/2})).
$$
Indeed the integrand is comparable to $\sqrt{\theta_*-\theta}$ near the endpoint. The same holds at the other endpoint. Thus each gap has second moment $O(n^{-4/3})$ and for every fixed $B>0$ the chance that $\delta_+> B n^{-2/3}$ is bounded below by a positive constant for all sufficiently large $n$.

The missed area inside $K$ is bounded above by the missed area of the ordinary sample hull. A point at boundary distance $t$ fails to be enclosed by the ordinary sample with probability at most $C e^{-cn t^{3/2}}$ by the simplex-box argument of §4, which needs no origin. Cauchy–Schwarz on two point indicators bounds the second moment of the interior missed area by
$$
 \left(\int_K C e^{-cn\operatorname{dist}(x,\partial K)^{3/2}}\,dx\right)^2
 =O(n^{-4/3}).
$$
This proves the upper bounds in (14). Choose $B$ sufficiently large that on the gap event just described $T_n\ge (C+1)n^{-2/3}$ with $C$ the upper mean constant. Its positive probability gives the matching variance lower bound, proving (14). The example concerns the **adjoined-origin model only**, not a translation-invariant assertion for the ordinary volume of the unaugmented hull.

## Scope and credit

The two-parameter Euclidean-ball estimate is prior work of Schulte and Trapp, including the comparison against varying covariance. The new proposed parts are the exact rank transition, the higher canceled scales, the general positive-curvature interior-origin law with the full-family comparison, and the exterior-origin obstruction. General normal approximation is imported from Schulte and Yukich, not claimed as new. The guarded tangent charts and shared-Poisson covariance method are shared with the companion intrinsic-volume project and the latter method also occurs in Kiwi R285. This proof includes its own localization and rank arguments. It does not establish joint limits for boundary sampling, fixed sample size, or a body with the origin on its boundary. A targeted source search is not a priority certificate.

A targeted primary-source search found no matching full hierarchy or nonball covariance result. This does not certify priority, and the results are restricted to the stated Poisson model. See the [intrinsic-volume companion](GRYGIEREK.md) for a different covariance question.
