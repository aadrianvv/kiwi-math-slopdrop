# Products of cross-polytopes: strict local maximality and isolation of stationary bodies

Research note, 16 December 2026. Includes the one-block moving-facet calculation and its extension to block tilts. Not a global sharp slicing proof and not a statement about all Hanner polytopes.

Write $F(K)=\det\operatorname{Cov}(\mathrm{unif}\ K)/|K|^2$, on origin-symmetric convex bodies in $\mathbb R^n$. Let $C_d=\sqrt{\alpha_d}\{x:\sum|x_i|\le1\}$, $\alpha_d=(d+1)(d+2)/2$, and
\[
 R=\prod_{i=1}^m C_{d_i},\qquad \sum d_i=n.
\]
Thus $R$ has covariance $I$. Then, up to linear equivalence:

* $R$ is a strict local maximum of $F$ among all origin-symmetric convex bodies.
* $R$ is isolated even among the bodies satisfying the first-order Wulff inequalities for this problem. In particular no sequence of inequivalent symmetric local maxima can approach $R$, even with shrinking maximizing neighborhoods.

The second conclusion rules out the missing-middle-third fiber exception of [the prism-limit note](slicing-prism-limit.md) when the base is any finite Cartesian product of crosses. The extra interval is just another one-dimensional block. There is no assertion for arbitrary bases. Translations can as usual be allowed with centered covariance. Dimension one is immediate; below $n\ge2$. This extends the pure cross local argument but is not an answer to the global conjecture. Prior structural results include Kipp, https://arxiv.org/pdf/2407.01353 and https://doi.org/10.1007/s00454-026-00829-7.

## 1. Wulff inequalities and convex tests on faces

For a symmetric body $K$ write $q_K(x)=x^\top\operatorname{Cov}(K)^{-1}x-(n+2)$. The inequalities meant here are
\[
 \int_{\partial K} q_K(x) w(\nu_K(x))g(x)\,dS(x)\ge0 \tag{1}
\]
for all continuous $w\ge0$ on the unit sphere and all continuous convex $g$ on $\mathbb R^n$. They are necessary at local maxima by §1 of slicing-prism-limit.md: replace support inequalities $u\cdot x\le h_K(u)$ by $u\cdot x+t[w(u)g(x)+w(-u)g(-x)]\le h_K(u)$ for small $t\ge0$ and differentiate along a.e. ray. The radial derivative of $\log F$ is $-2/|K|$ times (1). The same calculation works without isotropy using $q_K$. Tests with affine $g$ give equality, also for signed continuous $w$. The condition is preserved by invertible linear maps since $q_{AK}(Ax)=q_K(x)$, normals transform by normalized inverse transpose, and the surface Jacobian is a positive continuous function of the old normal.

Each facet of $R$ is a simplex facet of one block times the full remaining blocks. On it $q_R$ is a sum of centered functions on the factors:
\[
 \alpha_d\sum y_i^2-(d+2)\quad\text{on a simplex block,}\qquad
 |x|^2-d\quad\text{on a full cross block}.
\]
Here $y$ has uniform probability on $\Delta_{d-1}=\{y_i\ge0,\sum y_i=1\}$. Each function has zero affine tests and nonnegative integral against all convex functions, strictly positive unless affine. For the simplex the identity for smooth $g$ is
\[
 \int_{\Delta_{d-1}}(\alpha_d\sum y_i^2-d-2)g
 =\frac{d+2}{4}\sum_{i<j}\int y_i^2y_j^2(\partial_i-\partial_j)^2g .
\]
This follows by twice integrating by parts on the indicated lines. The weights and first derivatives vanish at the endpoints. For finite integrable convex functions on the relative interior first contract towards the barycenter by factor $r<1$ and mollify on a neighborhood; then let $r\uparrow1$. Convergence in $L^1$ follows by convexity and an affine lower bound. For strictness, a zero integral forces all the nonnegative directional Hessian measures to vanish in every compact interior patch by the displayed identity, since the weights there have positive lower bounds, and smooth approximations converge locally in distributions. Thus $g$ is affine. The singleton case is immediate. For the full cross, integrate by cones from zero. Its boundary cone probability has the simplex nonnegative covariance just proved, so the radial argument of (3) in [the prism-limit note](slicing-prism-limit.md) gives strict covariance against $|x|^2-d$. Explicitly, for an independent $T$ with density $dt^{d-1}$ in the sense $d\cdot t^{d-1}dt$ and boundary cone point $X$, the integral against $|x|^2-d$ is at least $E[((d+2)T^2-d)g(TX)]$. This is nonnegative by monotonicity of $E_X g(tX)$, and equality forces $g$ affine by subtracting a supporting plane at the origin.

Consequently the facet integral of $q_R g$ is nonnegative, strictly so for a nonaffine convex $g$. Indeed apply these facts factor by factor and use Fubini; equality implies each restriction to one variable at a time is affine for almost all fixed remaining variables and hence all interior choices by continuity. A convex separately affine function on a product is affine: the diagonal Hessian blocks vanish distributionally and positive semidefiniteness kills all mixed entries, or mollify on interior patches. This proves (1) for $R$.

On every **proper** face of any facet, the same integral is strictly positive for every nonzero nonnegative integrable convex density on its relative interior. Each face is still a product, with simplex factors possibly restricted to $b$ active barycentric coordinates and full crosses possibly replaced by proper simplex faces. The new mean of the original simplex term is $2\alpha_d/(b+1)-(d+2)>0$ for $b<d$, while the cross term on any proper face of $b\le d$ vertices has mean $2\alpha_d/(b+1)-d\ge2$. After centering, each such term is a positive scalar multiple of the simplex expression with $b$ coordinates (zero for a point). This proves the assertion, including faces of dimension zero.

## 2. A robust moving-domain lemma

Here is the needed coercivity on perturbed facets. In fixed affine coordinates let $D$ be a bounded full-dimensional polytope in $\mathbb R^p$, given by finitely many affine inequalities $\lambda_i\ge0$, possibly including redundant ones, none vanishing identically, such that no two are tight on the same facet. Let $D_j$ be the same intersection with coefficients changed by $O(\epsilon_j)$, $\epsilon_j\to0$. Let $q$ be continuous on a neighborhood, with the full-domain strict convex covariance and the proper-face positivity from §1: on $D$ its integral against nonnegative convex functions is nonnegative and equality implies affine, and on every proper face the integral is positive for every nonzero nonnegative convex density. Integrals here include functions merely finite and integrable on relative interiors. Suppose nonnegative convex $g_j$ on $D_j$ have a zero tending to an interior point of $D$, and $g_j\le\eta_j$. Then for large $j$,
\[
 \int_{D_j} qg_j \ge c\int_{D_j} g_j - C\epsilon_j^2\eta_j \tag{2}
\]
for positive constants $c,C$. Uniformly convergent weights $q_j\to q$ can replace $q$. Only the sequential claim for the given data is needed.

**Proof.** If false, take a bad subsequence with $m_j=\int g_j>0$, $\limsup \int qg_j/m_j\le0$ and $\epsilon_j^2\eta_j/m_j\to0$. Indeed one can try $c=1/k,C=k$ and use boundedness of $q$. The domains are within $O(\epsilon_j)$ of $D$ by contracting/dilating at a fixed strictly feasible point, and are uniformly bounded. Extract a weak probability limit $\mu$ of the measures $g_j dx/m_j$ on $D_j$. In the interior this is a nonnegative convex density vanishing at the limiting interior contact point, since local $L^1$ bounds and nonnegativity imply interior sup bounds by Jensen on balls and local equicontinuity by convexity.

We show $\mu$ restricted to the relative interior of each proper positive-dimensional face $A$ has a convex density there. Choose a scale $\tau_j\downarrow0$ with $\epsilon_j=o(\tau_j)$ and $\eta_j\tau_j^2=o(m_j)$, possible by the assumption (also for $\epsilon_j=0$). Points of $D_j$ within inequalities $\lambda_{ij}\le2\tau_j$ for at least two distinct indices have total volume $O(\tau_j^2)$. To see this, approximate any such point by one of $D$ within $O(\epsilon_j)$. In a convex combination of the vertices of $D$, total weight off the common zero face is $O(\tau_j)$ by evaluating $\lambda_i+\lambda_k$; if that face is empty there are no such points. Each common face has codimension at least two, proving the volume estimate. Thus these points carry negligible probability mass.

Take a small compact patch in $\operatorname{relint}A$ with a neighborhood where all inequalities not tight on $A$ are strictly positive. For any tangent vector $v$ to $A$ set
\[
 v_j(x)=v-\sum_{i:\lambda_i|_A=0}\chi(\lambda_{ij}(x)/\tau_j)
 \frac{n_{ij}\cdot v}{|n_{ij}|^2}n_{ij},\qquad n_{ij}=\nabla\lambda_{ij},
\]
where $\chi$ is smooth, equals one on $[-1,1]$, and vanishes outside $[-2,2]$. All denominators are bounded away from zero and $n_{ij}\cdot v=O(\epsilon_j)$, so $v_j\to v$ in $C^1$. For small fixed $h$, the maps $T_\pm:x\mapsto x\pm h v_j(x)$ are injective with Jacobians tending uniformly to one; they send all $D_j$ points in the indicated neighborhood, except the negligible set above, back into $D_j$. Indeed a unique constraint of size $\le\tau_j$ is annihilated exactly in the direction, every other incident one has slack $\ge\tau_j$ and change $O(h\epsilon_j)$, and the rest have fixed slack. Integrate
$2g_j(x)\le g_j(T_+x)+g_j(T_-x)$
against any nonnegative continuous test $\phi$ supported in the neighborhood on good points, divide by $m_j$, and change variables. Nonnegativity permits enlarging each image integral to the whole domain. The inverses differ uniformly from translations by $o(1)$ (the maps on the ambient space are global diffeomorphisms by contraction). Thus
\[
 2\int\phi\,d\mu\le\int[\phi(x-hv)+\phi(x+hv)]\,d\mu.
\]
Multiply tests on the affine span by transverse cutoffs decreasing to the indicator of the span. Translation is tangent, so the same inequality holds for the restriction to the face on any compact interior patch and small $h$. Mollifying this restricted measure there produces nonnegative convex functions by the displayed midpoint inequalities; local $L^1$ bounds give compact convergence on smaller patches along subsequences. Hence the measure there has a convex density. For a point face its mass already is a constant density.

Integrate $q$ against the resulting decomposition of $\mu$ over relatively open faces. Every proper face with positive mass contributes strictly positively by hypothesis. The interior contributes nonnegatively, and equality would make its density affine and nonnegative with an interior zero, hence zero. Thus $\int q\,d\mu>0$, contradicting the bad subsequence. This proves (2).

## 3. Nonsingular moving-plane Hessian modulo linear equivalence

Index the facets by $(i,s)$ for signs $s\in\{\pm1\}^{d_i}$. Write $p_{i,s}=s/\sqrt{\alpha_{d_i}}$ supported on block $i$. Move the inequalities to $(p_{i,s}+\ell_{i,s})\cdot x\le1$ with $\ell_{i,-s}=-\ell_{i,s}$; denote the polytope by $P(\ell)$. Let $\epsilon=\max|\ell_{i,s}|$. After applying a linear map near the identity we can and do impose
\[
 E_s s_a\ell_{i,s}=0\qquad(1\le a\le d_i). \tag{3}
\]
Indeed take as row $(i,a)$ of the map the row vector $\sqrt{\alpha_{d_i}}\,E_s[s_a(p_{i,s}+\ell_{i,s})^\top]$. Transformation of the normals by inverse transpose gives (3).

The function $\Phi(\ell)=\log F(P(\ell))$ has a differentiable gradient at $\ell=0$, even with nonsimple vertices. Here are details of the elementary regularity used. The volume and second-moment integrals are continuously differentiable near zero by radial differentiation of a maximum of finitely many linear functions with a unique maximizer a.e. The first derivatives are sums of facet polynomial integrals with a smooth coefficient from the moving plane. Each such integral is differentiable at zero: pull its hyperplane back to a fixed plane by smooth affine coordinates, obtaining moving affine inequalities as in §2. Only constraints supporting facets of this domain contribute to first order. A change from a nonadjacent inequality, or simultaneous changes within $O(\epsilon)$ of two old boundary planes, is confined to volume $O(\epsilon^2)$ by the same common-face argument (for a nonadjacent inequality its zero face alone has codimension at least two or is empty). Away from these sets integrate in the transverse normal direction at each old boundary facet. The linear displacement is the variation of its defining affine function divided by the old gradient magnitude, with the sign for the chosen outward direction; the error is $O(\epsilon^2)$, since the changed coefficient and the displacement are both $O(\epsilon)$. Replacing the integrand by its old boundary value in that strip costs $O(\epsilon^2)$, and the omitted edge neighborhoods on the boundary have area $O(\epsilon)$ times strip thickness $O(\epsilon)$. This proves the first-order expansion, including also the smooth change of the integrand and chart Jacobian. Facets cannot coincide or disappear close to these data since each old one has a relative-interior patch with all other inequalities strict. Thus $\nabla\Phi(\ell)=\nabla\Phi(0)+H\ell+o(\epsilon)$ with the symmetric second differential $H$. Here $\nabla\Phi(0)=0$ by §1.

Use the independent coordinate sign symmetries of $R$. On the self-block component $(\ell_{i,s})_{i,a}$ write it as $s_a b_a(s)/\sqrt{\alpha_{d_i}}$. Each $b_a$ is even and (3) removes the empty Walsh coefficient and every pair coefficient containing $a$. In the component $(\ell_{i,s})_{k,l}$ for $k\ne i$, the dependence on $s$ is odd and (3) removes the singleton coefficients. Consequently:

* A self-block mode has global sign character a nonempty even subset in a single block.
* An off-block mode has global sign character an odd subset of size at least three in the source block $i$, together with the singleton $(k,l)$ in the target block.

Indeed a coordinate flip acts by simultaneously relabeling $s$ and flipping the corresponding component of the normal. Distinct characters are orthogonal under $H$ by invariance, so the only possible coupling is among the different entries of a self-block mode within the same character. In particular opposite off-block tilts do not couple.

For a self-block mode the polytope is a direct product and the second differential is exactly the single-cross Hessian. For reproducibility, in dimension $d$ take $b_a(s)=b_a\chi_D(s)$, $r=|D|$, $p=\sum b_a$, $w=\sum b_a^2$, $p_D=\sum_{a\in D} b_a$, $w_D=\sum_{a\in D} b_a^2$. The uncorrected second differential of the second-moment trace minus $(d+2)$ times volume (both divided by old volume) is
\[
 (2-r)p^2+(4-3r)w+2p p_D+2w_D. \tag{4}
\]
Indeed in a sign cone use uniform simplex coordinates $y$. The bulk term $d E[((d+3)\alpha_d\sum y_a^2-(d+1)(d+2))(b\cdot y)^2]$ is $2p^2+4w$ by simplex moments. Switching the active normal across coordinate $a$ subtracts $(p-b_a)^2+3(w-b_a^2)$ when $a\in D$ and zero otherwise: the paired triangular wedge integral is $d(d-1)E_z[(\alpha_d\sum z_i^2-d-2)(b\cdot z)^2]$ on the simplex with $z_a=0$. In detail, with $y_a=t$ the excess of the flipped gauge is $(A-2t+O(\epsilon t))_+$ for signed jump $A$ at $t=0$; integrating in $t$ gives $A_+^2/4$ times the density $d-1$ at zero, pairing the two signs gives $A^2/8$, and $A^2=4(b\cdot z)^2$ in the jumping mode. Multiplication by $2d$ for the second derivative gives the stated subtraction. Multiple flips cost $O(\epsilon^3)$ since two small coordinates are needed, a set of measure $O(\epsilon^2)$, and the excess is $O(\epsilon)$. This argument for the uncentered moment trace is independent of parity.

For $r=2$ the log-determinant correction subtracts $(p+p_D)^2/2$, since the two off-diagonal derivative entries are $-(p+p_D)/2$; the first volume derivative vanishes. By (3) the result is $-2w-p^2/2$. For even $r\ge4$ all first matrix and volume derivatives vanish and (4) is $\le [6-3r+r/(r-2)]w\le-4w$ by completing the square in $p$.

For a single off-block tilt, let $d=d_i$, $r=|D|\ge3$ odd, and $z$ be coordinate $l$ of block $k$. Keep all other blocks fixed and use the slice
\[
 \{x_i:p_{i,s}\cdot x_i\le 1+t\chi_D(s)z\text{ for every }s\}.
\]
For scalar offset $a=t z$ let $U(a)$, $m(a)$ and $S(a)$ be this cross slice’s volume, first and second uncentered moment integrals, all divided by the original cross volume. At zero these are $1,0,I$. All first derivatives vanish by signs because $r\ge3$. Denote $v=U''(0)$. Then
\[
 v=-(r-1)d(d-1),\qquad
 \operatorname{tr} S''(0)-(d+2)v=(2-r)d^2+(4-r)d+2r. \tag{5}
\]
For the first formula use the same sign-cone calculation: without switches the radial factor is $1+a\chi_D$ and gives volume curvature $d(d-1)$. Each of $r$ switching coordinates subtracts $d(d-1)$, by the same wedge with unit weight and $A^2=4a^2$. For the second formula the gauge normals are $p_{i,s}/(1+a\chi_D)=p_{i,s}(1-a\chi_D+a^2+O(a^3))$. The common second-order scaling makes zero contribution to the trace-minus-volume combination (its first derivative is zero), so (4) applies with all $b_a=-1$.

Integrate over the other blocks $W$ with their independent uniform laws. The total moment derivative is zero including mixed blocks by $m'(0)=0$. Since $E z^2=1$, the full log-Hessian on this tilt equals
\[
 (2-r)d^2+(4-r)d+2r + v E[(|W|^2-(n-d))z^2].
\]
The extra expectation is $\operatorname{Var}(|X_k|^2)/d_k>0$ by independence and coordinate permutation symmetry in block $k$. The first part is at most $-d^2+d+6=-(d-3)(d+2)\le0$ for $d\ge r\ge3$, and $v<0$. Thus every such mode is strictly negative. This proves that $H$ on (3) is negative definite, so $\Phi(\ell)\le \Phi(0)-c\epsilon^2$ and the restricted gradient has norm at least $c\epsilon$ for small normalized motions. When the normalized space is zero-dimensional these conclusions are vacuous with $\epsilon=0$.

## 4. Arbitrary bodies and isolation

Let $K\to R$ be any sequence of symmetric bodies. At one chosen relative-interior point of each facet of $R$, take a subgradient of the gauge of $K$, paired antipodally. Each is a supporting linear functional with equality at the chosen point; the resulting normals converge to the corresponding $p_{i,s}$ by uniform convergence of gauges and uniqueness of the old subgradient there. Let $P=P(\ell)$ be the outer polytope cut out by these functionals, so $K\subset P$. Apply the map from (3) to both bodies, retaining their names. The maps tend to the identity. On each facet of $P$ the function
\[
 g(x)=\|x\|_K-1
\]
is nonnegative, convex and has a zero tending to the chosen interior contact of the corresponding facet of $R$ (rescale the original contact radially and transform it). Let $\eta=\sup_{\partial P}g\to0$ and $\pi_P$ denote normalized cone measure, $D=E_{\pi_P}g$. This measure has constant density bounded above and below uniformly on each facet. Use the smooth affine charts from §3 and the lemma (2) on each facet, noting that every ridge of a polytope meets exactly two facets and all further incident constraints meet in codimension at least two **within the facet**. The weights $q_P$ tend uniformly in these charts to the reference ones. We obtain
\[
 E_{\pi_P}q_P g\ge cD-C\epsilon^2\eta . \tag{6}
\]

Radial integration with relative radius $(1+g)^{-1}$ gives
\[
 \log F(K)-\log F(P)=-n E_{\pi_P}q_P g+O(\eta D).
\]
Indeed relative volume is $E(1+g)^{-n}$ and the second moment divided by $|P|$ is $[n/(n+2)]E[xx^\top(1+g)^{-n-2}]$, with uniform Taylor bounds since $g^2\le\eta g$ and $\operatorname{Cov}(P)$ stays nonsingular. Together with §3 and (6) this gives the quantitative local estimate
\[
 \log F(K)\le \log F(R)-c_1\epsilon^2-c_2 D
\]
for all sufficiently close $K$; if desired argue by contradiction along sequences. Equality implies $D=\epsilon=0$, hence $K=P=R$ in this normalization.

For isolation, assume further that $K$ satisfies (1). On $\partial K$ apply (1) with $g_0=\|\cdot\|_P-1$ and $w(\nu)=h_K(\nu)$; this is the same first-order test as moving the gauge from $K$ toward $P$. In the radial chart from $\partial P$, the endpoint is $x/(1+g(x))$, there $g_0=-g/(1+g)$, and $h_K(\nu)dS$ transforms as $n|P|(1+g)^{-n}d\pi_P$. Consequently
\[
 E_{\pi_P}\left[q_K(x/(1+g))\,g(1+g)^{-n-1}\right]\le0 .
\]
Here $\operatorname{Cov}(K)-\operatorname{Cov}(P)=O(D)$, so $E_{\pi_P}q_Pg\le C\eta D$. By (6),
\[
 D=O(\eta\epsilon^2)=o(\epsilon^2). \tag{7}
\]
In particular if $\epsilon=0$, $D=0$ already.

We transfer the affine Wulff equalities to $P$ with error $o(\epsilon)$ when $\epsilon>0$. Choose disjoint fixed normal neighborhoods of the distinct facets of $R$ and continuous nonnegative cutoffs $w_i$ supported there, equal to one on smaller neighborhoods. On the $i$th facet of $P$ the normal is in the smaller neighborhood for large indices. At a.e. radial direction represented by a point $x$ of that facet, let $p(x)$ be the gradient of the gauge of $K$ there. It is uniformly bounded and $p(x)\cdot x=1+g(x)$; its direction is the actual unit normal of $K$ at the corresponding endpoint. Its tangential part is the facet gradient of $g$. Since the plane stays a fixed distance from zero, $p(x)$ differs from the defining $P$ normal functional by $O(g(x)+|\nabla_{\rm tan} g(x)|)$. For each fixed $a>0$ the area where $|\nabla_{\rm tan}g|>a$ on any facet is $O_a(\delta+D/\delta)$ for $0<\delta$ small: discard a $\delta$-strip near its relative boundary (uniformly $O(\delta)$ by the bounded number of planes and bounded domains), then integrate each coordinate finite-difference bound for a convex function using nonnegativity and shifts by $\pm\delta$ in an orthonormal frame. Taking $\delta=\sqrt D$ and small fixed $a$ gives exceptional area $O(\sqrt D)=o(\epsilon)$ by (7). If $D=0$ there is no exception.

Use (1) for $K$ with $w=h_K w_i$ and $g_0(x)=1$ or any coordinate linear function, also testing its negative. Transfer to the radial chart over $P$ as before. The cutoff equals the facet indicator except on area $o(\epsilon)$ by the preceding paragraph. Other factors differ in $L^1$ from $q_P(x)g_0(x)$ by $O(D)$, and are uniformly bounded. Therefore every individual facet satisfies
\[
 \int_{F_i(P)} q_P(x)g_0(x)\,dS(x)=o(\epsilon),
\]
since cone and surface densities there differ by a uniformly bounded constant factor. These are the gradient equations for $\Phi$: changing a normal by $\dot \ell_i$ has derivative contribution $-\int_{F_i(P)} q_P(x)(\dot\ell_i\cdot x)\,dS(x)/(|P|\,|p_i+\ell_i|)$. The restricted gradient thus has norm $o(\epsilon)$, contradicting the lower bound of §3 for any nearby sequence with $\epsilon>0$. This proves isolation among all bodies satisfying (1), hence in particular among symmetric local maxima, without assuming they are polytopes.
