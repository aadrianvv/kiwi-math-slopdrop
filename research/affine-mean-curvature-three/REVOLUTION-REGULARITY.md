# Regularity and the contact set for a rotational affine-area obstacle

Research draft. Proposed proof, pending independent review. Companion to [Uniqueness of the maximal inner affine-area body in every body of revolution](REVOLUTION.md), whose Theorem 1 is the input in §1.

**Theorem.** Let $K$ be a convex body in $\mathbb R^d$, $d=m+1\ge3$, which is an invertible affine image of a body of revolution. Suppose $\partial K$ is $C^2$ and has positive principal curvatures. Let $P$ maximize ordinary affine area among all convex bodies in $K$. Then $\partial P$ is $C^2$ and has positive principal curvatures everywhere. Away from the poles, it is locally $C^{2,1}$.

If $\partial K$ is real analytic, the free boundary
$$
 \partial_{\partial P}\big(\partial P\setminus\partial K\big)
$$
is, in rotational coordinates, a finite union of latitude spheres and possibly isolated poles. In particular it is a real analytic set. In this case $\partial P$ is globally $C^{2,1}$ and analytic off the free boundary.

These conclusions address the rotational class in [Sheng, Trudinger and Wang, final Remark (4)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=15). Their Theorem 1.1 gives $C^{1,1}$ for uniformly convex containers in ambient three-space, without rotational symmetry. The conclusions here do not assert regularity for arbitrary higher-dimensional containers. A contact transition can be an isolated latitude or an isolated pole; no assertion that all components have the same dimension is intended.

## 1. Input and profile variations

Pass to rotational coordinates by affine covariance. The main theorem of the companion gives the unique maximizer, rotational even among unrestricted competitors. Write $t$ for height and $K_t=R(t)B_m$, $P_t=r(t)B_m$ for the horizontal sections. The height interval of $P$ is $[a,b]$, contained in that of $K$. We use these precise conclusions of §§2–4 of [the companion](REVOLUTION.md):
* $r$ is continuous, nonnegative and concave, positive on $(a,b)$, with $r\le R$.
* On $(a,b)$ its derivative is locally absolutely continuous and $F=-r''>0$ almost everywhere.
* The rotational affine area, apart from a constant factor, is
$$
 J(r)=\int_a^b r^\alpha F^q\,dt,\qquad
 q=\frac1{d+1},\quad \alpha=\frac{d(d-2)}{d+1}.
$$
Thus $r$ maximizes this expression in particular against all feasible compactly supported perturbations of its profile. We will use only rotational perturbations.

Put
$$
 w=q r^\alpha F^{q-1},\qquad v=\alpha r^{\alpha-1}F^q
$$
initially almost everywhere in $(a,b)$. On a fixed closed interior interval $I$, $v,wF\in L^1(I)$, but we do not yet assume that $w$ itself is integrable. Put
$$
 W(s)=\int_I(t-s)_+v(t)\,dt,\qquad W''=v\ \text{in }I^\circ.
$$

**Claim.** $w-W$ agrees almost everywhere on $I^\circ$ with a concave function, affine on open subintervals where $r<R$.

Choose three disjoint, ordered, closed intervals $I_1<I_2<I_3$ in $I^\circ$. Let $\nu_i$ be the probability measures with densities proportional to $F$ on $I_i$. Write $\eta$ for the signed density of $\lambda\nu_1+(1-\lambda)\nu_3-\nu_2$, choosing $0<\lambda<1$ for zero first moment. Its integral against any convex function is nonnegative: the line through the values at the two endpoints of the middle interval majorizes that function inside and minorizes it on the two outer intervals. Since the signed density has zero mass and first moment,
$$
 h(t)=\int_I(t-s)_+\eta(s)\,ds
$$
is nonnegative, supported in the interval spanned by the three, and $h''=\eta$. For small $\epsilon>0$, the profile $r-\epsilon h$ is admissible: its curvature density $F+\epsilon\eta$ stays nonnegative as $|\eta|\le C F$, and its heightwise inclusion is immediate. The change is away from the ends where $r$ is bounded below. Differentiation under the integral, justified by these bounds and local integrability of $F^q$, gives
$$
 0\ge\int_I (w\eta-vh)\,dt = \int_I(w-W)\eta\,dt.
$$
Equality holds if the whole spanned interval is in the open free set, since both signs of the perturbation are then allowed.

Shrink the intervals to any three ordered simultaneous Lebesgue points of $F,wF$ where $0<F<\infty$. The weighted means converge to the corresponding point values of $w-W$, and the weights to the ordinary barycentric weights. This gives the concavity inequality on a full-measure set, with equality on free subintervals. These values extend to a continuous concave representative: on any compact interior interval, all secant slopes on that set are bounded above and below by fixed secants to its left and right. This proves the claim.

The representatives give a locally Lipschitz, nonnegative $w$ on $(a,b)$ since $W'$ is continuous and the representatives agree on overlaps. In fact $w>0$ everywhere. At a zero $s$ the formula
$$
 F=(q r^\alpha/w)^{1/(1-q)}
$$
would force a lower bound by a positive multiple of $|t-s|^{-1/(1-q)}$ almost everywhere nearby, impossible for the locally integrable $F$. Consequently $F$ has a strictly positive locally Lipschitz representative. Thus $r\in C^{2,1}_{\mathrm{loc}}(a,b)$ and the rotational surface has positive principal curvatures there. Moreover
$$
 w''=v-\mu,\qquad \mu\ge0,\qquad
 \operatorname{supp}\mu\subset\{r=R\} \tag{1}
$$
for a locally finite measure on the open interval. On its free part $r,w$ solve an analytic system $r''=-(q r^\alpha/w)^{1/(1-q)}$, $w''=\alpha r^{\alpha-1}(q r^\alpha/w)^{q/(1-q)}$ with $r,w>0$, so they are real analytic there.

## 2. Excluding end disks and cones

We give details at the lower end; reflection deals with the upper end. First the maximizer has no flat face of positive $(d-1)$-area. Suppose such a face exists and choose a point $p$ extreme in it, hence extreme in $P$. Choose an inward direction at $p$ so its chord reaches the interior. In the graph description in that direction, the lower graph $g$ is convex and the upper one $f$ concave over the common projection. The point $p$ lies on the lower graph over an interior projection point and is outside the closed convex hull of the upper graph. Indeed its closure is compact, misses $p$ by continuity over the interior, and extremality prevents a convex representation of $p$ by other points. Strict separation, using the upper point on the same chord for the sign, gives an affine function above $p$ and uniformly below $f$. Adding a sufficiently small positive quadratic gives a strictly convex quadratic $Q$ with the same inequalities.

Replace $g$ by $(1-\epsilon)g+\epsilon\max(g,Q)$ with the upper graph fixed. This convex change is inward. The graph affine area integrand $(\det D^2g)^q$ retains at least a factor $(1-\epsilon)^{mq}$ almost everywhere. On the portion of the flat face near $p$, of positive projected measure since the chosen direction is transverse to that face, the old integrand vanishes and the new one is at least $\epsilon^{mq}(\det D^2Q)^q$. Since $mq<1$ this is a strict improvement for small $\epsilon$. This excludes end disks: $r(a)=r(b)=0$.

Near the lower pole write the lower graph as $g(\rho)$ with $\rho=|x|$ the horizontal radius and $g(0)=a$. It is the inverse of the strictly increasing lower branch of $r$. In a small punctured disk $g\in C^{2,1}_{\mathrm{loc}}$ with $g',g''>0$ by §1. We write $g(\rho)$ also for the radial graph as a function of $x$. The right derivative $\ell=g'_+(0)$ is finite and nonnegative. Suppose $\ell>0$. On a disk $\rho\le \delta$ take
$$
 Q_\delta(\rho)=g(0)+\ell\delta/4+\ell\rho^2/(4\delta).
$$
It lies below $g$ on the rim by convexity, and above it for $\rho\le\delta/10$ for small $\delta$, since $g(\rho)-g(0)\le2\ell\rho$ there. Replacing $g$ locally by $\max(g,Q_\delta)$ preserves convexity by linewise pasting and stays below the upper graph by the nonzero axial chord. The resulting affine area over this disk is at least $c\delta^{m(1-q)}$ by the inner tenth-disk. The old area there is $o(\delta^{m(1-q)})$ by Hölder, since the integral of the ordinary Hessian determinant over the punctured disk equals
$$
 |\mathbb S^{m-1}|\int_0^\delta g''(g')^{m-1}\,d\rho
 =\frac{|\mathbb S^{m-1}|}{m}\big(g'(\delta)^m-\ell^m\big)\longrightarrow0.
$$
Thus $\ell=0$.

## 3. Radial flux and $C^2$ regularity at the poles

Write $G(\rho)$ for the lower graph of $K$ near its corresponding pole, so $g\ge G$. For sufficiently small $\rho>0$ put
$$
 D_g=g''(g'/\rho)^{m-1},\qquad
 \phi_g=D_g^{q-1},\qquad U_g=(g')^{m-1}\phi_g' .
$$
Here $\phi_g$ is locally Lipschitz on the punctured interval. For a smooth radial variation $\psi$ of compact support near the pole, constant near zero, the first variation of the lower graph area, apart from the positive factor $q|\mathbb S^{m-1}|$, is
$$
 \int \phi_g\big((g')^{m-1}\psi'\big)'\,d\rho
 =-\int U_g\psi'\,d\rho . \tag{2}
$$
Indeed $D_g=(g'^m)'/(m\rho^{m-1})$, so the volume weight $\rho^{m-1}$ cancels in the first variation. The derivatives of the perturbation are supported in a compact annulus where the graph is uniformly convex, so small variations preserve convexity, and there is no boundary term at zero.

For $\psi\ge0$ the change $g+\epsilon\psi$ is inward and stays below the upper graph for small $\epsilon>0$. Hence (2) is nonpositive. Annular tests show $U_g$ has a nonincreasing representative, constant on free intervals where either sign is allowed. Choosing $-\psi'$ to be an arbitrary nonnegative smooth function supported in the annulus and taking $\psi$ zero outside its outer radius gives $U_g\le0$. If $g(0)>G(0)$, both signs are allowed near zero, giving $U_g=0$ there.

Consequently $\phi_g$ is positive and nonincreasing and has a limit in $(0,\infty]$ at zero. An infinite limit would give $D_g\to0$ and hence $g'(\rho)=o(\rho)$, by
$$
 g'(\rho)^m=m\int_0^\rho s^{m-1}D_g(s)\,ds. \tag{3}
$$
This follows from $\ell=0$. In the free-pole case $\phi_g$ is constant near zero. In the other case $g(0)=G(0)$ and $G(\rho)\ge G(0)+c\rho^2$ by uniform convexity, incompatible with $g(\rho)=g(0)+o(\rho^2)$.

Thus $D_g\to D_0\in(0,\infty)$. By (3), $g'/\rho\to D_0^{1/m}$ and then $g''\to D_0^{1/m}$ by the defining determinant. The radial Hessian therefore extends continuously and positively through zero; $g$ is $C^2$ there. This proves the global $C^2$ and curvature claims.

## 4. Analytic obstacles: no accumulation of transitions at a pole

Assume now that the obstacle boundary is real analytic. Near zero the graph $G$ is even analytic with $G''(0)>0$. Thus $U_G$ defined as in §3 is analytic at zero with $U_G(0)=0$. On a sufficiently short interval $(0,\delta)$ either $U_G'\le0$ everywhere or $U_G'>0$ everywhere.

We show there can be no free interval $(c,d_0)$ with two contact endpoints in $(0,\delta)$. At both endpoints $g=G$ and $g'=G'$. If $U_G'\le0$, replacing $g$ by $G$ on the interval preserves convexity and stays in the container. Indeed the radial derivatives match at the joins, and the new graph is below $g$ but at least the lower obstacle. It has strictly larger affine area there: concavity of $X\mapsto(\det X)^q$ bounds the difference of the old minus new areas by the first variation at $G$ towards $g$, which after the two integrations by parts of (2) is proportional to $\int_c^{d_0}(g-G)U_G'\le0$. There is strict inequality in the tangent bound unless the Hessians agree almost everywhere, which would force equality of these graphs by the matching data. This contradicts maximality.

If $U_G'>0$, then $U_G>0$, so $\phi_G$ increases. At $c$, $g''\ge G''$ by touching, so $\phi_g(c)\le\phi_G(c)$. Since $\phi_g$ is nonincreasing, $D_g>D_G$ on the interval. Equation (3) starting at $c$ then contradicts matching derivatives at $d_0$.

It follows that sufficiently near the pole there is either contact throughout the punctured interval or strict separation throughout it. In the second case $U_g$ is a nonpositive constant. If it were negative, $\phi_g'=U_g/(g')^{m-1}$ with $g'(\rho)\asymp\rho$ would contradict finiteness of $\phi_g(0+)$, since $m\ge2$. Thus $U_g=0$ and (3) says $g$ is a quadratic in $\rho$ there. In either case the pole graph is analytic.

## 5. Analytic obstacles: no interior accumulation of transitions

On each compact subinterval of $(a,b)$, $R$ is positive real analytic with $R''<0$ by positive curvature and transversality. Define
$$
 w_R=qR^\alpha(-R'')^{q-1},\quad v_R=\alpha R^{\alpha-1}(-R'')^q,\qquad
 \theta=w_R''-v_R .
$$
Put $h=R-r\ge0$ and $p=w_R-w$. Writing the differences in $w$ and $v$ by integrating first derivatives along the segment between $(r,r'')$ and $(R,R'')$ gives continuous functions $A,B,C,D$ with
$$
 p=A h+B h'',\quad B>0,\qquad v_R-v=C h+D h'' .
$$
Indeed the derivative of $q r^\alpha(-r'')^{q-1}$ with respect to $r''$ is $q(1-q)r^\alpha(-r'')^{q-2}>0$. By (1),
$$
 p''=C h+D h''+\theta+\mu . \tag{4}
$$
At each contact $h=h'=0$ and $p=B h''\ge0$. Here $p'$ has locally bounded variation by (4), and the measure $\mu$ need not have a density.

We give the oscillation argument for this equation. Write the state $Y=(h,h',p,p')^t$ and $\lambda=\theta\,dt+\mu$. Then
$$
 dY=M Y\,dt+e_4\,d\lambda,\qquad
 M=\begin{pmatrix}
 0&1&0&0\\
 -A/B&0&1/B&0\\
 0&0&0&1\\
 C-DA/B&0&D/B&0
 \end{pmatrix}.
$$
On a sufficiently short neighborhood of any fixed interior height choose a fundamental matrix of the homogeneous system equal to the identity at that height. By continuity all leading principal minors stay positive. Write its ordinary triangular factorization $L U$, with $L$ unit lower triangular and $U$ upper triangular; both are $C^1$ by elimination without pivoting. The transformed state $Z=L^{-1}Y$ has coefficient matrix
$$
 L^{-1}ML-L^{-1}L'=U'U^{-1}.
$$
It is upper triangular by the right expression and lower Hessenberg by the left expression (all entries more than one place above the diagonal vanish). In particular it is upper bidiagonal with first superdiagonal $1,1/B,1$, unchanged by the unit lower factors. Also $L^{-1}e_4=e_4$. Multiplying each component by the positive integrating factor removing its diagonal entry yields functions $z_i$ satisfying
$$
 z_1'=k_1 z_2,\qquad z_2'=k_2 z_3,\qquad
 z_3'=k_3 z_4,\qquad dz_4=k_4\,d\lambda, \tag{5}
$$
with continuous positive $k_i$. These identities hold distributionally, hence classically for the first two derivatives displayed and almost everywhere for the third. At a contact $z_1=z_2=0$ and $z_3\ge0$, since the lower triangular changes leave $p$ up to a positive factor when $h=h'=0$.

Consider an interval in this neighborhood with $\theta>0$. Then $z_4$ is strictly increasing in the measure sense, so $z_3$ is strictly convex in the coordinate $\int k_3\,dt$. It has at most two zeros. Three distinct contacts would give three zeros of $z_2$ there, and two more between them by Rolle's theorem on $z_1$. Applying Rolle to $z_2$ then gives at least four zeros of $z_3$, impossible.

On an interval with $\theta\le0$, there can be no free gap bounded by two interior contacts. Indeed on such a gap $\mu=0$, so $z_3$ is concave in the same coordinate. It is nonnegative at both ends, hence nonnegative throughout. Then $z_2$ is nondecreasing and zero at both ends, forcing $z_1$ to vanish throughout, a contradiction.

Analyticity of $\theta$ supplies these fixed-sign alternatives on each side of every interior height locally, including when $\theta$ is identically zero. In the first case there are at most two contacts on that side, and in the second the contact set there is an interval, a singleton or empty. Thus transition heights cannot accumulate in the interior. By §4 they also cannot accumulate at either pole, so there are only finitely many. The free boundary is consequently the stated union of spheres and possible points. Together with §§1 and 4 this gives all asserted regularity.
