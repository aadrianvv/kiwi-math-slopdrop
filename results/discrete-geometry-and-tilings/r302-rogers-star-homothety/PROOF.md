# Rogers's section theorem for star bodies

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r302.md)

**Theorem.** Let $2\le k<n$ and let $K,L$ be star bodies in $\mathbb R^n$. Suppose that for every $k$-dimensional linear subspace $E$ there exist $a_E>0$ and $q_E\in E$ such that

$$
K\cap E=a_E(L\cap E)+q_E .
\tag{1}
$$

Then $K=aL+q$ for some $a>0$, $q\in\mathbb R^n$. If $a_E=1$ for every $E$, then $a=1$.

This answers the star-body question in [Gardner's AIM Problem 19](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=3), also in his [AIM lecture, slides 10–11](https://aimath.org/pastworkshops/talks/gardner_richard.pdf#page=10), referring to *Geometric Tomography*, Problem 7.1. Rogers's 1965 theorem is for convex sets. Here a star body is compact and star-shaped about zero with a strictly positive continuous radial function, as on slide 10. A homothety has **positive** ratio, as in [Gardner's book, p. 5](https://assets.cambridge.org/97805218/66804/excerpt/9780521866804_excerpt.pdf#page=5); the scale may vary freely with the section. We do not consider ratios of varying sign or other notions of star-shapedness. No smoothness or convexity is assumed. The tentative result reported under Problem 7.4 in [Gardner's 2026 update](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=12) concerns affinity between sections of a single body in different planes, not corresponding homothetic sections of two bodies.

The proof finds a ray whose section translations all lie along it. A failure of this alignment forces two pairs of planar patches. Their planes need not be parallel. The last part of the proof deals with the resulting varying homothety factors by a weighted chord integral.

## 1. Alignment and orientation

It suffices to prove both assertions for hyperplanes, in each dimension $n\ge3$. Then by restricting to each $(k+1)$-space, the hypotheses on $k$-sections give the corresponding conclusions for $(k+1)$-sections; we iterate.

The parameters in (1) are unique and continuous in $E$: the volume ratio determines $a_E$ and then the centroids determine $q_E$. Continuity follows from integration in local orthonormal frames, since the volume and first moment of $K\cap E$ are the integrals of $\rho_K(u)^k/k$ and $u\rho_K(u)^{k+1}/(k+1)$ over the unit sphere of $E$. The same applies to $L$.

**Alignment.** Given a linear subspace $F$ of dimension $1\le j<n-1$, some hyperplane $E$ containing $F$ has $q_E\in F$. Indeed on the unit sphere of $F^\perp$ the projection of $q_{\nu^\perp}$ onto $F^\perp$ is a continuous even tangent field. If it never vanished its normalization $b$ would be an even self-map homotopic to the identity via $\nu\cos\theta+b(\nu)\sin\theta$, $0\le\theta\le\pi/2$. This contradicts mod-two degree: the identity has degree one, whereas an even map factors through the two-sheeted covering to real projective space, of mod-two degree zero.

Intersecting with $F$ now gives (1) for $F$, with exactly the parameters of this hyperplane. This works also for lines. More generally, whenever $F\subset E$ and $q_E\in F$, uniqueness gives $(a_F,q_F)=(a_E,q_E)$.

On a line $\mathbb Ru$, $|u|=1$, the two sections are intervals. Thus

$$
a_{\mathbb Ru}=\frac{\rho_K(u)+\rho_K(-u)}{\rho_L(u)+\rho_L(-u)},\qquad
q_{\mathbb Ru}=\big(\rho_K(u)-a_{\mathbb Ru}\rho_L(u)\big)u.
\tag{2}
$$

The scalar multiplying $u$ is continuous and odd, so it vanishes somewhere. By alignment, the closed set $Z=\{\nu\in S^{n-1}:q_{\nu^\perp}=0\}$ is nonempty. If all translations vanish, $K$ is a dilatate of $L$, since any two rays lie in a common hyperplane, and we are done.

For $\nu\notin Z$, put $q=q_{\nu^\perp}$. The great sphere perpendicular to $q$ misses $Z$: otherwise the line $\mathbb Rq$ would inherit both a zero and a nonzero translation. These great spheres are connected, pairwise intersect and contain their respective indexing $\nu$. Thus $S^{n-1}\setminus Z$ is connected. Each $e\in Z$ can consequently be oriented so that

$$
e\cdot q_E>0\quad\text{for every nonzero }q_E,
\tag{3}
$$

first for hyperplanes and then for all smaller sections by alignment.

Fix such an $e$ as last coordinate vector. Put $d=n-1$. In the chart of rays through $(x,1)$, $x\in\mathbb R^d$, write the two endpoints for $K$ and $L$ as

$$
f_+(x)(x,1),\quad -f_-(x)(x,1);
\qquad
h_+(x)(x,1),\quad -h_-(x)(x,1).
$$

All four heights are positive continuous. By (2), (3),

$$
\frac{f_+(x)}{h_+(x)}\ \ge\ \frac{f_-(x)}{h_-(x)}
\tag{4}
$$

with strict inequality precisely when the line translation is nonzero. There is at least one such $x_*$: take the ray along any nonzero section translation.

## 2. A balanced point

For an affine line $\ell\subset\mathbb R^d$, denote the linear plane spanned by its rays $(x,1)$ by $E_\ell$. Write $a_\ell=a_{E_\ell}$ and $q_{E_\ell}=(b_\ell,t_\ell)$, where $t_\ell\ge0$, with equality only if $q_{E_\ell}=0$. For $\ell=x+\mathbb Rv$, $|v|=1$, the vector $b_\ell-t_\ell x$ lies in $\mathbb Rv$. Set

$$
M_x(v)=(b_\ell-t_\ell x)\cdot v,\qquad P_x=\{v:M_x(v)>0\}.
$$

The function is jointly continuous and odd in $v$.

We claim that for some $x_0$, either $M_{x_0}\equiv0$ or $P_{x_0}$ is not contained in any closed hemisphere. To produce such a point, note that the lines through $x_*$ have $t_\ell\ge c>0$ for some $c$, by compactness, since a zero translation would restrict to zero on the ray of $x_*$. Let $w(t)=\max(t-c/2,0)$ and use the continuous maps

$$
\Psi_\epsilon(x)=
\frac{\int_{S^{d-1}}(w(t_\ell)+\epsilon)\,b_\ell\,d\sigma(v)}
{\int_{S^{d-1}}(w(t_\ell)+\epsilon)\,t_\ell\,d\sigma(v)},
\qquad \ell=x+\mathbb Rv,\quad \epsilon\ge0 .
$$

Even at $\epsilon=0$ the denominator is positive: some line through $x$ passes through $x_*$, and an open set of directions contributes. Also $|\Psi_0(x)|\le 2\sup_\ell |b_\ell|/c$, a finite bound by compactness of the plane Grassmannian. On a closed ball about zero of radius strictly larger than this bound, $\Psi_\epsilon\to\Psi_0$ uniformly as $\epsilon\downarrow0$. Fix small $\epsilon>0$ so that $\Psi_\epsilon$ maps the ball into itself. A Brouwer fixed point $x_0$ satisfies

$$
\int_{S^{d-1}}(w(t_\ell)+\epsilon) M_{x_0}(v)v\,d\sigma(v)=0 .
$$

As the weights are strictly positive, a nonempty open $P_{x_0}$ contained in a closed hemisphere would give a strictly positive component along its pole by oddness of $M_{x_0}$. This proves the claim.

If $M_{x_0}\equiv0$, all the translations on the planes over lines through $x_0$ belong to the common line $\mathbb R(x_0,1)$. By restriction to that line **both** parameters are the same for all these planes. They cover $\mathbb R^n$, so (1) holds globally. In the translation case all the inherited ratios equal one. This is the desired conclusion.

Suppose henceforth that the other alternative holds. Then (4) is strict at $x_0$. Indeed in case of equality some hyperplane containing $(x_0,1)$ has zero translation by alignment. Orient its normal $e'$ as in (3). For $v\in P_{x_0}$ we have

$$
0<e'\cdot q_{E_\ell}= M_{x_0}(v)\,e'\cdot(v,0),
$$

which would put $P_{x_0}$ in a hemisphere. Choose finitely many $v_i\in P_{x_0}$ positively spanning $\mathbb R^d$, meaning their convex hull contains zero in its interior. This is possible by compactness: for each unit direction some $v$ in $P_{x_0}$ has positive dot product with it. On a small ball $U$ around $x_0$ the same strict signs hold for the $v_i$, as does strict inequality in (4).

## 3. Local regularity and two constant ratios

For $\ell=x+\mathbb Rv_i$ the translation is of the form $q_{E_\ell}=t(x+\eta v_i,1)$ with $t,\eta>0$. By continuity on a sufficiently small closed ball about $x_0$ these parameters and $a_\ell$ are bounded above and bounded away from zero, uniformly in the finite family.

Both sections are star-shaped at zero. By (1), $K\cap E_\ell$ is also star-shaped at $q_{E_\ell}$ and $L\cap E_\ell$ at $-q_{E_\ell}/a_\ell$. To see the quantitative effect, let $H$ stand for one of the four positive heights evaluated at $x$, let $\sigma=\pm1$ be its endpoint sign, and let $\tau=t$ for $K$, $\tau=-t/a_\ell$ for $L$. Moving fraction $\theta$ from the endpoint $\sigma H(x,1)$ towards the additional star centre $\tau(x+\eta v_i,1)$ gives

$$
\sigma H_\theta\left(x+\frac{\sigma\theta\tau\eta}{H_\theta}v_i,\,1\right),
\qquad H_\theta=(1-\theta)H+\sigma\theta\tau.
$$

Here heights multiply the displayed vectors. For uniformly small $\theta\ge0$, $H_\theta$ stays positive, differs from $H$ by $O(\theta)$, and the magnitude of the chart displacement is comparable to $\theta$. By continuity these magnitudes cover a common interval $[0,s_*]$. Radial containment therefore bounds the drop in height along a step of size $s\le s_*$ by $Cs$, in directions $+v_i$ for $f_+,h_-$ and $-v_i$ for $f_-,h_+$.

Every displacement $z$ is a nonnegative combination of the $v_i$ with sum of coefficients at most $C'|z|$, since their convex hull contains a ball about zero. The same holds for the $-v_i$. Between points in a sufficiently small concentric ball these combinations give paths staying in $U$ with steps at most $s_*$. Chaining the respective inequalities and interchanging endpoints proves Lipschitz bounds for all four heights. Replace $U$ by this smaller ball.

At any point $x\in U$ of common differentiability take a unit $v$ with $M_x(v)=0$. These zero directions span $\mathbb R^d$: otherwise all lie in a great sphere and the continuous odd $M_x$ has constant strict sign on each complementary open hemisphere, putting $P_x$ in a closed hemisphere. On $\ell=x+\mathbb Rv$ we have $q_{E_\ell}=t(x,1)$ and $a=a_\ell$, with $t>0$ by strictness of (4). The upper endpoint map $L\to K$ and lower endpoint map $K\to L$ give respectively, for $y\in\ell$,

$$
\begin{aligned}
T_+(y)&=x+\frac{a h_+(y)}{a h_+(y)+t}(y-x),&
 f_+(T_+(y))&=a h_+(y)+t,\\
T_-(y)&=x+\frac{f_-(y)}{f_-(y)+t}(y-x),&
 h_-(T_-(y))&=\frac{f_-(y)+t}{a}.
\end{aligned}
\tag{5}
$$

Indeed the direct map is $X\mapsto aX+q_{E_\ell}$ and its inverse is $Y\mapsto(Y-q_{E_\ell})/a$. Each carries relative boundaries onto one another; the relative boundary on a ray is exactly its radial endpoint by positivity and continuity.

Differentiating (5) at $x$ along $v$ gives $D_v f_\pm(x)/f_\pm(x)=D_v h_\pm(x)/h_\pm(x)$ for each sign. Hence both ratios have zero differential on a spanning set of directions. By Rademacher's theorem this holds almost everywhere, so by Lipschitz regularity (or interior mollification) on this ball

$$
f_+=\lambda_+h_+,\qquad f_-=\lambda_-h_-,
\qquad \lambda_+>\lambda_->0
\tag{6}
$$

for constants $\lambda_\pm$.

## 4. Two pairs of planar patches

Let $\phi_\pm=1/h_\pm$. With $x,v,\ell$ as in (5), and $y\in U\cap\ell$, the points $T_\pm(y)$ stay on the segment from $x$ to $y$. Equations (5) and (6) give

$$
\phi_+(T_+(y))=\frac{\lambda_+\phi_+(y)}{a+t\phi_+(y)},\qquad
\phi_-(T_-(y))=\frac{a\phi_-(y)}{\lambda_-+t\phi_-(y)}.
$$

At $x$ we have $\lambda_+=a+t\phi_+(x)$ and $a=\lambda_-+t\phi_-(x)$. Thus for either sign

$$
T_\pm(y)-x=c_\pm(y)(y-x),\qquad
\phi_\pm(T_\pm(y))-\phi_\pm(x)=c_\pm(y)(\phi_\pm(y)-\phi_\pm(x)),
$$

with $c_+=a/(a+t\phi_+)$ and $c_-=\lambda_-/(\lambda_-+t\phi_-)$. These factors are bounded strictly below one on the segment. Since the difference quotients are preserved on iteration while the points converge to $x$, differentiability there gives

$$
\phi_\pm(y)=\phi_\pm(x)+D\phi_\pm(x)(y-x)\qquad(y\in U\cap\ell).
\tag{7}
$$

We claim that on some relatively open disk in an affine two-plane, **both** functions are affine.

* For $d\ge3$, choose any common differentiability point $x\in U$. Align a hyperplane with the ray of $(x,1)$ as in §1. Its slice at height one has dimension $d-1\ge2$ and contains $x$ in chart coordinates. Every line through $x$ in this slice inherits the same translation $t(x,1)$ on its ray plane, so (7) holds throughout the slice in $U$.

* For $d=2$, select three directions in $P_{x_0}$ whose triangle contains zero in its interior. Indeed triangulate the polygon of the finitely many positively spanning directions; a diagonal cannot contain zero since no two directions are antipodal. The three signs and their antipodes alternate around the circle. Hence there are three pairwise separated closed arcs of **unoriented** directions, each containing a zero of $M_y$ for every $y$ near $x_0$. To obtain them, take the three intervals modulo antipodes between consecutive opposite signs, moving their endpoints slightly inwards while preserving the strict signs, and use continuity. Shrink $U$ accordingly.

  Choose a common differentiability point $x$ there. By (7), on lines through $x$ in two zero directions from the first two arcs, each $\phi_\pm$ agrees with its affine tangent function at $x$. For a common differentiability point $y$ sufficiently near $x$ with the direction of $y-x$ outside the third arc, choose a zero direction at $y$ from that third arc. Its line through $y$ intersects the first two lines in distinct points within $U$: distances of the intersections from $x$ are at most a fixed multiple of $|y-x|$ by the angular separations. By (7), each $\phi_\pm$ is affine on the third line inside $U$, hence agrees at $y$ with its affine tangent function at $x$. Such points have full measure in a nonempty open sector. Continuity proves the claim.

Restrict to the three-dimensional linear space spanned by the rays of this disk; all its central plane sections still satisfy (1). In this space there are linear functionals $\Lambda_\pm$ agreeing with $\phi_\pm$ on the disk of the affine slice of height one. Thus on the open ray patch the upper endpoints of $L,K$ lie respectively on $\Lambda_+=1,\lambda_+$, and the lower endpoints lie on $\Lambda_-=-1,-\lambda_-$. The relevant pieces of these planes are relatively open: normalization of the rays by a linear functional positive on the original disk is a local projective diffeomorphism.

## 5. Propagation to all planes meeting the patch

We record a simple incidence fact in three dimensions. Let $V$ be a connected relatively open subset of the affine plane $\Lambda=1$ such that $V\subset\partial L$ and $\lambda V\subset\partial K$ for some $\lambda>0$. Then for every central plane $E$ meeting $V$,

$$
a_E+\Lambda(q_E)=\lambda .
\tag{8}
$$

For at least one such plane this follows from alignment with a ray through $V$: the positive homothety on that line sends the positive endpoint to the positive endpoint. To propagate it, put $\sigma_E=a_E+\Lambda(q_E)$. Identify $E$ with the affine line $\ell=E\cap\{\Lambda=1\}$. When $\sigma_E>0$, the points

$$
I(\ell)=\left\{(a_E X+q_E)/\sigma_E:X\in \ell\cap V\right\}
$$

form a nonempty relatively open subset of $\ell$. The boundary of $K$ on the ray through each such point is at $\Lambda$-height $\sigma_E$. Membership of $p\in\ell$ in $I(\ell)$ is open in incident pairs $(p,\ell)$ where $\sigma_E>0$, because it says $(\sigma_E p-q_E)/a_E\in V$.

Consequently $\sigma_E$ is locally constant wherever positive. Fix $\ell_0$ there and choose distinct $p_1,p_2\in I(\ell_0)$. For any nearby $\ell'$, let $p'_2$ be the orthogonal projection of $p_2$ onto $\ell'$ and take $\ell''$ through $p_1,p'_2$. Then $\ell''$ is close to $\ell_0$, and the openness just noted puts $p_1$ in both $I(\ell_0),I(\ell'')$ and $p'_2$ in both $I(\ell''),I(\ell')$. The radial heights at these points force all three values of $\sigma$ to agree. The line space meeting $V$ is connected as the image of $V$ times a circle of directions, so the nonempty set $\{\sigma=\lambda\}$, open and closed there, is everything. This proves (8).

Apply this first with $\Lambda=\Lambda_+$ and the upper patch of $L$, then with $\Lambda=-\Lambda_-$ and the lower patch. Exactly the same central planes meet both patches. Put

$$
Z=(\Lambda_++\Lambda_-)/2,\quad B=(\Lambda_+-\Lambda_-)/2,
\quad \delta=(\lambda_+-\lambda_-)/2>0,\quad m=(\lambda_++\lambda_-)/2.
$$

For every such plane, (8) now gives

$$
Z(q_E)=\delta,\qquad a_E+B(q_E)=m .
\tag{9}
$$

## 6. A weighted chord identity with no singularities

Take $Z$ as vertical coordinate, writing points as $(y,z)\in\mathbb R^2\times\mathbb R$ and $B(y,z)=\beta\cdot y+\gamma z$. This is an invertible linear change: $Z$ is positive on the original upper ray disk. Parameterize a smaller open family of those rays by $(x,1)$ for $x$ in an open disk $D$. There $|\beta\cdot x+\gamma|<1$, since both $\Lambda_\pm(x,1)$ are positive. The upper endpoint for $K$ has height

$$
\frac{\lambda_+}{1+\beta\cdot x+\gamma}>\lambda_+/2>\delta .
$$

Thus the compact horizontal slice $S=\{y:(y,\delta)\in K\}$ contains the open disk $D_0=\delta D$.

For each affine line $\ell$ in this horizontal slice meeting $D_0$, with unit direction $v$, take the plane $E$ spanned by $(y,\delta)$ for $y\in\ell$. Write $q_E=(b,\delta)$, $a=a_E$. In $L$ the equatorial section along $v$ is the interval $[-r(-v),r(v)]v$ for a positive continuous $r$ on the circle. The homothety maps it precisely onto the $K$-section in $E$ at height $\delta$. Hence

$$
S\cap\ell=\{b+a s v:-r(-v)\le s\le r(v)\}.
\tag{10}
$$

Define the affine function $W(y)=m-\gamma\delta-\beta\cdot y$. By (9),

$$
W(b+a s v)=a(1-s\,\beta\cdot v).
\tag{11}
$$

We verify that $W$ stays **strictly positive** throughout $S$. The set of directions with $1-r(v)\beta\cdot v=0$ is closed. If $v$ is such a direction, every positive endpoint in (10) for lines parallel to $v$ meeting $D_0$ lies on $W=0$. Fix $p\in D_0$. In a neighbourhood of the positive endpoint on $p+\mathbb Rv$, every boundary point of $S$ lies on $W=0$. Indeed on the open strip swept by the parallel lines meeting $D_0$, (10) describes $S$ between two continuous endpoint graphs over their transverse coordinate, with strictly positive separation, by continuity of the section parameters. Near the chosen positive endpoint the other graph is absent. For $v'$ near $v$, the positive endpoint on $p+\mathbb Rv'$ is a boundary point of $S$ by (10), and varies continuously. Thus $1-r(v')\beta\cdot v'=0$ by (11). The set of such directions is open as well as closed; it is empty since it misses a direction orthogonal to $\beta$. By connectedness, $1-r(v)\beta\cdot v>0$ for every $v$. Applying this also to $-v$ proves positivity on each chord by affinity, hence on $S$, since every point lies on a line meeting $D_0$.

Set $F(y)=1/W(y)$ on $S$ and zero elsewhere. It is bounded with compact support. Equations (10) and (11) show that for every line meeting $D_0$,

$$
\int_\ell F\,ds=\int_{-r(-v)}^{r(v)}
\frac{du}{1-u\,\beta\cdot v}.
\tag{12}
$$

In particular the integral depends only on the direction, not on the offset of the line.

## 7. The local Radon obstruction

We show that (12) is impossible for a compactly supported bounded function agreeing with the reciprocal of the positive affine function $W$ on $D_0$.

Fix $p\in D_0$, choose $R>0$ with the closed disk of radius $R$ about $p$ in $D_0$, and radially average $F$ about $p$ to get the profile $f(r)$. Rotation averaging preserves the property that the line integral is constant for distances $0\le s<R$ from $p$: the right side of (12) is averaged over all directions with the same uniform distribution for each offset. The line integral of the radial average equals

$$
2\int_s^\infty f(r)(1-s^2/r^2)^{-1/2}\,dr .
\tag{13}
$$

Write $w=W(p)>0$ and $b_0=|\beta|$.

**Case $b_0=0$.** Here $f=c=1/w$ for $r<R$. Constancy of (13) gives

$$
c\sqrt{R^2-s^2}+\int_R^\infty f(r)(1-s^2/r^2)^{-1/2}\,dr
=\text{constant}.
$$

Expand in $s^2$ for $|s|<R$. For $j\ge1$, dividing the coefficients by $\binom{2j}{j}/4^j$ gives

$$
\int_R^\infty f(r)r^{-2j}\,dr=
\frac{cR^{1-2j}}{2j-1}=\int_R^\infty c\,r^{-2j}\,dr .
$$

Putting $t=1/r$ shows that $f(1/t)-c$ has all even moments zero on $[0,1/R]$. Polynomials in $t^2$ are dense in the continuous functions there, so $f=c$ almost everywhere on $[R,\infty)$, contrary to compact support.

**Case $b_0>0$.** On $0\le r<R$ the elementary angular average of $1/(w-b_0r\cos\theta)$ is $(w^2-b_0^2r^2)^{-1/2}$ (substitute $\tan(\theta/2)$). Here $R<w/b_0$ by positivity. Compare with the compactly supported integrable profile

$$
g(r)=
\begin{cases}
(w^2-b_0^2r^2)^{-1/2},&0\le r<w/b_0,\\
0,&r\ge w/b_0.
\end{cases}
$$

Its line integral (13) is $\pi/b_0$ for $s<w/b_0$: along the line the integrand is $(w^2-b_0^2s^2-b_0^2t^2)^{-1/2}$ on the interval where the radicand is positive. Thus $f-g=0$ for $r<R$ and its line integral is constant for $s<R$. Expanding (13) for this difference gives $\int_R^\infty(f-g)(r)r^{-2j}\,dr=0$ for every $j\ge1$. The expansion is justified uniformly on compact subintervals of $|s|<R$ by integrability on $[R,\infty)$. The same moment argument as above gives $f=g$ almost everywhere. This is impossible because $f$ is bounded whereas $g$ is essentially unbounded just inside $w/b_0$.

Both cases contradict the alternative in §2 that $M_{x_0}$ is nonzero somewhere. The aligned-ray alternative must therefore hold, proving both conclusions.
