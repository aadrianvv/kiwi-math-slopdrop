# Central sections that translate: the star-body case

Research draft. All star bodies below are compact, star-shaped with respect to the origin and have strictly positive continuous radial functions. No convexity, smoothness or symmetry about the origin is required.

**Theorem.** Let $2\le k<n$. Suppose that for every $k$-dimensional linear subspace $E$ of $\mathbb R^n$ the sets $K\cap E$ and $L\cap E$ are translates. Then $K$ and $L$ are translates.

This is the **translation** part of the extension of Rogers's theorem to star bodies asked for in [Gardner's AIM Problem 19](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=3) and [Gardner's slides](https://aimath.org/pastworkshops/talks/gardner_richard.pdf#page=11), referring to *Geometric Tomography*, Problem 7.1. The question allowing homotheties with different ratios is not treated. For hyperplanes the conclusion strengthens the congruence asked for in [Ryabogin, Yaskin and Zvavitch, §3, Question 3](https://www.math.kent.edu/~ryabogin/RYZ.pdf#page=6) under the star-body convention of their §1.

The main step is the following centre theorem. In particular it applies when the star body is not known to be convex.

**Centre theorem.** If every central $k$-section of a star body has a centre of symmetry, the body has a centre of symmetry.

For convex bodies Rogers already proved that a pseudo-centre forces some true centre of symmetry; [Aitchison, Petty and Rogers (1971)](https://doi.org/10.1112/S0025579300008366) further characterized the convex case when those centres differ. The assertion here removes convexity and does not make an ellipsoid claim.

Here central means the section passes through the origin; its centre of symmetry can be elsewhere. We use $q$ for **twice** a centre: the corresponding symmetry is $X\mapsto q-X$.

## 1. Alignment and reduction to the centre theorem

For a continuously assigned vector $t(E)\in E$ on the $k$-planes and any $j$-plane $F$, $1\le j<k$, some $E\supset F$ has $t(E)\in F$. Indeed choose a $(k+1)$-space $W\supset F$, take $V=W\cap F^\perp$, and on $S(V)\cong S^{k-j}$ project $t(W\cap\nu^\perp)$ orthogonally to $V$. This is an even tangent field, the pullback of a section of the orthogonal complement of the tautological line over $\mathbb{RP}^{k-j}$. If nonvanishing, its normalization $b$ would be an even self-map homotopic to the identity via $\nu\cos\theta+b(\nu)\sin\theta$, $0\le\theta\le\pi/2$. This contradicts mod-two degree: the identity has degree one, while the even map factors through the two-sheeted covering to real projective space, of mod-two degree zero.

The translations $K\cap E=(L\cap E)+t(E)$ are unique and continuous, since they are differences of section centroids. Indeed volume and first moment are integrals on the unit sphere of $E$ of $\rho_K(u)^k/k$ and $u\rho_K(u)^{k+1}/(k+1)$, continuous in local orthonormal frames, and similarly for $L$. The same observation gives continuity and uniqueness of twice-centres for symmetric sections. By alignment, for any unit $u$ some translation lies in the line $\mathbb Ru$, so the sections of the bodies by that line have equal lengths. Therefore

$$
\rho_K(u)+\rho_K(-u)=\rho_L(u)+\rho_L(-u).
$$

Equality of $k$-section volumes gives the same formula for the $k$th powers by injectivity of the even Funk transform in each $(k+1)$-space. To recall the argument, denote the continuous even difference of the two opposite power sums by $f$. Average its zero equatorial mean over unit equator normals $\nu$ in the $(k+1)$-space, with weight $(\nu\cdot v)^{2j}$ for any fixed unit $v$ and $j\ge0$. Exchanging the two members of a uniform orthonormal pair gives a positive constant times the integral of $f(u)(1-(u\cdot v)^2)^j$ over the whole sphere in that space. Expanding in $j$, varying $v$ and comparing polynomial coefficients gives orthogonality to all even polynomials. Density proves $f=0$.

At fixed sum the sum of $k$th powers strictly increases with the larger summand for $k\ge2$. Hence opposite radial pairs coincide as unordered pairs. On a given $E$, let $b=\mathbf1_{L\cap E}$ and $t=t(E)$. The unordered-pair identity gives

$$
b(x-t)+b(-x-t)=b(x)+b(-x) \qquad (x\in E).
$$

If $t\ne0$, the compactly supported function $b(x)-b(-x-t)$ has period $t$, hence vanishes. Thus $K\cap E=-(L\cap E)$ in this case, and the sections are identical if $t=0$. Consequently $K=L$ or $K=-L$ globally: otherwise take a direction violating each of these alternatives and a $k$-plane containing both. In the case $K=-L$, every $K\cap E$ has a centre by the translation hypothesis. The centre theorem then implies that $K$ is a translate of $-K$, proving the main theorem.

## 2. Symmetric sections and an oriented equator

It suffices to prove the centre theorem for hyperplane sections in each dimension $n\ge3$. Then symmetry of every $k$-section implies symmetry of every $(k+1)$-section by restriction to $(k+1)$-spaces, and we iterate.

Suppose then that every central hyperplane section of $K$ has a centre. Every smaller central section also has a centre: by alignment, extend its plane to a hyperplane whose twice-centre belongs to the smaller plane, then intersect. In particular, whenever $q\ne0$ is a twice-centre and $u=q/|q|$, intersecting with its axis gives

$$
q=(\rho_K(u)-\rho_K(-u))u .
\tag{1}
$$

The formula with the signed difference works also for the opposite choice of $u$. If $q=0$ for all hyperplanes there is nothing to prove. Define $q(\nu)$ to be the twice-centre of the section in $\nu^\perp$ for a unit vector $\nu$. The closed set $Z=\{\nu:q(\nu)=0\}$ is nonempty: the odd continuous radial difference vanishes on some line, and alignment with that line gives a zero twice-centre.

For $\nu\notin Z$, the entire great sphere perpendicular to $q(\nu)$ misses $Z$. Indeed, otherwise the line along $q(\nu)$ would lie in an origin-symmetric section, contradicting (1). These great spheres are connected, pairwise intersect, and each contains its indexing $\nu$, so the complement of $Z$ is connected. It follows that for each $e\in Z$ we can choose its sign so that

$$
e\cdot q(\nu)>0\qquad(\nu\notin Z).
\tag{2}
$$

By alignment this applies to all nonzero twice-centres of smaller sections too.

Fix such an $e$ as the last coordinate vector. Put $d=n-1$ and write $x\in\mathbb R^d$ for the ray chart through the slice of height one. On rays through $\pm(x,1)$ the two boundary points are

$$
h_+(x)(x,1),\qquad -h_-(x)(x,1),\qquad
h_\pm(x)=\frac{\rho_K(\pm(x,1)/\sqrt{1+|x|^2})}{\sqrt{1+|x|^2}} .
$$

By (1), (2) and alignment with each line, $h_+\ge h_->0$. They are not identical, since there is some nonzero twice-centre. Write $B_j=h_+^j-h_-^j$.

For an affine $m$-plane $A\subset\mathbb R^d$, $1\le m\le d-1$, let $E_A$ be the linear span of the rays $(x,1)$ for $x\in A$. Write its section's twice-centre as $q_A$. The centroid formula in these coordinates reads

$$
q_A=\frac{2(m+1)}{m+2}\,
\frac{\int_A (x,1) B_{m+2}(x)\,dx}
{\int_A (h_+^{m+1}+h_-^{m+1})(x)\,dx}.
\tag{3}
$$

Indeed the two parametrizations $\pm r(x,1)$, $0<r\le h_\pm(x)$, have common Jacobian $\sqrt{1+\operatorname{dist}(0,A)^2}\,r^m$; the equatorial set has zero section volume. The integrals, including the first moments in the numerator, converge by $h_\pm(x)=O((1+|x|)^{-1})$. When the mass of $B_{m+2}$ on $A$ is positive, write

$$
q_A=t_A(z_A,1),\qquad
z_A=\frac{\int_A x B_{m+2}(x)\,dx}{\int_A B_{m+2}(x)\,dx},
\qquad t_A=h_+(z_A)-h_-(z_A)>0.
\tag{4}
$$

The last identity follows by (1).

## 3. A median dichotomy

Choose a geometric median $x_0$ of $B_n(x)\,dx$, a finite nonzero measure on $\mathbb R^d$. For precision, minimize the continuous function

$$
x\longmapsto\int_{\mathbb R^d} (|x-y|-|y|)\,B_n(y)\,dy .
$$

This does not require a finite first moment. Dividing by $|x|$ gives the total mass in the limit at infinity by dominated convergence. Thus a minimizer exists and, since the measure is atomless, differentiation at it gives

$$
\int_{\mathbb R^d}\frac{y-x_0}{|y-x_0|}\, B_n(y)\,dy=0.
$$

For affine hyperplanes $A$ through $x_0$ define $J_A=\int_A(y-x_0) B_n(y)\,dy$. Their rotation-invariant average is zero: in polar coordinates about $x_0$ the average is a positive constant times the preceding integral. These vectors depend continuously on $A$ by dominated convergence, as in (3).

If every $J_A=0$, (4) gives $z_A=x_0$ whenever the mass on $A$ is positive. At least one such $A$ exists, so $h_+(x_0)>h_-(x_0)$ and every such hyperplane has positive mass. Consequently all these sections have the **same** twice-centre $(h_+(x_0)-h_-(x_0))(x_0,1)$. Their linear planes cover the whole ambient space (every vector and the ray through $(x_0,1)$ fit in a hyperplane), proving global symmetry.

We show that the other possibility is impossible. For unit $v\in\mathbb R^d$ put

$$
M_x(v)=\int_{\mathbb R} r B_3(x+rv)\,dr,
\qquad P_x=\{v:M_x(v)>0\}.
$$

The function is continuous jointly in $x,v$ by local uniform domination, and odd in $v$. By (4), if $v\in P_x$ then the line $\ell=x+\mathbb Rv$ has $z_\ell=x+\lambda v$ for some $\lambda>0$.

The directions of the nonzero $J_A$ are **exactly** $P_{x_0}$. Indeed for such $A$, $z_A-x_0$ is a positive multiple of $J_A$. The ray plane of the line through $x_0,z_A$ contains $q_A$, so its section has that same twice-centre, and (4) for the line gives the asserted positive moment. Conversely, for $v\in P_{x_0}$ extend the ray plane of $\ell=x_0+\mathbb Rv$ to a linear hyperplane whose twice-centre lies in that plane by alignment (or use the plane itself for $n=3$). Its twice-centre must be $q_\ell$, so in the chart the corresponding $A$ has $z_A=z_\ell$.

Thus if some $J_A\ne0$, the nonempty open set $P_{x_0}$ is not contained in any closed hemisphere. Otherwise the zero average and continuity of $J_A$ would put all these directions in the bounding great sphere. Also $h_+(x_0)>h_-(x_0)$: in case of equality, alignment would place $(x_0,1)$ in an origin-symmetric hyperplane with oriented normal $e'\in Z$. Then for every $v\in P_{x_0}$,

$$
0<e'\cdot q_\ell=t_\ell\lambda\,e'\cdot(v,0),
$$

putting $P_{x_0}$ in a hemisphere, a contradiction.

We retain finitely many $v_i\in P_{x_0}$ positively spanning $\mathbb R^d$, i.e. their convex hull contains zero in its interior. Such a finite set exists by compactness, since for each unit direction some $v$ in $P_{x_0}$ has positive dot product with it. In a sufficiently small ball $U$ around $x_0$ the strict height inequality holds and the same $v_i$ remain in $P_x$ for every $x\in U$.

## 4. Local Lipschitz regularity and a constant ratio

We need regularity on this ball, not globally. A symmetric section $K\cap E$ with symmetry $X\mapsto q-X$ is star-shaped with respect to **both** $0$ and $q$, because the symmetry sends one star centre to the other. Fix $v_i$ and take $x\in U$, $\ell=x+\mathbb Rv_i$. Write $q_\ell=t(x+\lambda v_i,1)$. By (3), (4) and continuity, shrinking $U$ if necessary, $t$ and $\lambda$ are bounded above and bounded away from zero uniformly for these finitely many directions. For a small $\sigma\ge0$, the segment from $h_+(x)(x,1)$ towards $q_\ell$ contains the point

$$
H_+(x+s_+ v_i,1),\qquad
H_+=(1-\sigma)h_+(x)+\sigma t,\qquad
s_+=\frac{\sigma t\lambda}{H_+}.
$$

Here $H_+$ multiplies the vector in parentheses. From the lower endpoint the analogous point is

$$
-H_-(x-s_- v_i,1),\qquad
H_-=(1-\sigma)h_-(x)-\sigma t,\qquad
s_-=\frac{\sigma t\lambda}{H_-}.
$$

For uniformly small $\sigma$ the two heights stay positive and $s_\pm$ are comparable to $\sigma$; by continuity they cover a fixed interval $[0,s_*]$. Radial containment therefore gives

$$
h_+(x+s v_i)\ge h_+(x)-Cs,\qquad
h_-(x-s v_i)\ge h_-(x)-Cs
\qquad (0\le s\le s_*).
$$

Every displacement $w$ is a nonnegative combination of the $v_i$ with sum of coefficients at most $C'|w|$, because the convex hull contains a ball about zero. The same holds for the $-v_i$. For two points in a sufficiently small concentric ball these combinations give polygonal paths staying in $U$ with each step at most $s_*$. Chaining the respective inequalities and then interchanging the endpoints proves local Lipschitz bounds for both heights. Replace $U$ by such a smaller ball.

At any point $x\in U$ where both heights are differentiable, take a unit $v$ with $M_x(v)=0$. Such directions span $\mathbb R^d$: otherwise their set lies in some great sphere, and the continuous odd function $M_x$ has constant strict sign on each of the two open hemispheres it bounds, putting $P_x$ in a closed hemisphere. Since $B_3(x)>0$, (4) gives $q_\ell=t(x,1)$ for $\ell=x+\mathbb Rv$, $t=h_+(x)-h_-(x)>0$. Reflecting the lower boundary point over $y\in\ell$ gives

$$
T(y)=x+\frac{h_-(y)}{h_-(y)+t}(y-x),\qquad
h_+(T(y))=h_-(y)+t.
\tag{5}
$$

The reflected point is on the relative boundary of the section, which on each ray is exactly the radial endpoint by continuity and positivity. Differentiating (5) at $x$ along $v$ gives

$$
\frac{h_-(x)}{h_+(x)}\,D_v h_+(x)=D_v h_-(x).
$$

Therefore the differential of $h_+/h_-$ vanishes in a spanning set of directions. By the Lipschitz bounds and Rademacher's theorem it vanishes almost everywhere. A locally Lipschitz function with zero a.e. gradient is constant on a ball (e.g. by interior mollification), so

$$
h_+=\lambda h_- \quad\text{throughout }U,\qquad \lambda>1.
\tag{6}
$$

## 5. From a constant ratio to two flat patches

Set $\phi=1/h_-$. For $x,v,\ell$ as in (5), and any $y\in U\cap\ell$, the point $T(y)$ stays in $U$. Using (6) and $t\phi(x)=\lambda-1$ gives

$$
T(y)-x=\frac{y-x}{1+t\phi(y)},\qquad
\phi(T(y))-\phi(x)=\frac{\phi(y)-\phi(x)}{1+t\phi(y)}.
\tag{7}
$$

The iterates tend to $x$ geometrically because $\phi$ is bounded below on the segment. Since the difference quotient along the line is unchanged at each step, differentiability at $x$ proves

$$
\phi(y)=\phi(x)+D\phi(x)(y-x)\qquad(y\in U\cap\ell).
\tag{8}
$$

We claim that on some relatively open disk in an affine two-plane of the chart, $\phi$ is affine.

* If $d\ge3$, choose any common differentiability point $x\in U$. By alignment there is a central hyperplane with twice-centre in the line of $(x,1)$, necessarily $t(x,1)$ with $t>0$. Its affine slice $A$ through $x$ has dimension $d-1\ge2$. Every line in $A$ through $x$ gives a planar section with that same twice-centre. Thus (8) holds throughout $U\cap A$, proving the claim.

* Suppose $d=2$. Choose three directions in $P_{x_0}$ whose triangle has zero in its interior. Indeed triangulate the polygon of the finitely many positively spanning directions; no diagonal passes through zero since no two are antipodal. These three directions and their negatives alternate in sign around the circle. Hence there are three pairwise separated closed arcs of **unoriented** directions, each of which contains a zero of $M_y$ for every $y$ near $x_0$: take the intervals between consecutive opposite signs modulo antipodes, moving their endpoints slightly inwards while keeping the strict signs, and use continuity. Shrink $U$ accordingly.

  Choose a common differentiability point $x$ in this ball. By (8) the graph of $\phi$ agrees with a single affine function on two lines through $x$, with directions in the first two arcs, within $U$. For any common differentiability point $y$ sufficiently near $x$ with the direction of $y-x$ outside the third arc, choose a zero direction at $y$ from that third arc. The line through $y$ with this direction intersects the first two lines in distinct points within $U$: distances of the intersections from $x$ are at most a fixed multiple of $|y-x|$ by the angular separations. By (8) $\phi$ is affine on this third line inside $U$, so at $y$ it equals the same affine function as on the first two lines. Such $y$ have full measure in a nonempty open sector, so continuity proves the claim.

Restrict to the three-dimensional linear space spanned by the rays of this disk. All its central plane sections are still symmetric. On its affine chart $\phi$ agrees on the disk with the restriction of a linear functional $\Lambda$ of the ambient three-space to the slice of height one. Make an invertible linear change with $\Lambda$ as the new last coordinate. The old lower points $-(x,1)/\phi(x)$ and upper points $\lambda(x,1)/\phi(x)$ now have heights $-1$ and $\lambda$, respectively. The ray chart changes by a projective diffeomorphism locally, since $\phi>0$ there. Thus for an open disk $D$ in the new horizontal chart the lower and upper radial endpoints are

$$
-(x,1),\qquad \lambda(x,1) \qquad(x\in D).
\tag{9}
$$

The transformed body, called $C$, remains a star body with centrally symmetric central plane sections.

## 6. Propagating the patches

For an affine line $\ell$ meeting $D$, the plane spanned by its rays has twice-centre $Q(\ell)=(b(\ell),a(\ell))$, continuous in $\ell$. We prove

$$
a(\ell)=\lambda-1\quad\text{for every line meeting }D.
\tag{10}
$$

This holds for at least one such line: align a section centre with a ray $(x,1)$ for $x\in D$ and use (9). Suppose now $\delta(\ell)=1+a(\ell)>0$. Reflection of the lower interval of (9) in the section sends it to upper boundary points of height $\delta(\ell)$ whose ray coordinates fill the open interval

$$
I(\ell)=\left\{\frac{x+b(\ell)}{\delta(\ell)}:x\in\ell\cap D\right\}\subset\ell .
$$

The inclusion follows because $Q(\ell)$ belongs to the section plane. The upper height of $C$ is exactly $\delta(\ell)$ on this interval. Membership of $p\in\ell$ in $I(\ell)$ is open in incident pairs $(p,\ell)$ where $\delta>0$, since it says $\delta(\ell)p-b(\ell)\in D$.

Consequently $\delta$ is locally constant wherever positive. To see this, fix $\ell_0$ there and choose distinct $p_1,p_2\in I(\ell_0)$. For any nearby $\ell'$, let $p'_2$ be the orthogonal projection of $p_2$ onto $\ell'$ and take $\ell''$ through $p_1,p'_2$. Then $\ell''$ is close to $\ell_0$, and the openness just noted puts $p_1$ in both $I(\ell_0),I(\ell'')$ and $p'_2$ in both $I(\ell''),I(\ell')$. The upper heights at these points force $\delta(\ell')=\delta(\ell'')=\delta(\ell_0)$. The line space meeting $D$ is connected as the image of $D\times S^1$, so the nonempty set $\{\delta=\lambda\}$, open and closed in it, is everything. This proves (10).

## 7. A local line-integral contradiction

Write $a=\lambda-1>0$, and choose $0<s<a$ with $s\ne a/2$. For $r>0$ set $D_r=\{x:r(x,1)\in C\}$, compact subsets of the plane. On each $\ell$ meeting $D$, the section symmetry carries the horizontal slice of height $s$ to that of height $a-s$ and preserves length. Scaling from the ray chart to these slices thus gives

$$
s\,|\ell\cap D_s|=(a-s)\,|\ell\cap D_{a-s}|,
$$

with ordinary one-dimensional measure, whether or not these intersections are intervals. Hence the bounded compactly supported function

$$
F=s\mathbf1_{D_s}-(a-s)\mathbf1_{D_{a-s}}
$$

has zero integral on every line meeting $D$. Yet on $D$ it is the nonzero constant $2s-a$ by (9) and the radial segments.

For completeness this is impossible by the following elementary interior Radon observation. Translate the disk to have centre zero and radius $R$, and radially average $F$ about zero, obtaining the profile $f(r)$. Rotation averaging preserves the vanishing line integrals for distances $p<R$ by Fubini, and $f=c$ for $r<R$, where $c=2s-a$. Integrating along such a line gives

$$
0=c\sqrt{R^2-p^2}+\int_R^\infty f(r)(1-p^2/r^2)^{-1/2}\,dr .
$$

For $|p|<R$ expand the two series (uniformly on compact subintervals). At $p^{2j}$, $j\ge1$, the coefficients, after division by $\binom{2j}{j}/4^j$, give

$$
\int_R^\infty f(r)r^{-2j}\,dr
=\frac{cR^{1-2j}}{2j-1}=\int_R^\infty c\,r^{-2j}\,dr .
$$

Putting $t=1/r$ shows that $f(1/t)-c$ has all even moments zero on $[0,1/R]$. Polynomials in $t^2$ are dense in the continuous functions there, so $f=c$ almost everywhere on $[R,\infty)$. Compact support implies $c=0$, a contradiction.

This excludes the nonzero-moment branch of §3. Therefore there is a global centre of symmetry, completing the centre theorem and the translation theorem.
