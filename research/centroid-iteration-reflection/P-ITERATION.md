# Arbitrary iteration of the $p$-centroid bodies for $1\le p\le2$

Research draft. This is a companion to [*Global convergence of the centroid-body iteration*](ALL-BODIES.md) (abbreviated **Global**) and [*Iterating the centroid body with a single reflection*](PROOF.md) (**Reflection**). We use the stabilizer lemma of **Global** and the $p=1$ chord estimates of **Reflection**.

Let $K$ be a full-dimensional convex body in $\mathbb R^n$, $n\ge2$. Up to a scalar depending on normalizations, the $p$-centroid body is given by
$$
h_{\Gamma_p K}(u)^p=\frac{1}{|K|}\int_K |u\cdot x|^p\,dx.
$$

**Theorem.** For every sequence $p_j\in[1,2]$, put $K_0=K$ and $K_{j+1}=\Gamma_{p_j}K_j$. Then
$$
d_{\rm BM}(K_j,B_2^n)\ \longrightarrow\ 1
$$
in the multiplicative convention. In fact, after covariance normalization to $I/(n+2)$ the bodies converge in Hausdorff distance to $B_2^n$. In particular, if a nonempty finite composition in this range sends $K$ to a nonsingular linear image of itself, then $K$ is an origin-centered ellipsoid.

This extends the classical iteration problem ([AIM 2010, Problem 15](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=2)). [Reuter, Theorem 2](https://arxiv.org/pdf/2312.10574#page=2) gives local fixed-point rigidity for $1<p<\infty$ in dimensions $n\ge3$; his numbered Problem 1 is for $p=1$. The theorem here is global on the indicated interval, not a result for $p>2$. For the classical fixed-point case see also [Chen](https://hexagonmath.org/2611.00335v1); the relation of that work to the classical iteration argument is discussed in **Global**.

After the first step all bodies are origin symmetric. From now on assume this symmetry; the operations are linearly covariant, and their scalar normalizations will be immaterial.

## 1. Smoothing and reflected chords

On a full-dimensional Hausdorff limit, the map $(p,K)\mapsto \Gamma_p K$ gives $C^2$ convergence, including at $p=1$. To check this, write the defining integral using the radial function $\rho$ and spherical surface measure:
$$
\int_K |u\cdot x|^p\,dx
=\frac{1}{n+p}\int_{S^{n-1}} |u\cdot\theta|^p \rho(\theta)^{n+p}\,d\theta.
$$
At a unit vector $u$, the second derivative of the kernel for $p>1$ is $p(p-1)|u\cdot\theta|^{p-2}\theta\theta^t$. As $p\downarrow1$ the scalar factor converges weakly on the sphere to twice equatorial measure, by slicing in the coordinate $u\cdot\theta$. This includes the circle, where the endpoint singularities of the slice density are integrable. The distributional derivative gives the same formula at $p=1$. Local smooth rotations moving $u$ to a fixed pole give uniform convergence on compact charts, also after $m$ further derivatives when the input radial functions converge in $C^m$. Positive curvature follows for $p>1$ by strict Cauchy–Schwarz in the Hessian of the $p$th root on tangent directions; for $p=1$ use the equatorial formula. As in **Reflection**, §1, inversion of the smooth radial direction map of the inverse Gauss map passes this regularity and continuity to radial functions. Thus two iterations give $C^4$ convergence, also when the exponents vary and converge.

Suppose now that $K$ also has the symmetry $(x,y)\mapsto(-x,y)$ for $x\in\mathbb R$, $y\in\mathbb R^{n-1}$. Write
$$
K=\{(x,y):y\in D,\ |x|\le R(y)\},\qquad H(y)=-R(y)^2/2.
$$
Work after two steps, with $C^4$ positive-curvature bodies, so $R$ is even concave, zero on $\partial D$, and $H$ is $C^2$ up to the boundary, with convergence of its first two derivatives at converging points of converging bodies. This last assertion is proved in **Reflection**, §1, by writing the even squared gauge in the variables $(x^2,y)$.

For $1<p<2$ let $L=\Gamma_p K$, dropping the volume divisor for the computations, and write $h(z)=h_L(1,z)$, $y'=\nabla h(z)$, so $R_L(y')=h-z\cdot\nabla h$, $\nabla R_L(y')=-z$. These points cover the interior of $D_L$. Put
$$
s=x+z\cdot y,\quad w(s)=|s|^{p-2},\quad
W(s,y)=R(y)^2-(s-z\cdot y)^2,\quad \Omega=\{(s,y):y\in D,\ W>0\}
$$
with $W$ vanishing on the boundary of $\Omega$. Integrals in the next display are on $\Omega$ with measure $w(s)\,ds\,dy$:
$$
A=\int W,\quad m=\int s^2,\quad d_z=\frac{\int s y}{m},\quad
M=\int(y-s d_z)(y-s d_z)^t.
$$
Differentiation of the $p$-norm and integration by parts in $x$ give
$$
D^2h=(p-1)h^{1-p}M,\qquad
R_L(y')=h^{1-p}\int xs=\tfrac{p-1}{2}h^{1-p}A .
$$
For the last equality differentiate $s|s|^{p-2}$ against $R(y)^2-x^2$; the integrable singularity causes no boundary term at $s=0$. Consequently
$$
\boxed{D^2H_L(y')=\tfrac12 A M^{-1}-zz^t.}
\tag{1}
$$
The matrix $M$ is positive definite because the domain has interior. All Hessians of the squared half-chord are unchanged at corresponding points by an overall dilation.

### Entry into strict convexity

We show $D^2H_L$ is uniformly positive on $D_L$ for every such $K$, without a sign assumption on $D^2H$. Constants in this paragraph may depend on $p,K$. Write $z=t e$, $t>0$, $|e|=1$. We have
$$
A\asymp(1+t)^{p-2},\qquad \|M\|\lesssim(1+t)^{p-2},
\qquad |Mz|\lesssim(1+t)^{p-3}.
\tag{2}
$$
For the first two use the homogeneity of $w$ in the linear form $(1,z)$, an outer ball for the upper bounds, and a small inner ball where $W$ is bounded below for the lower bound. For the last, $Mz=-\int yx+(\int sx)(\int sy)/m$. For large $t$ change variables to $y_*=y+(x/t)e$, so $s=t e\cdot y_*$. The transformed domain is between $(1\pm C/t)K$ by the gauge triangle inequality, and its symmetric difference with $K$ has $|e\cdot y_*|^{p-2}dx\,dy_*$ measure $O(1/t)$ by homogeneity. On $K$ the integrands $y_*x$ and $(e\cdot y_*)x$ integrate to zero against this weight by reflection. Thus $\int yx=O(t^{p-3})$, $\int sx=O(t^{p-2})$, and directly $\int sy=O(t^{p-1})$, $m\asymp t^p$. Bounded $t$ causes no problem.

We next show
$$
A-2z^t Mz\ \gtrsim\ (1+t)^{p-4}.
\tag{3}
$$
Since $z^t Mz=\min_b\int(z\cdot y-bs)^2\le\int x^2$, it suffices to bound $A-2\int x^2$. Define, with $b\perp e$,
$$
F(x,\ell)=\int_{e^\perp}
\big(R(b+\ell e)^2-x^2\big)_+\,1_D(b+\ell e)\,db.
$$
It is compactly supported, Lipschitz (extend $R^2$ by zero), even in each variable and nonincreasing in $\ell\ge0$. Indeed it is $1/\pi$ times the slice volume in $(b,q)$ of the convex body
$x^2+|q|^2\le R(y)^2,\ y\in D$, $q\in\mathbb R^2$, at fixed $(x,\ell)$; use Brunn–Minkowski and symmetry. Directly,
$$
A-2\int x^2
=\int_{\mathbb R^2}\partial_x(xF(x,\ell))w(x+t\ell)\,dx\,d\ell
=\frac1t\int_{\mathbb R^2}xF_\ell(x,\ell) w(x+t\ell)\,dx\,d\ell .
$$
For the second identity change to $(x,\ell+x/t)$ and integrate the full $x$ derivative at fixed second coordinate; this never differentiates the singular weight. By the two symmetries the answer is
$$
\frac2t\int_{x,\ell>0}x(-F_\ell(x,\ell))
\big(w(t\ell-x)-w(t\ell+x)\big)\,dx\,d\ell .
$$
It is positive. More explicitly take $x\in[b_0,2b_0]$, $\ell\in[b_0,C_0]$, where $b_0>0$ is small and $C_0$ exceeds the outer radius. The integral of $-F_\ell$ over these $\ell$ is $F(x,b_0)$ bounded below by the inner ball. For large $t$ the weight difference there is at least a constant times $t^{p-3}$ by the mean value theorem. For bounded $t$, positivity together with continuity, including the value $A>0$ of $A-2z^tMz$ at $t=0$, suffices. This proves (3).

By (1) and the rank-one inverse formula the inverse Hessian is
$$
\frac2A\left(M+\frac{2Mzz^tM}{A-2z^tMz}\right).
$$
It is uniformly bounded by (2)–(3), with the Hessian positive definite. The lower bound therefore holds up to the boundary.

### Propagation and strict improvement

Suppose $P>0$ is constant and $D^2H\ge P$. We claim
$$
P\le D^2H_L(y')\le\frac{\int W D^2H}{A}.
\tag{4}
$$
For the upper bound put $\psi=-\nabla_y W/2=\nabla H+(z\cdot y-s)z$. Integration by parts in $y$ at fixed $s$ gives
$$
\int(y-s d_z)\psi^t=\frac A2 I,\qquad
\int\psi\psi^t=\frac12\int W(D^2H+zz^t)
$$
since $W$ vanishes on the section boundary. Take the Schur complement of the second-moment matrix of $(y-s d_z,\psi)$ and use (1).

For the lower bound set $B=P+zz^t$ and change to
$$
a=B^{1/2}(y-B^{-1}z s),\qquad
W=-|a|^2-\gamma s^2-V(y),
\quad V(y)=2H(y)-y^tP y,\quad \gamma=1-z^tB^{-1}z>0 .
$$
Here $V$ is even convex on $D$ and $y$ is linear in $(a,s)$. We show
$$
2\int aa^t\le A I.
\tag{5}
$$
It suffices to use the unweighted measure with any extra restriction $|s|\le r$ since $w(s)$ is a positive mixture of those indicators, and the change of variables has constant Jacobian. For any unit vector $v$ and $t>0$ the function
$$
J(\ell)=\int_{|s|\le r,\ b\in v^\perp}
(-t^2-|b|^2-\gamma s^2-V(y))_+\,1_D(y)\,db\,ds,\qquad
y=B^{-1/2}(\ell v+b)+B^{-1}z s,
$$
is even nonincreasing in $\ell\ge0$. It is a section volume of a centrally reflected convex set in the variables $(\ell,b,s)$ with an extra height coordinate between zero and the expression inside the positive part (reflection negates $(\ell,b,s)$ and fixes height). At $\ell=t$ take forward differences of $J$, retaining only $(b,s)$ for which $W>0$ there. Fatou's lemma gives
$$
\int_{\{|s|\le r,\ W>0,\ a=tv+b\}}\partial_{a,v}V(y)\,db\,ds\ \ge0 .
$$
Here $\partial_{a,v}$ differentiates in $a$ along $v$. To justify the lower bound on the difference quotients, $V$ is Lipschitz on $D$, and if a shifted point leaves $D$ compare first at its exit: there $W\le0$, so the expression with $t^2$ frozen is at most $(t+\eta)^2-t^2$ for a shift of size $\eta$. This supplies a uniform integrable lower bound on the retained bounded domain. Multiply by $t$, integrate with the reflected half, and obtain $\int (v\cdot a)\partial_{a,v} V(y)\ge0$. Integration by parts against $W$ in $a$ gives (5) for each slab and hence for the original weight. Since $M\le\int(y-B^{-1}zs)(y-B^{-1}zs)^t$ by least squares, (5) implies $2M\le A B^{-1}$, proving (4).

The same entry and propagation statements for $p=1$ are **Reflection**, §§2–3, with $s=0$ in the integrals. For $p=2$ the output is a block ellipsoid; alternatively the propagation proof works directly for weight one (take the full slab), while entry follows from the ellipsoid.

For clarity recall the consequence for
$$
b(K)=\min\{\beta\ge1:\ P\le D^2 H\le\beta P\text{ throughout }D
\text{ for some }P>0\}.
$$
It is continuous on the positive class above and invariant under block linear changes by **Reflection**, §4. It equals 1 precisely for block ellipsoids. By (4) it does not increase; it strictly decreases in two steps from any value above 1, **even with different exponents in the two steps**. Indeed normalize $P=I$, $\beta=b(K)$, and let $E=\ker(\beta I-D^2H_L(0))$. In (4) at $z=0$ the weight sees every interior $y$, so the input Hessian already equals $\beta I$ on $E$ throughout, with no mixed terms. Thus $E$ is proper, and the improved lower bound $\beta P_E+P_{E^\perp}$ propagates through both steps, with $P_E$ denoting orthogonal projection. For $L$ the upper bound on $E^\perp$ is strictly less than $\beta I$ in a neighborhood of zero. Every normalized weight $Ww/A$ of the next step assigns this neighborhood mass bounded below uniformly in $z$ for that fixed exponent. For $p>1$ integrate on a small ball in $(x,y)$ there, using homogeneity as in (2); for $p=1$ intersect a small centered $y$-ball with $|z\cdot y|\le c$ as in **Reflection**. Thus the second output has upper bound $\beta P_E+(\beta-\delta)P_{E^\perp}$ for some $\delta>0$, proving strict improvement.

We will apply this to recurrent bodies in the compact system below.

## 2. A determinant contraction uniform in the exponent

Use the notation of **Global**, §§1–2. In brief, $X$ has cone probability measure $\nu_K$ on $\partial K$ and $R_* X$ is uniform in $K$, with $R_*$ independent and density $nr^{n-1}$ on $(0,1)$. Write
$$
f_C^K(x)=\frac{n_x\cdot Cx}{n_x\cdot x},\quad C\in\mathfrak{sl}_n,
$$
where $n_x$ is the outer normal. At a boundary point of $L=\Gamma_p K$ with normal $u$ put
$$
Z=c_u |u\cdot X|,\qquad
\mathcal A f=\frac{n+p}{p}\int\left(\frac{Z^p}{\mathbb E Z^p}-1\right) f(X)\,d\nu_K(X).
$$
The positive scale $c_u$ is chosen below. Then $\mathcal A f_C^K=f_C^L$ by integrating the divergence of $|u\cdot x|^p Cx$ on $K$, or differentiating affine covariance, exactly as in **Global**, (1).

Normalize $\operatorname{Cov}(K)=I/(n+2)$. The image of these infinitesimal affine motions in $L^2(\nu_K)$ has dimension $P+Q$ where
$$
P=(n+2)(n-1)/2,\quad Q=n(n-1)/2-s_0,\quad T=n^2-1,
$$
and $s_0$ is the dimension of the stabilizer. The image $\mathcal R$ of skew matrices has dimension $Q$ and is orthogonal to constants and every quadratic form by the divergence identities of **Global**, §2.

### Moment comparison

Let $Z_0$ be $n$ times a $\mathrm{Beta}(1,n-1)$ variable independent of $R_*$. Put
$$
B_j=\mathbb E Z_0^j=\frac{n^j\Gamma(j+1)\Gamma(n)}{\Gamma(n+j)},\qquad
e_j=B_j-\mathbb E Z^j .
$$
Choose $c_u$ to give $e_p=0$. Then $(R_* Z)^p$ lies below $(R_* Z_0)^p$ in convex order. Indeed $R_*Z$ has a density which is the $(n-1)$st power of a nonnegative concave function on its supporting interval starting at zero, by Brunn–Minkowski. The comparison density is $(1-t/n)^{n-1}$ on $[0,n]$. The difference (actual minus comparison) has sign pattern $-,+,-$ or fewer crossings, by comparison of the roots; if the actual endpoint is beyond $n$ the positive interval reaches $n$. Passing to $p$th powers keeps the signs. Equal masses and means give the assertion by subtracting a secant line of any convex test through the crossing points (one crossing forces equality). In particular $e_{2p},e_2\ge0$.

Set
$$
D=\frac{(n+p)^2}{T p^2},\qquad
a_p=D(B_{2p}/B_p^2-1),\qquad
m_p=D\frac{(B_{p+2}/B_p-B_2)^2}{B_4-B_2^2},\qquad
b_p=a_p-m_p.
$$
For the comparison law, the residual from regressing $Z_0^p/B_p$ on $1,Z_0^2$ has mean square $b_p/D$. Its coefficients are
$$
l=\frac{B_{p+2}/B_p-B_2}{B_4-B_2^2},\qquad d=1-l B_2 .
$$
Both are nonnegative by monotonicity of $B_{j+2}/B_j$ for $0\le j\le2$. Put
$$
c_p=\frac{(p+2)^2(n+p+2)^2}{2p^2(4-p)(n+2p)(n+4)}.
$$
For the actual law,
$$
\mathbb E(Z^p/B_p-lZ^2-d)^2
\le b_p/D+(c_p-1)e_{2p}/B_p^2 .
\tag{6}
$$
In fact the exact difference from $b_p/D$ is
$$
-e_{2p}/B_p^2+2l e_{p+2}/B_p-l^2e_4-2ld e_2.
$$
The last term is nonpositive. For the others apply the convex-order comparison to the test which at $t^p$ has value
$$
c_p\frac{n+2p}{n}\frac{t^{2p}}{B_p^2}
-2l\frac{n+p+2}{n}\frac{t^{p+2}}{B_p}
+l^2\frac{n+4}{n}t^4.
$$
Its second derivative in $t^p$ is nonnegative, a square in $t^{2-p}$ by the choice of $c_p$. The factors $(n+j)/n$ undo the radial moments. This proves (6).

Consequently for some $\Delta\ge0$ we have
$$
\|\mathcal A\|_{\rm HS}^2=T a_p-\Delta,\qquad
\|\mathcal A|_{\mathcal R}\|_{\rm HS}^2\le T b_p+(c_p-1)\Delta.
\tag{7}
$$
Indeed $\Delta=TD\int e_{2p}/B_p^2\,d\nu_L$. Use the actual residual (6) in Bessel's inequality on $\mathcal R$, on which the constant and quadratic terms have no effect.

### Scalar estimates

Directly,
$$
m_p=\frac{(n+2)(n+3)(np+3n+2p+2)^2}
{4(n+1)(5n+6)(n+p+1)^2},\qquad
a_1=1,\quad b_1=\frac{n^2}{(n+2)(5n+6)} .
$$
The quantity $m_p$ is increasing in $p$, and $c_p$ is decreasing: the logarithmic derivatives of the two varying factors of $c_p$ are
$(p-2)(p+8)/(p(p+2)(4-p))$ and $2/(n+p+2)-2/(n+2p)$.
We need the uniform bound
$$
a_p\le 1+\tfrac58(m_p-m_1).
\tag{8}
$$

Here is an elementary verification. The ratio $G_n=B_{2p}/B_p^2$ obeys
$G_1=1$ and $G_{n+1}/G_n=(n+p)^2/[n(n+2p)]$ by the gamma recurrence. Define
$$
U_n=1+\frac{(n^2-1)p^2}{(n+p)^2}\left(1+\tfrac58(m_p-m_1)\right)
$$
using the rational expression for $m$ also at $n=1$. Then $U_1=1$. By direct expansion
$$
U_{n+1}-U_n\frac{(n+p)^2}{n(n+2p)}
=\frac{np^2(p-1)J(n,p)}
{32(n+2)(n+3)(n+2p)(5n+6)(5n+11)(n+p+1)^2(n+p+2)^2}.
$$
For a reproducible sign check the coefficients of $(1+t)^3 J(n,(1+2t)/(1+t))$ are shown below, with rows for $t^0,\ldots,t^3$ and columns for $n^0,\ldots,n^6$:
$$
\begin{pmatrix}
94320&276360&319960&189000&60280&9840&640\\
283272&807608&900715&509068&154578&23940&1475\\
247392&680952&720248&381592&107736&15440&880\\
49728&127264&117156&50624&10648&960&20
\end{pmatrix}.
$$
All are positive, proving $G_n\le U_n$ by induction for $1\le p<2$ and by continuity at 2. This is (8).

### Contraction

Let $J_{\rm aff}$ be the Gram determinant of the $\mathcal A$-images of an orthonormal basis of the affine tangent space. Choose the basis to include an orthonormal basis of $\mathcal R$. For $\alpha>\beta>0$ Hadamard's inequality and $\log x\le\log t-1+x/t$ at $\alpha$ and $\beta$ give, by (7), for $J_{\rm aff}>0$ (a zero determinant already gives contraction),
$$
\log J_{\rm aff}\le P(\log\alpha-1)+Q(\log\beta-1)
+\frac{T a_p-\Delta}{\alpha}
+\left(\frac1\beta-\frac1\alpha\right)(T b_p+(c_p-1)\Delta).
$$
Take
$$
\theta=\beta/\alpha=1-1/c_1=\frac13\left(1+\frac2{(n+3)^2}\right)\le\frac38.
$$
The coefficient of $\Delta$ is nonpositive, and
$$
a_p+(1/\theta-1)b_p=\frac{a_p-(1-\theta)m_p}{\theta}
\le 1+(1/\theta-1)b_1
$$
by (8) and $1-\theta\ge5/8$. Thus it suffices to bound
$$
P(\log\alpha-1)+Q(\log(\alpha\theta)-1)
+\frac{T}{\alpha}\big(1+(1/\theta-1)b_1\big).
\tag{9}
$$

Suppose $s_0\le n^2/8$. In dimensions $2,3,4$ take $\alpha=7/5$ and $Q\ge1,2,4$ respectively. The bounds $\log\alpha<0.337$ and $\log(\alpha\theta)<-0.685,-0.708,-0.722$ respectively give (9) strictly negative. For $n\ge5$ take $\alpha=8/5$, $Q\ge n(3n-4)/8$. Use
$\log\alpha<0.47001$ and $\log(\alpha\theta)<-0.6286+2/(n+3)^2$.
Writing $t=n-5$, the resulting upper bound is
$$
-\frac{720t^7+285399t^6+9928842t^5+142964269t^4+
1041406148t^3+3890529038t^2+6497843776t+2684902368}
{200000(t+8)^2(5t+31)(t^2+16t+66)}.
$$
The numerical log bounds follow for instance from the first eight terms of $2\sum_{j\ge0}v^{2j+1}/(2j+1)$ for $v=(x-1)/(x+1)$, with the geometric tail bound, and $\log(1+t)\le t$. We have proved $J_{\rm aff}\le\delta_n<1$ uniformly for every $p\in[1,2]$ in this stabilizer range.

## 3. Arbitrary sequences

Write $F_p$ for the map giving $\Gamma_p$ followed by covariance normalization. On the compact space of covariance-normalized origin-symmetric convex bodies (see **Global**, §5) cross the map with the one-sided shift:
$$
(K,(p_0,p_1,\ldots))\ \mapsto\ (F_{p_0}K,(p_1,p_2,\ldots)).
$$
The resulting map is continuous on a compact metric space. Consider a recurrent point and denote the successive bodies by $L_j$ with $L_0=K$. Along a returning sequence $L_{j_i}\to K$ convergence also holds in $C^4$: extract subsequences of the preceding two bodies and exponents and use §1. In particular $K$ is smooth to this order with positive curvature.

Orthogonal stabilizers are nested along the orbit by covariance, hence coincide by recurrence. Let $\mathfrak g$ denote the common Lie algebra, with dimension $s_0$. The Gram determinant of the $f_C^{L_j}$ for a fixed basis modulo $\mathfrak g$ is positive, and tends to its original value along the returning sequence. Its ratio at each step is exactly $J_{\rm aff}$ from §2: as in **Global**, §5, the tangent functions transform by conjugation under linear changes. The covariance-normalizing map commutes with the common stabilizer, so its conjugation has determinant one on the quotient because it fixes $\mathfrak g$ pointwise and has determinant one on $\mathfrak{sl}_n$. Thus $s_0\le n^2/8$ is impossible.

In the other case the stabilizer lemma of **Global**, Appendix, gives a hyperplane reflection common to the whole orbit. Choose it as the first-coordinate reflection. Normalizations are block linear. The recurrent body is in the positive chord class of §1: take limits of three preceding steps along the returns, with the same reflection throughout, using the first two for $C^4$ regularity and the third for entry. Thus $b$ is continuous at the recurrent body. Since it cannot increase and must return arbitrarily close to its initial value, the two-step strict improvement implies $b=1$. Covariance normalization now forces $K=B_2^n$.

It remains to check local attraction uniformly in $p$. As in **Global**, §6, for $\rho_K=1+f$ near the ball, covariance normalization implies the constant and degree-two harmonic projections of $f$ are $O_n(\|f\|_2^2)$ in every fixed norm. Scaling the output to fix the ball, the $p$th power of its support function at unit $u$ is
$$
\frac{\int |u\cdot v|^p(1+f(v))^{n+p}\,d\sigma(v)}
{\int |u\cdot v|^p\,d\sigma(v)\,\int(1+f(v))^n\,d\sigma(v)}
$$
for spherical probability $\sigma$. Expansion and taking the $p$th root give $1+\mathcal A_B f+O_n(\|f\|_2^2)$ in $C^1$ with $\mathcal A_B$ from §2 at the ball. This is uniform since the kernels and first derivatives are bounded and their integrals in the denominator are bounded below. As in **Global**, §6, the radial function has the same expansion in $C^0$, because the boundary point with normal $u$ is $h(u)u+\nabla_S h(u)$. The linear part has zero mean and a degree-two component of size $O_n(\|f\|_2^2)$, so the covariance correction is $I+O_n(\|f\|_2^2)$ and preserves this radial expansion.

Indeed, $\mathcal A_B$ acts by scalars on harmonic degrees by Funk–Hecke, annihilating the constant and odd degrees and acting by one on degree two by affine covariance. From (7)–(8), its squared Hilbert–Schmidt norm is at most $(41/32)T$, since $m_2=a_2=(5n+6)(n+2)/(4(n+1)(n+3))\le5/4$ and $m_1\ge4/5$. Degree two accounts for $P$. Every even degree at least four has dimension at least
$$
\frac{n(n-1)(n+1)(n+6)}{24}>\frac{41}{32}T-P.
$$
Thus the operator norm on those degrees is at most some $\gamma_n<1$, independently of $p$. It follows that
$$
\|\rho_{F_p K}-1\|_2\le\gamma_n\|f\|_2+O_n(\|f\|_2^2).
$$
Radial $L^2$ and Hausdorff topologies coincide on the compact normalized space. A fixed sufficiently small neighborhood is therefore attracted to the ball under every sequence.

Every nonempty compact forward limit set of the skew system contains a recurrent point, by taking a minimal nonempty compact forward-invariant subset. We proved its body coordinate must be the ball. Consequently every orbit enters the attracting neighborhood and converges in body coordinate to the ball. The covariance normalization of the raw iterate differs from the stepwise normalization by an orthogonal transformation, by linear covariance. This proves the claimed convergence. Finally if a finite composition returns a linear image of its input, repeating its exponents keeps the Banach–Mazur distance constant at those return times. The theorem forces that distance to be one; the input is origin symmetric by the return and hence is an origin-centered ellipsoid.

The optional [scalar replay](check-p-scalar.py) verifies the two rational polynomial expansions in Section 2.
