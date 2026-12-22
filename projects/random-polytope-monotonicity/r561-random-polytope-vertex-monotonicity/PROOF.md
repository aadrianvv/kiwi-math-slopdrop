# Strict monotonicity of the expected number of vertices in dimensions two and higher

**Theorem.** Let $K\subset\mathbb R^d$ be an arbitrary compact convex body with nonempty interior. Let $P_n$ be the convex hull of $n$ independent uniform points in $K$, and let $f_0$ count vertices. For $d\ge4$ and every integer $n\ge d+1$,
$$
\Delta_n:=\mathbb Ef_0(P_{n+1})-\mathbb Ef_0(P_n)
>
\sum_{j=2}^d 2^{j-n}\binom{n-j-1}{d-j}>0.
\tag{1}
$$
In particular, together with the known planar and three-dimensional cases, the expectation is strictly increasing for every $d\ge2$ and all sample sizes. For $1\le n\le d+1$ the sample is almost surely affinely independent so $f_0(P_n)=n$; in dimension one the answer is $\min(n,2)$.

**Question and prior work.** This answers the nondecrease question of V. H. Vu, [*Sharp concentration of random polytopes*, GAFA 15 (2005), §8.1 p. 1311](https://doi.org/10.1007/s00039-005-0541-8) ([full text](https://www.researchgate.net/publication/225714680_Sharp_concentration_of_random_polytopes)). See also [Devillers, Glisse, Goaoc, Moroz and Reitzner, introduction and Theorem 1](https://arxiv.org/pdf/1211.7020#page=5), who proved the planar assertion, and [Bárány, Fradelizi, Goaoc, Hubard and Rote, §2.4](https://ahl.centre-mersenne.org/item/10.5802/ahl.44.pdf#page=6), who asked it in contrast to failures for other distributions. The [earlier main-branch result, (2)–(3)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bf5420c06a19073eefddb28db46e9990d4a23128/results/discrete-geometry-and-tilings/r285-random-hull-affine-limits/PROOF.md) is eventual under its stated hypotheses, not for every body and sample size.

The proof is a dimensional extension of **Dror Aiger's** [December 2026 proof for $d=3$, §§3–6](https://arxiv.org/pdf/2612.05819). His three-dimensional result includes all face numbers, and his lower bound $(n-1)2^{2-n}$ is the $d=3$ value of the sum in (1). The empirical lift zonotope, folded differential test, radial cap reduction, slice coupling and cumulative-moment subsolution below are all adapted from that paper. We give the dimensional formulas and proofs, in particular the positive binomial remainder, the coupling via $(d-2)$-volume fibers, the dimension-dependent comparison constants and the uniform scalar estimate in §5. The last estimate for $d\ge4$ differs from the three-dimensional closing argument. We prove **vertex** monotonicity, not monotonicity of every entry of the $f$-vector for $d\ge4$, nor monotonicity under changes in $K$ or for general sampling laws.

## 1. Expected volume as a moment of cap centroids

Translate and rescale so $|K|=1$ and its centroid is 0. Write $V_n=\mathbb E|P_n|$ (thus $V_d=0$). Conditioning on all but one point gives Efron's formula $\mathbb E f_0(P_n)=n(1-V_{n-1})$, hence
$$
\Delta_n=1-(n+1)V_n+nV_{n-1}.
$$

For a unit vector $u$ and $0<w<1$ write $C=C(u,w)=K\cap\{z:u\cdot z\ge t(u,w)\}$ for the cap of volume $w$ and $b=b(u,w)$ for its centroid. The cut is unique since the cap volume is continuous and strictly decreasing between the extreme heights. The cut and centroid are jointly continuous by dominated convergence and uniqueness. Put
$$
B_w=\operatorname{conv}\{b(u,w):|u|=1\},\qquad
v(w)=|B_w|,\qquad q(w)=w^dv(w).
$$
The support function of $B_w$ is $h=h(u,w)=u\cdot b(u,w)$: the cap uniquely maximizes $\int_K (u\cdot z)g(z)\,dz$ over $0\le g\le1$ with integral $w$, up to null sets, by subtracting $t$ from $u\cdot z$. In particular $h>0$, by comparison with $g\equiv w$. Also $0\in\operatorname{int} B_w$ and $B_w\subset\operatorname{int} K$ by compactness and the positive volume of the caps. Complementation gives $wB_w=-(1-w)B_{1-w}$, so $q(w)=q(1-w)$.

The needed moment formula is
$$
V_n=(d+1)\binom n{d+1}\int_0^1(1-w)^{n-d-1}q(w)\,dw,\qquad n\ge d+1.
\tag{2}
$$
Here are details with both orientations counted explicitly. For $d$ independent points $X_1,\ldots,X_d$, their affine hyperplane has two oriented equations $u\cdot z=t$, $|u|=1$. Let $W=|K\cap\{z:u\cdot z>t\}|$ for the indicated orientation and $D=|\det(X_1,\ldots,X_d)|$. Almost surely $t\ne0$, and an independent sample is in general position. By the divergence theorem with field $z/d$, a facet contributes its signed pyramid volume $t$ times its area divided by $d$, equal to $\operatorname{sgn}(t)D/d!$ for these $d$ points. Conditioning on these points and requiring the remaining $n-d$ points to lie on the inner side yields
$$
V_n=\frac1{d!}\binom nd\,\mathbb E\sum_{\text{two orientations}}
\operatorname{sgn}(t)D(1-W)^{n-d}.
\tag{3}
$$

In $\mathbb R\times\mathbb R^d$ form $Z_N=\sum_{i=1}^N[0,(1,X_i)/N]$, $N\ge d+1$. Its support functions converge almost surely uniformly on the unit sphere to $(s,u)\mapsto\int_K(s+u\cdot z)_+\,dz$ by the strong law on a countable dense set and uniform Lipschitz continuity. This is the support function of the closure $Z$ of the convex set of pairs $(\int_K g,\int_K zg)$ with $0\le g\le1$. Its section at coordinate $w$ is $wB_w$: the cap pairs realize all the support values in that section, and even for a limit pair $(w,y)$ one has $u\cdot y\le tw+\int_K(u\cdot z-t)_+\,dz=wh(u,w)$. Thus Hausdorff convergence and boundedness give
$$
\lim_{N\to\infty}\mathbb E\int_{Z_N}(n-d)(1-w)^{n-d-1}\,dw\,dy
=(n-d)\int_0^1(1-w)^{n-d-1}q(w)\,dw.
$$
Indeed indicators converge off the null boundary of $Z$ and all sets lie in one bounded box.

For the left side use the divergence theorem on $Z_N$ with field $(-(1-w)^{n-d},0)$. Its facets correspond to $d$ generators and either orientation of their hyperplane, with outward normal proportional to $(-t,u)$. Indeed the exposed face fixes the coefficients of all generators with nonzero normal product to 1 or 0 according to its sign, leaving the others free; precisely $d$ independent free generators are needed, and no $d+1$ have zero product. The projected $d$-volume element of such a facet in the $y$ variables is $D N^{-d}\,da$ for free coefficients $a\in[0,1]^d$. The flux contribution is
$$
\operatorname{sgn}(t) D N^{-d}\int_{[0,1]^d}
\left(1-\frac{J+\sum a_i}{N}\right)^{n-d}da,
$$
where $J$ counts the other points strictly above the cut. Given the chosen points $J$ has binomial law $(N-d,W)$, so the conditional mean of the integral tends to $(1-W)^{n-d}$. Summing, using bounded convergence and $N^{-d}\binom Nd\to1/d!$, the limit is $V_n/\binom nd$ by (3). This proves (2).

## 2. The folded differential test

For fixed $u$, $\partial_w(wh)=t$: the increment of the integral over nested caps divided by the volume increment lies between the two cut heights. Thus $w\partial_wh=t-h$ continuously. Each support point of $B_w$ has a unique outer unit normal. Indeed the maximizing cap is unique, and distinct unit normals give different caps modulo null sets since their cuts cross the interior of $K$.

Let $\rho=\rho(w,e)>0$ denote the radial function of $B_w$ in direction $e$. It is the minimum of $h(u,w)/(u\cdot e)$ over $u\cdot e>0$, with unique minimizer the outer normal at $\rho e=b(u,w)$. The minimizer varies continuously: locally the denominators at minimizers stay bounded away from zero by positivity and compactness, so the assertion follows by subsequences and uniqueness. Bounding a difference quotient of the minimum by evaluation at the old and new minimizing normals gives $w\partial_w\rho=\rho(t/h-1)$ continuously. Hence $v$ is $C^1$ and, with spherical area measure $d\sigma$,
$$
Q(w):=v(w)-wv'(w)=\frac1d\int_{S^{d-1}}\rho^d(d+1-dt/h)\,d\sigma(e).
\tag{4}
$$

We show that $Q(w)<1$ on $0<w\le1/2$ suffices. Put $m=n-d-1\ge0$, $A_n=(d+1)\binom n{d+1}$ and
$$
G(w)=w^{d+2}(1-w)^m+w^{n+1}-\frac mn w^n,
\qquad \mathcal K(w)=G(w)/w^2.
$$
By (2), symmetry of $q$ and differentiation of $G$,
$$
(n+1)V_n-nV_{n-1}
=A_n\int_0^{1/2}G'(w)\frac{v(w)}w\,dw.
$$
Indeed $G'/w^{d+1}=(n+1)((1-w)^m+w^m)-m((1-w)^{m-1}+w^{m-1})$; for $m=0$ omit the last term and use $V_d=0$. For $m=0$ one has $\mathcal K=2w^d$, and for $m\ge1$,
$$
\mathcal K=w^d(1-w)((1-w)^{m-1}-w^{m-1})+\frac{d+1}{n}w^{n-2}>0
\qquad(0<w\le1/2).
$$
At $1/2$, $q'=0$ gives $Q=(d+1)v$ and $G=(d+1)/(n2^n)$. At zero $Gv/w$ tends to zero by $v\le1$. Integrating by parts, using $(v/w)'=-Q/w^2$, gives
$$
\Delta_n=1-A_n\left(\frac{Q(1/2)}{n2^{n-1}}+
\int_0^{1/2}\mathcal K(w)Q(w)\,dw\right).
$$
All endpoint integrations follow by first cutting off at $\varepsilon>0$; $Q\ge0$ by (4) and $h>t$. Replacing $Q$ by 1 gives a strict lower bound. Since $1/A_n=\int_0^1 w^d(1-w)^m\,dw$, that bound is
$$
A_n\left(\int_0^{1/2}
\left[w^m(1-w)^d-w^{n-1}+\frac mn w^{n-2}\right]dw-\frac1{n2^{n-1}}\right).
$$
Expand $(1-w)^d=(w+(1-2w))^d$. The $j=0$ term cancels $w^{n-1}$ and the $j=1$ term together with $(m/n)w^{n-2}$ integrates to $1/(n2^{n-1})$. Each $j\ge2$ contributes
$$
A_n\binom dj\int_0^{1/2} w^{n-1-j}(1-2w)^j\,dw
=2^{j-n}\binom{n-j-1}{d-j},
$$
proving the asserted reduction.

## 3. Two linear coordinates and a slice inequality

Fix $w\le1/2$ positive and a ray $e$. Use $b=\rho e$, $t,h,u$ from (4). Write $z_*=\rho_K(e)e$, $x=\rho/\rho_K(e)\in(0,1)$ and $\delta=1-x$. Transform the body to $L=z_*-K$. With any outward unit normal $\nu$ to $K$ at $z_*$ set
$$
U(y)=\frac{u\cdot y}{u\cdot z_*},\quad
V(y)=\frac{\nu\cdot y}{\nu\cdot z_*},\quad
\tau=1-\frac{xt}{h},\quad \eta=\tau-\delta=x(1-t/h)>0.
$$
The denominators are positive, $V\ge0$ on $L$, and $U,V$ both have mean 1 on $L$ and mean $\delta$ on its volume-$w$ portion $\{U\le\tau\}$, because the two centroids are $z_*$ and $\delta z_*$. In particular their common mean on $\{U>\tau\}$ is
$$
\gamma=\delta+\frac{x}{1-w}>\tau.
$$
It suffices to prove
$$
\eta<\frac{1-x^d}{d x^{d-1}}.
\tag{5}
$$
Indeed then $\rho^d(d+1-dt/h)=\rho_K(e)^d(x^d+d x^{d-1}\eta)<\rho_K(e)^d$, and integration gives $Q(w)<|K|=1$.

On the interior $I=(a,b_1)$ of the range of $U$ let $f(s)^{d-1}$ be the slice density of $U$ under volume on $L$, $m(s)$ the slice mean of $V$, and $M(s)=m(s)f(s)^{d-1}$. For $s_\lambda=(1-\lambda)s_0+\lambda s_1$ we will use
$$
M(s_\lambda)\ge
\big((1-\lambda)f(s_0)+\lambda f(s_1)\big)^{d-1}
\big((1-\lambda)m(s_0)+\lambda m(s_1)\big).
\tag{6}
$$
Here $f$ is positive and concave by Brunn–Minkowski for the slices. To see (6), choose linear coordinates $(s,r,z)$ with $s=U$, $z\in\mathbb R^{d-2}$ and $V=c_0s+c_1r$, also possible when $U,V$ are proportional. Let $\ell_s(r)$ be the fiber volume in $z$ multiplied by the constant coordinate Jacobian. Its integral over $r$ is $f(s)^{d-1}$. The function $\ell^{1/(d-2)}$ is concave on the projection by Brunn–Minkowski, positive and continuous on its interior.

Write $r_i(p)$ for the quantile of the normalized fiber density at $s_i$, $0<p<1$. Put $\ell_i=\ell_{s_i}(r_i(p))$, so $r_i'=f(s_i)^{d-1}/\ell_i$, and $r_\lambda=(1-\lambda)r_0+\lambda r_1$. Concavity followed by weighted Hölder with exponents $(d-1)/(d-2)$ and $d-1$ gives
$$
\ell_{s_\lambda}(r_\lambda)r_\lambda'
\ge \big((1-\lambda)\ell_0^{1/(d-2)}+\lambda\ell_1^{1/(d-2)}\big)^{d-2}
  ((1-\lambda)r_0'+\lambda r_1')
\ge\big((1-\lambda)f(s_0)+\lambda f(s_1)\big)^{d-1}.
$$
Integrate after multiplying by the nonnegative $c_0s_\lambda+c_1r_\lambda$, using the increasing substitution $r=r_\lambda(p)$. The image can only omit nonnegative contributions, and the integrated linear factor is the interpolation of the means. This proves (6). Also $M$ is continuous: (6) gives $M(s_\lambda)\ge(1-\lambda)^d M(s_0)$, applicable in both directions near any interior point using fixed bounding points on either side.

## 4. The dimensional cumulative-moment comparison

Put
$$
A(s)=\int_a^s f^{d-1},\quad B(s)=\int_a^s A,\quad
\theta=B/A,\quad N(s)=\int_a^s M,\quad
r=w^{1/d},\quad q_0=(1-w)^{1/d}.
$$
Thus $A(\tau)=w$, $B(\tau)=w\eta$, $N(\tau)=w\delta$. We first record three bounds, with $F=\sup_{a<s\le\tau}f(s)$:
$$
\frac1{1-w}\int_\tau^{b_1} f^d\ge \frac{d}{d+1}q_0 F,\qquad
\theta'\ge\frac1{d+1},\qquad
\frac{x}{\eta}\ge\frac{d(1-r)}{r}.
\tag{7}
$$
Indeed $g=A^{1/d}$ and $k=(1-A)^{1/d}$ are concave directly by Brunn–Minkowski applied to the two families of truncated bodies, and are $C^1$ on $I$. For $a<s\le\tau\le t'<b_1$,
$$
\frac{f(t')^{d-1}}{d k(t')^{d-1}}
=-k'(t')\ge-k'(s)\ge f(s)^{d-1}/d .
$$
Hence $f(t')\ge F k(t')$, giving the first inequality by integrating against $dA$. For the second, bound $g$ on $[a,s]$ by its tangent at $s$ and extend the integral of the tangent's $d$-th power to its zero on the left:
$$
B(s)\le\frac{g(s)^{d+1}}{(d+1)g'(s)}
=\frac{d A(s)^2}{(d+1) f(s)^{d-1}}.
$$
Differentiation of $\theta$ now proves the bound. For the third, integrate $1-A$ to the right of $\tau$, bounding $g$ from above by its tangent until that tangent reaches 1. This gives
$$
(1-w)(\gamma-\tau)\ge
\frac{d-(d+1)r+r^{d+1}}{(d+1)g'(\tau)}.
$$
As $w\eta=B(\tau)\le wr/((d+1)g'(\tau))$, adding $(1-w)\eta$ gives $x=(1-w)(\gamma-\delta)\ge d\eta(1-r)/r$.

We next prove
$$
\frac{\gamma}{\delta}-\frac{\gamma-\tau}{\eta}
<c,\qquad c=d+1-\frac{d(d-1)}{d+2}q_0 .
\tag{8}
$$
Fix $a<s_0<s\le\tau<t'<b_1$. Apply (6) at $(1-\lambda)\xi+\lambda t'$ for $\xi\in[s_0,s]$, subtract $M(\xi)$, divide by $\lambda$, integrate and take $\lambda\downarrow0$. On the left an affine change of variables gives
$$
(t'-s)M(s)-(t'-s_0)M(s_0)+\int_{s_0}^s M(\xi)\,d\xi.
$$
On the right the polynomial expansion is uniform on this compact interval, with limit the integral of
$$
\left((d-1)\frac{f(t')}{f(\xi)}-d\right)M(\xi)
+ m(t')f(\xi)^{d-1}.
$$
Discard the nonpositive term on the left, use $f(\xi)\le F$, and send $s_0\downarrow a$. We obtain
$$
(t'-s)M(s)+\left(d+1-(d-1)\frac{f(t')}{F}\right)N(s)
\ge m(t')A(s).
$$
Average against $dA(t')/(1-w)$ on $(\tau,b_1)$ and use (7) and the two bulk means:
$$
Y N'+\alpha N\ge \gamma A,\qquad
Y=\gamma-s>0,\qquad \alpha=d+1-\frac{d(d-1)}{d+1}q_0.
$$

Adapt Aiger's subsolution as $\widetilde N=\gamma B/D_0$, $D_0=Y+c\theta$. We have $c=(d+1)(1+\alpha)/(d+2)>\alpha$. Direct differentiation gives
$$
\frac{D_0^2}{\gamma}\big(Y\widetilde N'+\alpha\widetilde N-\gamma A\big)
=B\big((\alpha-c)D_0+Y-cY\theta'\big)<0
$$
since $\alpha-c+1-c/(d+1)=0$ and $c(\alpha-c)\theta<0$. Therefore $Y^{-\alpha}(N-\widetilde N)$ has positive derivative and limit zero at $a$. Evaluating at $\tau$ yields $w\delta>\gamma w\eta/(\gamma-\tau+c\eta)$, which is (8).

## 5. Closing the inequality for all $d\ge4$

Suppose (5) fails. By (7),
$$
\frac{1-x^d}{d x^d}\le\frac{\eta}{x}\le\frac r{d(1-r)},
\quad\text{so}\quad
w\ge(1-x^d)^d,\quad x^d\ge1-2^{-1/d}.
\tag{9}
$$
On the other hand
$$
\frac{\gamma}{\delta}-\frac{\gamma-\tau}{\eta}
=2+\frac{x}{1-w}\left(\frac1\delta-\frac1\eta\right)
\ge 2+\frac{F_d(x)}{1-w},\qquad
F_d(x)=\frac{x}{1-x}-\frac{d x^d}{1-x^d}.
$$
Thus (8) requires
$$
F_d(x)< H_d(q_0),\qquad
H_d(q)=(d-1)q^d\left(1-\frac d{d+2}q\right).
\tag{10}
$$
We rule this out. $H_d$ is increasing on $[0,1]$, with $H_d(1)=2(d-1)/(d+2)$. Also $F_d(x)$ is the mean of the integers $0,\ldots,d-1$ with weights $1,x,\ldots,x^{d-1}$. Thus it increases in $d$ and $x$ (the derivative in $\log x$ is the variance).

* For $d=4$, (9) gives $x>3/5$ since $(1-(3/5)^4)^4>1/2$. If $x\ge2/3$, then $F_4(x)\ge66/65>1$. Otherwise $w>(1-(2/3)^4)^4>2/5$, so $H_4(q_0)<H_4((3/5)^{1/4})<21/25$ using $(3/5)^{1/4}>4/5$. But $F_4(3/5)>9/10$.
* For $d=5$, $(1-(13/20)^5)^5>1/2$ implies $x>13/20$ by (9), and $F_5(13/20)>8/7$.
* For $6\le d\le8$, (9) gives $x^d\ge1/(2d)$ by the tangent bound for $s^{1/d}$ at 1. Hence $x>33/50$ since $2d(33/50)^d<1$ at $d=6$ and decreases thereafter. Now $F_6(33/50)>7/5\ge H_d(1)$.
* For $d\ge9$, similarly $2d(18/25)^d<1$ from $d=9$ onwards, so $x>18/25$ and $F_9(18/25)>2>H_d(1)$.

All these comparisons are rational after clearing the indicated powers. This contradicts (10), proving (5), hence (1) by §§2–3.

## Reviewed companion from the December campaign

Complete monotonicity of normalized expected vertex gains is genuinely distinct from incumbent sharp unnormalized one-point bounds and strict monotonicity. Cold proof PASS conditional on companion cap-body ray estimates (11),(12): checks finite geometric-law log derivative, all-mass scalar inequality, Brunn–Minkowski survival convex-order comparison, strict positive Hausdorff moment density and boundary integration; polynomial lower bound algebra checks. Prior Aiger Dec 2026 cap strategy explicitly credited. No all-face or unnormalized complete monotonicity claim. See [sylvester-vertices-complete](supporting/sylvester-vertices-complete.md); [sylvester-vertices](supporting/sylvester-vertices.md).
