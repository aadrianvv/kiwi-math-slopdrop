# The smallest probability of a four-vertex hull among five uniform planar points

Let $K$ be a planar convex body of positive area $A_0$. Sample five independent uniform points in $K$; let $p_4$ denote the probability that their hull has exactly four vertices. Put $M_j=\mathbb E[D^j]$, where $D$ is the area of the triangle of the first three points divided by $A_0$.

**Theorem.** For every such $K$,
\[
  \boxed{\quad p_4\ \ge\ \frac{65}{12\pi^2},\qquad
            M_1-2M_2\ \ge\ \frac{13}{24\pi^2}.\quad}
\]
Equality holds exactly for ellipses. In fact $M_1-2M_2$ is convex under every parallel chord translation that maintains convexity, not just under a one-hinge slide. Its curvature is strictly positive for every nonaffine translation speed if $K$ is not a triangle or quadrilateral (speeds are understood almost everywhere).

The companion upper bound is $p_4\le5/9$, with all triangles and quadrilaterals and only those attaining it. The five-point identity and the values on quadrilaterals and on the disk are not the novelty here. The [companion upper bound](sylvester-five-planar.md) and this minimum give the full attainable interval, by continuity along Minkowski interpolation between a disk and a triangle. [Marckert and Rahmani, *Around Sylvester’s question in the plane*](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/mtk.12110) proved sharp disk and triangle bounds for the probability that **all five** points are vertices, which is (1-10(M_1-M_2)). That is a different functional and does not give the intermediate hull-size extrema here. The inequality for the difference does not follow from minimizing the two moments separately.

The counting identity $p_4=10(M_1-2M_2)$ follows since a triangular hull has probability $10M_2$ and the expected number of interior labels is $5$ times the expected relative area of a four-point hull, i.e. $10M_1$. For the last equality, the four triangle areas of four points in general position sum to twice the hull area.

## 1. Exact reduction to a weighted Poincaré inequality

Use coordinates $(x,Y)$ with horizontal mean zero. Let $c(x)$ be the vertical chord length on the projection interval $[l,r]$ and $w=c/A_0$ its probability density; $w$ is concave and positive on $(l,r)$. Write $v=\int x^2 w(x)\,dx$. Translate the vertical chords by $t\beta(x)$, with bounded measurable speed $\beta$, along an interval of parameters giving convex bodies. Put $\mathcal F=M_1-2M_2$ and
\[
  \mathcal H(\beta)=\frac{A_0^2}6\mathcal F''.
\]
Both moments are quadratic along this path. In fact, for ordered abscissae $x<y<z$ put
\[
   \beta[x,y,z]=\beta(y)-\frac{z-y}{z-x}\beta(x)-\frac{y-x}{z-x}\beta(z).
\]
Convexity puts every interpolant of two outside heights in the middle chord. For a uniform height $Y$ on an interval of length $c$ and any point $a$ of the interval,
$\mathbb E|Y-a|=c/6+\mathbb E(Y-a)^2/c$. The triangle area equals $(z-x)/2$ times the absolute middle-height residual. The conditional squared residual has second derivative $2\beta[x,y,z]^2$; the sorted density is $6w(x)w(y)w(z)$. Thus
\[
 \mathcal H(\beta)=\int_{x<y<z}w(x)w(z)(z-x)
               \big[1-(z-x)w(y)\big]\beta[x,y,z]^2\,dx\,dy\,dz.    \tag{1}
\]
We prove nonnegativity for every bounded speed, without an admissibility requirement in this quadratic form.

Subtract an affine speed so that $\int w\beta=\int xw\beta=0$. Define
\[
 F(x)=\int_l^x w\beta,\qquad m(x)=\int_x^r t w(t)\,dt,\qquad
 \tau=\frac m w,\qquad C=\tau+\frac{x^2-2v}{3}.
\]
Then $m>0$ in the interior, $m'=-xw$, $\int m=v$, $F(l)=F(r)=0$ and $\int F=0$.

The negative term in (1) is minus the Gram determinant of $1,x,\beta$ in $L^2(w)$, hence $-v\int w\beta^2$: integrate the squared determinant on ordered triples, or expand over all triples and divide by $3!$. In the positive term the middle diagonal gives $\int m\beta^2$, the two outer diagonals give $\frac13\int w(x)(v+x^2)\beta(x)^2\,dx$, and the outer cross term vanishes since it is
$\frac16\iint w(x)w(z)(z-x)^2\beta(x)\beta(z)\,dx\,dz$.
The remaining cross terms give $2\int x\beta(x)F(x)\,dx$, using
$\int (x-y)_+w(y)\,dy-\int(y-x)_+w(y)\,dy=x$.
Integration by parts gives
\[
   \mathcal H=\int (C/w)F'^2-\int (x/w)'F^2 .
\]
Now set $G=F/m$. Since $-((C/w)m')'=(x/w)'m-2v/3$, another integration by parts gives
\[
 \boxed{\quad\mathcal H=\int T G'^2-\frac{2v}3\int m G^2,\qquad
         T=Cm^2/w,\qquad\int mG=0.\quad}                           \tag{2}
\]
All these calculations apply on compact interior intervals and pass to the endpoints. For example near $l<0$, $m$ is comparable to $\int_l^x w$, $F=O(m)$, and $m/w=O(x-l)$, the latter since $w(y)\le w(x)(r-y)/(r-x)$ for $y<x$. Reflect at the other end. Thus $G$ is bounded and locally absolutely continuous, $(x/w)F^2$ and $(C/w)m'mG^2$ tend to zero, and $T G'^2=Cw(\beta+xG)^2$ is integrable. The terms involving $w'$ are also absolutely integrable, by boundedness of $\tau$ and finite variation of the bounded concave density.

## 2. A Schur test and virtual side lengths

Use the functions
\[
\begin{array}{ll}
 P=\int_l^x w,\quad Q=\int_x^r w,  & A=\int_l^x (x-t)w(t)\,dt=m+xP,\\
 M=\int_l^x m,\quad N=\int_x^r m,  & B=\int_x^r(t-x)w(t)\,dt=m-xQ,\\
 a=-M/A,\qquad b=N/B. &
\end{array}
\]
Thus $A-B=x$, $AQ+BP=m$, $P+Q=1$, $M+N=v$. Both $A,B$ are positive on the interior. Define
\[
 K(x,y)=\frac{M(\min(x,y))N(\max(x,y))}{v},\quad
 h=\frac{w^4}{m^2},\qquad U=w^3.
\]
We claim that, writing $(Kh)(x)=\int_l^r K(x,y)h(y)\,dy$,
\[
                           T h\ \ge\ \frac{2v}{3}Kh.              \tag{3}
\]
This implies (2) is nonnegative: write $\int mG^2$ as
$v^{-1}\int_{x<y}m(x)m(y)(G(y)-G(x))^2\,dx\,dy$. On each such interval apply Cauchy–Schwarz in the form
\[
  (G(y)-G(x))^2\le
       \left(\int_x^y h\right)\left(\int_x^y G'^2/h\right).
\]
Tonelli then gives $\int mG^2\le\int (Kh)G'^2/h$. No integrability of $h$ at the endpoints is required. Equality forces $G'=k h$ almost everywhere with a common constant $k$: the equality condition holds on almost every interior interval, hence on an exhausting nested sequence of such intervals. If (3) is strict on a set of positive measure, this forces $k=0$, so $G=0$ by centering, and the original speed was affine.

For each interior $x$ let $d,e$ be the positive numbers defined by
\[
         d-e=3x,\qquad de=6\tau,\qquad \ell=x-d,\quad u=x+e.
\]
In particular $\ell<0<u$, $3\tau+x^2=-\ell u/2$. These are local quantities, not necessarily the actual endpoints. The following bounds will be used:
\[
  P\ge wd/2=3m/e,\quad Q\ge we/2=3m/d,\quad
  -1/e\le \rho:=w'/w\le1/d\ \text{a.e.},\quad
  a+u/2\ge0,\quad -b-\ell/2\ge0.                                  \tag{4}
\]

Here are the elementary one-sided details. For a nonnegative concave density $f$ on $[0,s]$, positive inside and zero beyond, with moments $I_j=\int_0^s t^jf(t)\,dt$ and $f(0)>0$, one has
\[
  I_1\le 2 I_0^2/(3f(0)),\qquad I_2\le 3I_1^2/(2I_0).
\]
For the first, compare to the decreasing linear tent of height $f(0)$ and length $2 I_0/f(0)\ge s$ by concavity. The difference has at most one sign change from positive to negative and zero mass. For the second, the tent of mass $I_0$ and length $3I_1/I_0$ also extends at least to $s$ because $f(t)/(s-t)$ is increasing, so the mean is at least $s/3$. It matches both mass and first moment; the positive set of the difference is an interval. Pair the difference with the quadratic vanishing at the ends of that interval. Both inequalities are strict unless the profile itself is a decreasing linear tent, up to endpoint values.

Apply the first bound to $f(t)=w(x-t)$, giving $m+xP=A\le 2P^2/(3w)$. Solving the quadratic yields $P\ge wd/2$. Reflect for $Q$. If $\rho>0$, the tangent line bounds $P\le w/(2\rho)$; the opposite sign is handled on the right. Also
\[
    a=x-\frac{\int_l^x (x-t)^2 w(t)\,dt}{A},\qquad
    x-a\le\frac{3A}{2P}\le d/2 .
\]
Here $A/P=x+m/P\le x+e/3=d/3$. Since $x-d/2=-u/2$, (4) follows by reflection. In particular $a+u/2$ is strictly positive unless the entire left profile from the cut is a decreasing linear tent toward $l$, and analogously on the right. We also have $0\le a',b'\le1/2$, since $a'=P(x-a)/A-1$ by differentiation and the one-sided moment bounds and Cauchy–Schwarz apply.

## 3. The integrated comparison

Set $L(x)=\int_l^x M(y)h(y)\,dy$, $R(x)=\int_x^r N(y)h(y)\,dy$. The key one-sided estimate is
\[
 L\ \le\ \frac{U A a'}{m}+\frac{U}{B}\left(a+\frac u2\right).        \tag{5}
\]
In particular both $L,R$ are finite at every interior point. To prove it, first use
\[
 M h=\left(\frac{U A a'}m\right)'
                  +a'\frac{P U-A U'}m.                             \tag{6}
\]
Indeed $Aa'=-m-aP$, so $(Aa')'=w(x-a)-a'P$ and
$(Aa'/m)'+a'P/m=Mw/m^2$. Next,
\[
 \left[\frac U B\left(a+\frac u2\right)\right]'
           -a'\frac{P U-A U'}m
  =\frac U B\left[
       \left(3\rho+\frac Q B\right)
       \left(a+\frac u2+a'\frac{AB}m\right)
             -\frac{d(1+e\rho)}{2(d+e)}\right].                    \tag{7}
\]
Here $u'=-d(1+e\rho)/(d+e)$ by differentiating $d-e=3x$ and $de=6m/w$. The identity also uses $m-PB=AQ$.

The bracket on the right is nonnegative. It is affine in $\rho$ with the other data held fixed, so by (4) check both endpoints.

* At $\rho=-1/e$, the last term vanishes, $Q/B\ge3/e$ by $dQ\ge3m$, and the other factor is nonnegative.
* At $\rho=1/d$, the term subtracted is $1/2$. Using $a'A=-m-aP$ and $a\ge-u/2$ gives
\[
 a+\frac u2+a'\frac{AB}m
       =\frac u2-B+\frac{a A Q}m
       \ \ge\ B\left(\frac{u P}{2m}-1\right).
\]
The resulting lower bound for the bracket is
\[
 \frac{(3B+dQ)(uP-2m)-dm}{2dm}
     =\frac{(eP-3m)\big[(d+2e)Q+6m\big]}{6dm}\ \ge\ 0 ,
\]
since $3B+dQ=3m+eQ$ and $3u=d+2e$.

The two terms on the right of (5) have nonnegative boundary limits (indeed zero) as $x\downarrow l$: $A/m\to0$, $B\to-l>0$, $a\to l$ and $u\to-2l$ since $\tau\to0$. Integrate (6)–(7) from interior points and pass to the limit to get (5). All differentiated functions in these calculations are locally absolutely continuous; no second derivative of the concave density is used.

By reflection $R\le UB b'/m+(U/A)(-b-\ell/2)$. Since
\[
   \frac{NAa'+MBb'}m=-v-ab
\]
by $Bb'=-m+bQ$, this yields
\[
\begin{split}
 3\left(Th-\frac{2v}3Kh\right)
    &=(3\tau+x^2-2v)U-2(NL+MR)\\
    &\ge U\left[3\tau+x^2+2ab
                -2b(a+u/2)+2a(-b-\ell/2)\right]\\
    &=2U(a+u/2)(-b-\ell/2)\ \ge\ 0.                                \tag{8}
\end{split}
\]
This proves (3). The proof needs the integrated comparison: a pointwise differential supersolution need not hold even for constant $w$.

For strictness, if no interior cut has both factors strictly positive, then at every cut one of the profiles is a linear tent toward its endpoint. The set of cuts giving such a left profile is an initial interval and that giving a right profile is a final interval. Continuity then forces a single affine profile vanishing at one tip, or two affine pieces meeting at one cut and vanishing at the two tips. In particular the width is piecewise affine, and on each piece the upper and negative lower endpoints of the chords are themselves affine since their sum is affine and each is concave. In the first case the body is a triangle; in the second the two zero tips and at most two other vertices give a triangle or quadrilateral. The chord endpoints of a compact convex body are continuous up to the ends by convexity and closedness. Consequently, if $K$ is neither, both factors are positive on an open interval. The strictness conclusion after (3) applies.

## 4. Global minimum and equality

For clarity, on the unit disk $M_2=3/(32\pi^2)$, by the general identity $M_2=3\det\operatorname{Cov}(X)/(2A_0^2)$ obtained by expanding the determinant square of three independent rows $(1,X)$. Also $M_1=35/(48\pi^2)$. One direct calculation uses $c(t)=2\sqrt{1-t^2}$ and writes the line of the first two points by its normal of angle in $[0,\pi)$ and signed offset $t$. The two coordinates on the line, say $s_1,s_2$, give Jacobian $|s_1-s_2|$ together with angle and offset (differentiate the two point parametrizations). Including the triangle area gives a second factor of $|s_1-s_2|$ and half the third point's distance. Integrating these coordinates gives
\[
  M_1=\frac{\pi}{12\pi^4}\int_{-1}^1\int_{-1}^1
                        c(t)^4 c(z)|t-z|\,dt\,dz.
\]
Indeed $\int_{-1}^1(1-t^2)^2|t-z|\,dt=1/3+z^2-z^4/3+z^6/15$, and under $c(z)/\pi$ the moments of orders $2,4,6$ are $1/4,1/8,5/64$. Hence $\mathcal F=13/(24\pi^2)<1/18$ on the disk.

A global minimum exists: in each body take a maximal-area inscribed triangle and map it by an affine transformation to a fixed triangle. Every point of the transformed body has all three barycentric coordinates bounded in absolute value by $1$ by maximality. The bodies lie in a common compact set and contain a fixed triangle, so Hausdorff compactness and continuity of the moments suffice. The minimum cannot occur on a triangle or quadrilateral since on those $\mathcal F=1/18$ by the companion result.

Center a minimizer and apply an invertible linear map giving covariance $I$. In any direction take vertical chords and their midpoint function $\beta(x)$. The bodies with the same widths and midpoint functions $t\beta$, $-1\le t\le1$, are convex by interpolating the upper and lower endpoint profiles of the body and its reflection. Their $\mathcal F$ is even and quadratic in $t$ by (1) and reflection. The strictness just proved forces $\beta$ affine, for otherwise $t=0$ would strictly improve on $t=1$. Since the mean and cross-covariance vanish, this affine function is identically zero. Thus the body is invariant under reflection in every line through the origin, hence is a disk. Affine invariance gives precisely the ellipses as minimizers.
