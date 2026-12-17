# Regular alternating high-edge ribbons in three dimensions

**Companion to the high-edge reduction.** Suppose $K=-K$ is a polytope of covariance $I$ satisfying $E_F(|x|^2-5)=0$ on every facet. Suppose its projection $P$ along a unit vertical axis is a regular $2m$-gon about zero, $m\ge3$ odd, with fibers over the cyclically indexed vertices equal to
\[
               [(-1)^i t-b,(-1)^i t+b],\qquad b>0,\ t\ge0.
\]
Assume also that the vertical facets over the sides of $P$ are centrally symmetric polygons. Then $|K|>24\sqrt3$, or equivalently $L_K<1/\sqrt{12}$. No restrictions on nonvertical cap facet types are needed. In the earlier high-edge reduction this leaves **irregular** cyclic polygons with nonzero alternating heights and odd $m\ge3$ untreated.

## 1. Absolute vertical moment versus the negative cap

Let $A=|P|$, let $r$ be the squared circumradius, and put $c=\cos(\pi/m)$. On $P$ with uniform expectation $E$ write $u(X)$ for the upper graph, so the lower graph is $-u(-X)$. Set $B=Eu$, $M=E|X|^2$, $N=E(u_-)^2$, where $u_-=\max(-u,0)$. By elementary triangle integration,
\[
 A=rm\sin(\pi/m),\qquad M=\frac{r(2+c)}6.
\]
As for a rectangle, projecting every nonvertical upper facet (constant Jacobian on each) and using its mean stationarity, and integrating horizontal moments on fibers, gives
\[
            Eu^2=5-M,\qquad E(|X|^2u)=2B,\qquad |K|=2AB .
\]
For the uniform point of $K$ with vertical coordinate $z$, integration of $|z|$ gives
\[
              E_K|z|=\frac{5-M-2N}{2B}.
\]
The marginal of $z$ is even unimodal and has variance one. Such a marginal is a mixture of uniform distributions on symmetric intervals by layer cake, with mean squared half-length three, hence $E_K|z|\le\sqrt3/2$. Thus it suffices that
\[
                      A(5-M-2N)>36.                               \tag{1}
\]

We record the geometric range
\[
                M\ge2,\qquad r\le\frac{60}{7+5c}.                 \tag{2}
\]
For the first bound, average $u$ over the symmetries of $P$, obtaining a nonnegative concave function $w$ (the central pair average is the half-width). Then $Ew=B$, $E(|X|^2 w)=2B$. Each sector from the origin to a side can be parametrized $X=\rho Y$ for $Y$ uniform on the side and $\rho$ independent with density $2\rho$ on $[0,1]$. The function $w(\rho Y)$ is decreasing in $\rho$ by even concavity, so the $\rho^2$ factor in the weighted moment contributes at most $1/2$ times the weighted mass along each ray. In the side variable the integrated weight is even concave about the midpoint by reflection symmetry. It therefore weights $|Y|^2$ no more than the uniform average does. This proves $E(|X|^2w)\le M Ew$. For the second bound, the vertical facet over a side has plane distance squared $r(1+c)/2$ and transverse squared half-length $r(1-c)/2$. As in the rectangle argument the centered horizontal second moment is at least one sixth this latter quantity by even concavity. Dropping the vertical moment in stationarity gives $5\ge r(7+5c)/12$.

## 2. The interpolating cap

Let $P_+$ be the convex hull of the alternate vertices of height $t+b$. Its complement in $P$ consists up to boundaries of the $m$ corner triangles $T$ over the opposite vertices. Their combined area fraction is $1-c$, since $P_+$ has area $Ac$. Define $f=1$ on $P_+$ and $f=1-2\lambda$ on each $T$, where $\lambda$ is the barycentric coordinate of its outer vertex. By concavity $u\ge b+t f$. Put $W=(f_-)^2$. The density of $\lambda$ in each triangle is $2(1-\lambda)$, giving
\[
        EW=(1-c)/24,\qquad N\le t^2(1-c)/24,\qquad
        t^2\le10-r .
\]
The last assertion follows from the isotropic radius bound applied at a high vertex.

If $m\ge5$, then $c\ge4/5$. By (2), $2\le M\le10(2+c)/(7+5c)\le28/11$, and $r\ge4$. Hence $2N\le1/10$. Also $A/M\ge25/4$, from the monotonicity of $\sin x/[x(2+\cos x)]$ on $(0,\pi/2]$ used in the prism argument; at $x=\pi/5$ use $\sin x>587/1000$, $\cos x<81/100$. Consequently
\[
        A(5-M-2N)\ge(25/4)M(49/10-M)>36
\]
by checking the endpoints of the indicated interval for $M$.

## 3. The regular hexagon

Here $c=1/2$, $A=3\sqrt3\,r/2$, $M=5r/12$, $24/5\le r\le120/19$. Suppose $|K|\le24\sqrt3$, so $B\le8/r$. We improve the bound on $N$ using the excess height
\[
                            v=u-t f .
\]
It is nonnegative and concave on each of the four cells $P_+,T_1,T_2,T_3$. In the outer triangles where $\lambda\ge1/2$ we have $|X|^2\ge9r/16$, since the inward base is at distance $\sqrt r/2$. Thus
\[
                  v\le\sqrt{10-9r/16}+\sqrt{10-r}<5
\]
by the radius estimate and $r\ge24/5$. Because $0\le t f_-\le5$, comparison of $(t f_- -v)_+^2$ with its linear chord in $v\in[0,5]$ gives
\[
                       N\le t^2(1/48-E(Wv)/5).                  \tag{3}
\]
Outside those half-triangles both sides of the pointwise inequality vanish.

On a triangle $T$ use coordinates $(X_1,X_2)$ with the outer vertex on the first axis. At fixed $\lambda$, $X_1=(1+\lambda)\sqrt r/2$ and $X_2$ is uniform on $[-(1-\lambda)\sqrt{3r}/2,(1-\lambda)\sqrt{3r}/2]$. Since the even part of $v$ in this interval is nonnegative even concave, the weighted $X_2^2$ average does not exceed the uniform one. It follows that
\[
 E_T(|X|^2 v)\le r E_T\left[\frac{1+\lambda^2}{2} v\right]
       \le r E_T[(19/30+2W)v].
\]
The second inequality is pointwise: for $\lambda\le1/2$ the coefficient on the left is at most $5/8$, and for $\lambda\ge1/2$ the difference of right and left is $(15\lambda-8)^2/30$. On the equilateral $P_+$ one also has $E_{P_+}(|X|^2v)\le (r/2)E_{P_+}v$, by averaging $v$ over the triangle rotations. The resulting concave function is maximized at zero, so radial averaging alone gives the factor $1/2$ as in (2), using $|Y|^2\le r$.

Now $Ef=2/3$ and $E(|X|^2f)=r/5$. Indeed $P_+$ occupies half the area; subtract the $2\lambda$ correction on the remaining half, using $E_T(|X|^2\lambda)=r E_T[\lambda(1+\lambda^2)/2]=13r/60$. Thus summing the weighted estimates gives
\[
   2B-rt/5=E(|X|^2v)
     \le r[(19/30)(B-2t/3)+2E(Wv)] .
\]
Substituting in (3), using $B\le8/r$ and $19/30>2/r$, yields
\[
 N\le t^2(C-t/45)\le300C^3,\qquad
 C=\frac1{48}+\frac4{5r}\left(\frac{19}{30}-\frac2r\right).
\]
The last bound is the cubic maximum over $t\ge0$. The quantity $C$ is increasing for $r\le120/19$. The following rational upper bounds on $300C^3$ follow by substituting right endpoints:
\[
\begin{array}{c|ccc}
r &[24/5,97/20]&[97/20,5]&[5,120/19]\\ \hline
N\le &113/2000&3/50&17/250
\end{array}
\]
On each interval with upper bound $n$ the expression $(1299/500)r(5-5r/12-2n)$ is concave and greater than $36$ at both endpoints by substitution. Since $3\sqrt3/2>1299/500$, this proves (1), the required contradiction.
