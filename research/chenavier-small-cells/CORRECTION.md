# The first correction to the lower tail of Poisson–Voronoi cell volume

Companion to [the volume proof](PROOF.md), 14 December 2026.
Research draft, not peer reviewed. The only results used from that proof
are the first-order simplex integral, the geometric bounds (5), (6), and
the identification of the typical cell and its density.

## 1. Statement

Use the unit-intensity nucleus Palm cell in dimension $d\ge3$. Put
$$
 p=d-1,\quad a=2/p,\quad q=1+a,\quad m=d+1,\qquad
 \ell(v)=\begin{cases}\log(1/v)&d=3,\\1&d>3.\end{cases}
$$
For a finite **strictly positive** constant $b_d$ one has
$$
 \begin{split}
 \Pr(V\le v)&=c_d v^m+b_d v^{d+q}\ell(v)+o(v^{d+q}\ell(v)),\\
 f_V(v)&=m c_d v^{m-1}+(d+q)b_d v^{d+q-1}\ell(v)
                    +o(v^{d+q-1}\ell(v)), \qquad v\downarrow0.       \tag{1}
 \end{split}
$$
Thus the errors at the typical-cell scale in the main proof cannot be
reduced in order, even after forgetting the number of facets, in these
dimensions. This conclusion does not follow just from the frequency of
nonsimplices: a signed cancellation has to be ruled out. The coefficient
will be given by a convergent integral. We make no corresponding assertion
about the scalar minimum in a large window.

## 2. Separating the nearest $d$ sites and the exterior process

At intensity $t>0$ the probability of volume at most $v$ is
$\Pr(V\le tv)$. We will vary $t$ near one to control the density without
differentiating an asymptotic equivalence.

Use ordered radial distances $r_1<\cdots<r_d$ and directions $U_i$ for
the nearest $d$ sites. Put $C_0=2^d d!$ and
$$
 L=\frac{C_0 v}{r_2\cdots r_d},\qquad
 \delta=(v/L^d)^{1/p},\qquad r_i=L\delta A_i .
$$
Then $\prod_{i=2}^d A_i=C_0$. The $A_i$ are uniquely determined by the
positive gaps $g_i=\log(r_{i+1}/r_i)$, $1\le i\le p$.
In coordinates divided by $L$, a successful cell (volume at most
$\delta^p$) has radius at most one, and the $(d+1)$-st site has
distance at most one, by (5) of the main proof. In particular we may
set the event to false if $\delta A_d>1$.

The first $p$ directions span a hyperplane $H$ off a null set.
Choose a measurable unit normal $n$ and write
$$
 U_d=\sqrt{1-\delta^2 B^2}\,w+\delta B n,\qquad
 w\in S(H),\quad B\in\mathbb R .
$$
Here $S(H)$ is the unit sphere of $H$. The last surface element equals
$\delta J_\delta(B)\,dB\,dS_H(w)$, where
$J_\delta(B)=(1-\delta^2 B^2)^{(d-3)/2}$ for $|\delta B|<1$ and
zero otherwise. Note that $0\le J_\delta\le1$. Let
$$
 d\nu=\frac1p\left(\prod_{i=1}^d A_i^d\right)
       \left(\prod_{i=1}^p dg_i\,dS(U_i)\right)dS_H(w)\,dB.
$$
Surface measures are unnormalized. The Lebesgue element for the $d$
ordered sites in the original units is
$$
     v^{d+q} L^{-dq} J_\delta(B)\,d\nu\,d\log L .                   \tag{2}
$$
Indeed the absolute Jacobian from $(\log r_i)$ to $(g_i,\log L)$ is
$p$. The product of the radial factors is
$(L\delta)^{d^2}\prod A_i^d$, and the last direction contributes one
more $\delta$. This gives (2) since $(d^2+1)/p=d+q$.

With the $d$ sites fixed at $\delta A_i U_i$ in the divided coordinates,
let $F_\delta(Y)$ be the indicator of both:
* $Y$ has no point closer than $\delta A_d$ to the origin;
* with the fixed sites and $Y$ the origin cell has volume at most
  $\delta^p$.

It is zero by convention if $\delta A_d>1$ or $|\delta B|\ge1$.
It depends only on $Y$ in the ball of radius two: on success every
effective site is within two and the nearest-site test is local;
conversely success for the restricted set persists. We use open or closed
balls interchangeably at null boundaries. For an independent Poisson
process $Y_h$ of intensity $h$ in that ball, define
$$
 P_\delta(h)=\mathbb E F_\delta(Y_h),\quad
 Q_\delta=\int_{|y|\le2}F_\delta(\{y\})\,dy,\quad
 D_\delta(h)=P_\delta(h)-h Q_\delta.
$$
The last subtraction is the one-additional-site term without any
exponential factor. In particular, for
$R(t,v)=\Pr(V\le tv)-c_d(tv)^m$ the exact identity is
$$
 R(t,v)=t^d v^{d+q}
 \int d\nu\int_0^\infty L^{-dq}J_\delta(B)D_\delta(tL^d)\,d\log L . \tag{3}
$$
For the first term, insert the ordered nearest $d$ sites with product
intensity $t^d$ and impose the absence of closer sites in $F_\delta$.
For the second, inserting an additional site of intensity $tL^d$ in
the divided coordinates counts each simplex tuple once in radial
order. No outside sites are used in this term. The first-order simplex
integral of the main proof is exactly $c_d(tv)^m$.

## 3. A uniform cancellation estimate, including derivatives

Let $\Delta$ be the $p$-dimensional absolute determinant in $H$ of
$U_1,\ldots,U_p$. Put
$$
 \omega=\min(1,(|B|\Delta)^{-p}).
$$
This is integrable against $\nu$. Integration in $B$ costs a constant
times $1/\Delta$. In Gram–Schmidt on these $p$ directions the
successive distances to the preceding span have finite inverse means
uniformly conditional on that span: the codimensions are at least two,
and a spherical tube of thickness $s$ about a subspace of codimension
$k$ has probability $O_d(s^k)$ (by spherical coordinates). Iteration
gives the assertion for $1/\Delta$. The radial gap factor is integrable
because $\prod_i A_i^d=C_0^d A_1^d$ and
$$
   p\log A_1=\log C_0-\sum_{i=1}^p(d-i)g_i.
$$

Uniformly over the parameters,
$$
 |D_\delta(h)|+|hD'_\delta(h)|
           \le C_d \omega\,\min(h^2,h).                              \tag{4}
$$
Here and below a prime denotes the derivative in intensity.
On success at least one point of $Y$ is necessary within a ball of
volume at most $C_d\omega$. Indeed, for the first $d$ directions,
the absolute determinant is $\delta |B|\Delta$, so their smallest
singular value is at least $c_d' \delta |B|\Delta$ by the bound on
the larger singular values. The cap argument of (6) in the main proof
gives $c\, s^d(\delta |B|\Delta)^p\le\delta^p$ for the nearest
additional distance $s$; we also have $s\le1$. Call the necessary ball
$E$, chosen inside the unit ball. Hence $Q_\delta\le C\omega$ and
$P_\delta(h)\le C h\omega e^{-h\kappa(\delta A_d)^d}$, where $\kappa$
is the volume of the unit ball: the necessary point must occur outside
the forbidden inner ball.

For $h\le1$, in the Poisson series the zero-point term vanishes, the
one-point term is $hQ_\delta e^{-h|B_2|}$, where $B_2$ denotes the ball
of radius two, and the remaining terms and their $h\,d/dh$ derivatives
are $O(\omega h^2)$. This follows by the union bound over the choice of
a point in $E$ for each term. For $h\ge1$ only the derivative of
$P_\delta$ needs attention. By differentiating the same series,
$$
 P_\delta'(h)=\int_{B_2}
     \mathbb E[F_\delta(Y_h\cup\{z\})-F_\delta(Y_h)]\,dz.
$$
Losses require $|z|<\delta A_d$ and previous success and contribute at
most $C\omega$ by the exponential bound just given. Gains from $z\in E$
cost at most $|E|$. Outside $E$ a gain requires an existing point in
$E$ and a previous cell reaching distance $|z|/2$, since $z$ must
actually cut it. Insert the existing point by Mecke and then ignore it
and the fixed sites when bounding the radius. The empty-ball bound
(9) of the main proof applies inside $B_2$ since $|z|/2\le1$, so gains
outside $E$ cost at most
$$
 C h\omega\int_{B_2}e^{-c h |z|^d}\,dz\le C'\omega .
$$
This proves (4). It also permits differentiating (3) under the integral
for $t$ near one. For $d=3$ use in addition
$L^d\ge v A_d^p\ge v C_0$ whenever a term can be nonzero.

## 4. Degenerate limit and the two axial caps

Fix parameters off null sets and let $\delta\downarrow0$.
Replace the $d$-th direction by $w$ in the limiting transverse space,
and write $u_1,\ldots,u_d=U_1,\ldots,U_p,w$ for the resulting vectors
in $H$. If they do not positively span $H$, the limiting test is
identically zero almost everywhere. Otherwise put
$$
 D_i=|\det_H(u_j:j\ne i)|,\quad
 A=\frac12\sum_i D_i A_i,\quad
 \beta=D_d|B|,\quad Q=d!\prod_i D_i,\quad
 l=(Q/\beta^p)^{1/d},\qquad u=A/(\beta l).
$$
We disregard $B=0$, a null set. Use coordinates
$x=\delta y+z n'$ with $y\in H$ and $n'=-\operatorname{sgn}(B)n$.
After dividing the first $d$ constraints by $\delta$, their limiting
section at $z$ is cut by the unit normals $u_i$ with supports
$A_i/2$ except for the last, which has support $A_d/2+|B|z$.
The section volume in $H$ is
$$
             \frac{(A+\beta z)_+^p}{p!\prod_i D_i}.
$$
This is the slack-coordinate simplex formula of §4 of the main proof
in dimension $p$, with an empty section when the weighted support
sum is negative. The other sites impose just axial caps in the limit.
Write $T_+,T_-$ for the distances along $n',-n'$ from zero to the
first bisectors of the other sites, infinite if none. Integrating
the sections, the normalized volume test becomes
$$
       (u+T_+/l)^d-(u-T_-/l)_+^d\le1.                               \tag{5}
$$

Here is a justification of the limiting tests. For a fixed finite list
of other sites in $B_2$ not on exceptional planes, all transformed
inequalities converge. If the transverse normals fail to positively
span, the limiting transverse polyhedron contains an unbounded cone
with interior for $z$ near zero, by general position. If they positively
span but no upper cap exists, the volume integral is infinite. In
either case bounded-box convergence forces failure for small $\delta$.
When the limit is bounded the normals continue to positively span and
the polytopes are uniformly bounded in transformed coordinates, so
volumes converge by bounded convergence. Equality at the cutoff is
null, since for any given lower cap the volume increases strictly
with the finite upper cap and each candidate upper distance has a
continuous distribution. The nearest-site exclusion vanishes in the
limit. This proves convergence almost everywhere for each term of
the finite-ball Poisson series, hence for the series and its intensity
derivative at fixed $h$, by factorial domination.

Equivalently one can use the entire exterior process to evaluate the
limit. The successful event is unchanged for every $\delta$, and the
full-process limit has (5) as well: almost surely the two nearest axial
bisectors are finite and attained, so with a finite set of sites the
transformed bodies are bounded uniformly for small $\delta$ in the
positive-span case. Sites farther than twice a resulting fixed bound
cannot affect the body. In the nonspanning case each fixed transformed
box sees only finitely many relevant sites, giving the same infinite
volume conclusion. For a single added site the limiting success
condition is a forward distance at most $l(1-u)_+$ and no backward
cap. Its integrated intensity may likewise be evaluated over all space:
the one-site test vanishes outside $B_2$ for every $\delta$.

The full-process $T_+$ and $T_-$ are independent with survival
$e^{-h\kappa x^d}$ at $x\ge0$: the two test balls of radii $x$ tangent
at zero on opposite sides have disjoint interiors. Consequently for
$\lambda=\kappa h l^d$, setting
$$
 W=(1-u)_+^d,\qquad
 W_s=\left((1+(u-s)_+^d)^{1/d}-u\right)_+^d ,
$$
the limit of $D_\delta(h)$ is
$$
 G_u(\lambda)=1-e^{-\lambda W}-\lambda W+
       \lambda\int_0^u e^{-\lambda s^d}
              (e^{-\lambda W}-e^{-\lambda W_s})\,d(s^d).             \tag{6}
$$
The first two terms come from allowing the backward distance to be
infinite, the subtraction is the one-site integral, and the gain comes
from conditioning on $T_-/l=s<u$.

## 5. Passing to the limit

For $d>3$, $1<q<2$. By (4) we can pass to the limit in (3), including
one $t$ derivative, after dividing by $v^{d+q}$. Indeed the dominating
radial function is a constant times $L^{-dq}\min(L^{2d},L^d)$,
integrable in $d\log L$ at both ends. For positive-spanning parameters
the limiting inner integral, after $\lambda=\kappa t L^d l^d$, is
$$
 \frac{(\kappa t l^d)^q}{d}
       \int_0^\infty \lambda^{-q}G_u(\lambda)\,d\log\lambda .
$$
By two integrations by parts for the first three terms in (6) and the
Gamma integral for the gain (or by integrating the difference of the
exponentials over their rate parameter), the last integral is
$C_q S(u)$, where
$$
 \begin{split}
 C_q&=\frac{\Gamma(2-q)}{q(q-1)},\\
 S(u)&=-W^q+q\int_0^u[(s^d+W_s)^a-(s^d+W)^a]\,d(s^d).              \tag{7}
 \end{split}
$$

For $d=3$, $q=2$. The portion $L\ge1$ of (3) divided by $v^{d+2}$ is
bounded uniformly, including the $t$ derivative. On $L<1$ put
$L^d=v^r$. The integral vanishes for $r>1$ by the lower cutoff from
§3. For $0<r<1$, $\delta=v^{(1-r)/p}\to0$ and $h=t v^r\to0$.
The quotient $D_\delta(h)/h^2$ tends to the second coefficient at zero
of $G_u(\kappa h l^d)$, or zero in the nonspanning case. Indeed the
terms through order two converge by the finite-list test of §4; the
Taylor remainder is $O(h^3)$ uniformly in $\delta$ by the finite-ball
Poisson series, also after $h\,d/dh$. Thus the derivative limit is
obtained by differentiating the leading $h^2$ term. The coefficient is
$(\kappa l^d)^2 S(u)/2$, by (6) with $a=1$ in (7). Bound (4) permits
dominated convergence in $r,\nu$. The measure $|d\log L|$ contributes
$\log(1/v)\,dr/d$, exactly the extra logarithm in (1).

It follows for all $d\ge3$ that
$$
 \frac{R(t,v)}{v^{d+q}\ell(v)}\longrightarrow b_d\,t^{d+q},\qquad
 b_d=\frac{C_q \kappa^q}{d}
          \int_{\text{positive span}} l^{dq} S(u)\,d\nu,             \tag{8}
$$
with $C_2=1/2$. The integral is absolutely convergent by the dominating
bounds just used. Convergence holds also for the $t$ derivatives, so
at $t=1$ this proves (1), subject to the sign of $b_d$.

## 6. Strict positivity of the signed coefficient

At fixed gaps and transverse directions, the variable $B$ enters only
through $|B|$. Under $\beta=D_d|B|=A^d/(Q u^d)$ we have $l=Q u^p/A^p$.
Thus $l^{dq}\,d|B|$ becomes a strictly positive factor independent of $u$
times $u^{D-1}du$, where $D=d^2$, since $pdq=d(d+1)$.
Positive span holds on a set of positive measure. It suffices to prove
$$
                 \int_0^\infty u^{D-1} S(u)\,du>0.                 \tag{9}
$$

The absolute negative term is
$M_-=\mathrm B(D,dq+1)$, with $\mathrm B$ the Euler beta function.
For the positive term expand the power difference inside (7) by
integration in $x^d$, $W<x^d<W_s$. The domain is
$$
 0<s<u,\quad x>0,\quad t=u+x>1,\quad t^d-(u-s)^d<1 .
$$
Use $y=(u-s)/t$, $z=s/(s+x)$, so $u=t(y+(1-y)z)$,
$s=t(1-y)z$, $x=t(1-y)(1-z)$. The absolute Jacobian from $(t,y,z)$
to $(u,s,x)$ is $t^2(1-y)$. Integrating $1<t<(1-y^d)^{-1/d}$ and
using $dq-1=d+q$ gives
$$
 \begin{split}
 M_+={qaD\over D+dq}\int_0^1\int_0^1&
 \left(\frac{1-y}{1-y^d}\right)^{d+q}
 [1-(1-y^d)^{d+q}]\,(y+(1-y)z)^{D-1}\\
 &\cdot[z(1-z)]^{d-1}[z^d+(1-z)^d]^{a-1}\,dz\,dy .                \tag{10}
 \end{split}
$$
Both terms are finite. By symmetry of the $z$ weight and convexity,
replace $(y+(1-y)z)^{D-1}$ from below after averaging by
$((1+y)/2)^{D-1}\ge y^{(D-1)/2}$. For $z\ge1/2$,
$z^d+(1-z)^d\le z^{d-1}$; since $a\le1$, the remaining weight is
at least $z^2(1-z)^{d-1}$. Its integral over both halves is at least
$$
 Z=2^{1-d}\left(\frac1d-\frac1{d+1}+\frac1{4(d+2)}\right).
$$
The bracket in $y$ in (10) is at least $y^d$. Also
$$
 d\,\frac{1-y}{1-y^d}\ge 1+\frac{d-1}{2}(1-y),
$$
since $1-y^j\ge(j/d)(1-y^d)$ for $0\le j\le d$, summed through
$j=d-1$. Use the binomial terms through degree two of the power $d+1$
of this lower bound, which is at least one. Setting $A_0=(d+1)^2/2$
and integrating against $y^{A_0-1}$ gives
$$
 Y=\frac1{A_0}\left(
 1+\frac{(d+1)(d-1)}{2(A_0+1)}
  +\frac{d(d+1)(d-1)^2}{4(A_0+1)(A_0+2)}\right),\qquad
 M_+\ge\frac{qaD}{D+dq}\,d^{-d-q} ZY .                             \tag{11}
$$

For $3\le d\le19$, the lower bound in (11) is strictly larger than
$M_-$. For transparency the full finite check is
[replayed here](check_correction.py): multiply
$M_-=D^{-1}\prod_{j=1}^D j/(j+dq)$ in rationals, and check
$$
 \left(\frac{qaD\, ZY}{(D+dq) M_-}\right)^{d-1}>d^{D+1}
$$
for those seventeen integers. No floating-point inputs are used.

For $d\ge20$, use $qaD/(D+dq)\ge2/d$,
$Z\ge 2^{-d-1}/d$ (bound $z^2$ by $1/4$ on the upper half) and
$Y\ge1/d^2$, giving $M_+\ge 2^{-d}d^{-d-q-4}$. Substituting
$u=e^{-s}$ in the beta integral and using $1-e^{-s}\le s$ gives
$$
 M_-\le\Gamma(dq+1)\,d^{-2dq-2}
     \le (d+2)!(d+3)^a d^{-2dq-2},
$$
by log convexity and $dq=d+2+a$. Consequently
$$
 \frac{M_+}{M_-}\ge
 \frac{d^{d+1}}{2^d(d+2)!}\left(\frac d{d+3}\right)^a
 \ \ge\ \frac{d^{d+2}}{2^d(d+3)!}>1.
$$
The last bound exceeds one at $20$ and increases thereafter: the ratio
of consecutive terms is
$\frac{d+1}{2(d+4)}(1+1/d)^{d+2}>1$ by the first three binomial terms.
This proves (9) and the theorem.
