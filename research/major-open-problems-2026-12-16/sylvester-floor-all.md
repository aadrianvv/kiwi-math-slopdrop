# Planar flat-floor sampling: the sharp mountain minimum and a counterexample to the square maximum

Let $F=[0,1]\times\{0\}$. For a planar convex body $K$ with bottom face $F$, let $Q_K(n)$ be the probability that $n$ iid uniform points of $K$ are all vertices after adjoining $F$. No restriction is imposed on the horizontal projection of $K$: it may overhang the floor on either side.

**Theorem.** For every such $K$ and every $n\ge2$,
\[
                     Q_K(n)\ge\frac{2^n}{n!(n+1)!},
\]
with equality exactly for triangles. The proposed upper bound by the square is false already for $n=3$ and an area-one subprism: a pentagon below has $Q_K(3)=10183/72000>5/36$. More strongly, there is a single measure-preserving map from a triangle to $K$ which carries every generic configuration in convex position relative to the floor into such a configuration.

The reference is [Marckert–Morin, *The Sylvester question in* $\mathbb R^d$: *convex sets with a flat floor*, arXiv:2411.08456v2, Conj. 1.8](https://arxiv.org/pdf/2411.08456v2#page=5), [Electron. J. Probab. 31 (2026), article 114](https://doi.org/10.1214/26-EJP1563). Their Definitions 1.2–1.3 distinguish subprisms (contained in the vertical strip on the floor) from the more general class $\mathrm{CCSF}(F)$. The upper conjecture fails even in the narrower class; the lower assertion holds throughout the larger class. This is an anchored problem, not the unanchored convex-position problem. The triangle value is due to Bárány–Rote–Steiger–Zhang; see also Marckert–Morin (1.7), Theorem 3.3, and Proposition 3.4 for the square. Their work gives the two-point minimum and the two-point subprism maximum, as well as a planar subprism recurrence. A [tensor and noncrossing companion](sylvester-floor.md) gives an independent proof for bodies in the vertical strip.

## 1. Projective coordinates and the chain criterion

Use
\[
           p=\frac{x}{y},\qquad q=\frac{1-x}{y},
       \quad x=\frac p{p+q},\qquad y=\frac1{p+q}.
\]
This change of variables is defined for $y>0$ and has area element $(p+q)^{-3}\,dp\,dq$. The image of $K\cap\{y>0\}$ is convex, since the projective map takes line segments to line segments. It is also upward closed in both coordinates: adding a nonnegative amount to $p$ or $q$ corresponds to moving along a segment toward the right or left anchor respectively. Since $p+q\ge1/\max_K y>0$, up to a possible vertical boundary it is
\[
               a<p<\infty,\qquad q\ge g(p),
\]
where $a$ may equal $-\infty$ and $g$ is finite, convex and nonincreasing. Indeed for any interior $p$ of the projection the vertical section is a nonempty ray, closed by compactness of $K$ and continuity of the inverse at finite points with positive coordinate sum.

For distinct $p$-coordinates, all sampled points are vertices relative to the floor precisely when their $q$-values form a strictly decreasing convex chain in increasing $p$-order, meaning that all consecutive slopes are negative and strictly increasing. To see this, expose an individual sampled point by $u x+v y\le1$ with strict inequality at both anchors and the other points. The constant may be normalized to one by strictness at the origin, and strictness at the right anchor says $u<1$. This inequality is equivalent to
\[
                            (1-u)p+q\ge v.
\]
Thus each point must uniquely minimize $\lambda p+q$ for some $\lambda>0$, which is exactly the stated chain condition. Ties and nontrivial collinearities are null for the random samples.

## 2. A transport from a triangle

Set
\[
 h(p)=p+g(p),\qquad \tau(p)=\int_p^\infty \frac{ds}{h(s)^2},
 \qquad t(p)=\frac1{\tau(p)},\qquad w(p)=h(p)\tau(p).
\]
Integrating in $q$ gives $\tau(a+)=2|K|$. Thus $t$ increases bijectively onto $(t_0,\infty)$ where $t_0=1/(2|K|)$, with
\[
                    t'=\frac1{w^2}.
\]
In these coordinates the uniform probability on $K$ has $p$-marginal proportional to $h(p)^{-2}dp=t^{-2}dt$, and conditionally $Z=(p+q)/h(p)$ has density $2z^{-3}$ for $z\ge1$, independently of $p$.

The region $t\ge t_0,\ r\ge0$ in projective coordinates corresponds to the triangle with vertices $(0,0),(1,0),(1,1/t_0)$. Its area is $|K|$, its first marginal is proportional to $t^{-2}dt$, and $(t+r)/t$ has the same independent law as $Z$. Hence the following transformation sends its uniform law exactly to the uniform law on $K$:
\[
                  (t,r)\longmapsto
           \big(p,\ w(p)(t+r)-p\big),\qquad t(p)=t.
                                                                    \tag{1}
\]
Here $p$ is the unique solution of $t(p)=t$.

We record the signs behind this map:
\[
                w\ge1,\qquad w'\le0,\qquad w''=\tau\,h''\ge0.       \tag{2}
\]
Indeed $h(s)\le h(p)+s-p$ for $s\ge p$, by monotonicity of $g$, and integration gives $\tau(p)\ge1/h(p)$. At a differentiability point,
$w'=h'\tau-1/h$. If $h'>0$, the tangent lower bound $h(s)\ge h(p)+h'(p)(s-p)$ gives $\tau\le1/(hh')$. If $h'\le0$ the sign is immediate. Finally, differentiating $w'$ cancels the terms involving $h'/h^2$, proving (2) in the sense of measures. All functions are locally Lipschitz on the open interval, with the indicated derivatives interpreted almost everywhere or distributionally; $t$ is $C^1$.

## 3. Preservation and strictness

Join the transformed triangle data $(t_i,t_i+r_i)$ by linear segments, giving a positive function $f$ on their span. On a successful sample, the slopes of $f$ are strictly increasing and less than one. The image data lie on
\[
                             q(p)=w(p)f(t(p))-p .
\]
On each segment, with $f(t)=c+bt$, the derivative is $w'f(t)+b/w-1<0$ by (2). The second derivative there is the nonnegative measure $f(t(p))\,w''$: the terms containing $b w'/w^2$ cancel. At a knot the derivative jumps by the old positive slope jump divided by $w$, plus the nonnegative term $f(t(p))\Delta w'$. Thus the image function decreases and is convex, with strict slope changes at the intermediate sample points. Its consecutive secant slopes are therefore negative and strictly increasing. This proves the claimed preservation, and hence the lower bound by the known triangle value.

If $w$ is not identically one, it exceeds $1+\epsilon$ on some compact subinterval of positive length. Choose a smooth strictly convex function $f$ on the corresponding $t$-interval with $f(t)>t$ and $1<f'<1+\epsilon$ everywhere, for example an affine function plus a small positive quadratic. Choose any $n$ distinct interior $t_i$ and put $r_i=f(t_i)-t_i$. The triangle configuration fails, since its $r_i$ increase. Its image succeeds: the same derivative computation gives a strictly decreasing function, with strictly positive second derivative contribution $w(t')^2 f''(t)\,dp$ in addition to $f(t)\,w''$. These strict inequalities persist on an open set of positive sampling probability, proving a strict gain.

Finally $w\equiv1$ implies $h'=1$ almost everywhere by the formula for $w'$, so $g$ is constant. The domain is an orthant $p\ge a,q\ge b$ up to its boundary; $a$ is finite and $a+b>0$ from the positive lower bound on $p+q$. Its inverse image closes up to a triangle with the specified floor. Conversely all such triangles are affinely equivalent preserving the two floor vertices.

## 4. A pentagon above the square

On $[0,1]$ put
\[
          G_t(x)=1+t(4\min(x,1-x)-1),\qquad 0\le t\le1.
\]
It is concave, has integral one and interpolates the square and a triangle. We compute
\[
                 Q_{G_t}(3)=\frac{3t^3-12t^2+3t+10}{72}.           \tag{7}
\]

Here is a short use of the planar floor decomposition of Marckert–Morin, §3. For three ordered abscissae, integrate the heights making a concave chain. The volume is homogeneous of degree three in the ceiling, so multiplying it by three is the sum of the three upper-face integrals with a pinned height $G_t(x)$ multiplied by that height. Directly, partition according to which sampled height divided by its ceiling is largest, scale every height by that common factor, and integrate its square from zero to one. Once pinned the other points must be in the two caps over the chords from the floor endpoints to $(x,G_t(x))$. Concavity on the two sides suffices globally since the chain touches a concave ceiling at the join. Subtract the chord on each side.

By symmetry take $x\le1/2$. Write
\[
 e=1-t,\quad g=e+4tx,\quad h=1+t-\frac{g}{2(1-x)},\qquad
 l=\frac{xe}{2},\qquad r=\frac{(1-x)e}{2}+t(1-2x).
\]
The left cap is a triangle of area $l$ and the right cap has area $r$, with roof values $0,h,e$ at $x,1/2,1$ after subtracting the chord. The square integral of this last roof is
\[
                    I=\frac{(1/2-x)h^2}{3}+
                                 \frac{h^2+he+e^2}{6}.
\]
For a general cap of base length $L$, area $r$ and roof square integral $I$, the ordered two-point convex-chain volume is $r^2/2-LI/4$: for one point at height $y$ the triangle it excludes has area $Ly/2$, and the two possible exclusions have disjoint interiors in configuration space. Consequently the three possible splits contribute
\[
           B=l^2/6+lr+r^2/2-(1-x)I/4.
\]
Restoring the $3!$ labels and the reflection factor gives $Q_{G_t}(3)=4\int_0^{1/2}g B\,dx$, yielding (7) by expansion. At $t=1/10$ the value is $10183/72000$, larger than $5/36=10000/72000$ for the square.
