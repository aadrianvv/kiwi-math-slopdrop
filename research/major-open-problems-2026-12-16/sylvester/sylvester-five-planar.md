# The largest probability of a four-vertex hull among five uniform planar points

Let $K$ be a planar convex body of area $A>0$. Take five independent uniform points in it. Let $p_j$ be the probability that their convex hull has exactly $j$ vertices. Let $D$ denote the area of the triangle on the first three points **divided by $A$**, and set $M_i=\mathbb E[D^i]$.

**Theorem.**
\[
             \boxed{\quad p_4\le\frac59,\qquad
                         M_1-2M_2\le\frac1{18}.\quad}
\]
The inequalities are equivalent. In either one equality holds exactly when $K$ is a triangle or a convex quadrilateral. In particular the second inequality uses the largest possible coefficient of $M_2$ in a bound of the form $M_1(\triangle)-M_1(K)\ge c\,[M_2(\triangle)-M_2(K)]$: the coefficient $c=2$ is sharp already at a square.

The point here is the **uniform extremal inequality and exclusion of every other body**, not the value on quadrilaterals. In particular [Cowan–Chiu, *A solution of Sylvester-like problems for convex quadrilaterals*, p. 8](https://www.maths.usyd.edu.au/u/richardc/quadtechnical.pdf#page=8) explicitly record $p_4=5/9$ for **all convex quadrilaterals**, using Buchta's theory and their triangle moments; compare their [2005 paper extending Deltheil's study](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/extension-of-deltheils-study-on-random-points-in-a-convex-quadrilateral/81962BA0C197ED3EFCEFB5A9AABA1498). No novelty is claimed for the five-point identity. The [Aguillon–Cheng–Eddins–Morales report, Lemmas 6–7](https://www.rose-hulman.edu/academics/academic-departments/mathematics/mathreu/_assets/pdfs/2020_Spatial_Graph_Embeddings_Aguillon_Cheng_Eddins_Morales.pdf#page=25) records the $1,3,5$ count of convex quadruples and $p_4=5/9$ for a square, with earlier references. See also Philip, [*The Area of a Random Convex Polygon*](https://paperzz.com/doc/8129742/the-area-of-a-random-convex-polygon.-1.-introduction), for the square and hence parallelograms. The vertex slide is of the classical Rogers–Shephard type. Neither the individual first and second moment maximizations nor their separate convexity under vertex slides imply the difference inequality. This theorem does not prove the three-dimensional Sylvester–Blaschke conjecture.

## 1. The count

Almost surely the points are in general position. Choosing the three extreme labels gives $p_3=10M_2$. Counting interior labels on the one hand and conditioning on the other four points on the other gives
\[
                  p_4+2p_3=5\,\mathbb E[|\operatorname{conv}(X_1,\ldots,X_4)|/A].
\]
For four points the four triangle areas sum to twice the area of the hull: use the two diagonal triangulations of a quadrilateral, or the outer triangle and its three parts. Thus the expectation on the right is $2M_1$, giving
\[
                                  p_4=10(M_1-2M_2).
\]

## 2. Exact curvature of the difference

Use orthonormal coordinates $(x,Y)$ and write $c(x)$ for the vertical chord length. Suppose we translate each chord by $t\beta(x)$ in the $Y$-direction through an interval of parameters for which the resulting body is convex. This sends the uniform law to the uniform law, as $c$ is unchanged. We use $\beta(x)=x_+$, possibly minus an affine function, with the cut $x=0$ meeting the interior.

For three independent points sort their abscissae $x<y<z$. Write $\widehat Y$ for the interpolant at $y$ of the two outside heights and $R=Y_y-\widehat Y$, where $Y_y$ denotes the middle height. The quantity $Q_t=\mathbb E[R^2\mid x,y,z]$ is quadratic in $t$ with second derivative $2B^2$, where
\[
           B=\beta(y)-\frac{z-y}{z-x}\beta(x)-\frac{y-x}{z-x}\beta(z).
\]
Convexity puts $\widehat Y$ inside the middle chord for **every** choice of outside heights. For a uniform variable $Y$ on an interval of length $c$ and any point $v$ of the interval,
\[
                        \mathbb E|Y-v|=\frac c6+\frac{\mathbb E(Y-v)^2}{c}.
\]
This follows by integrating from the two endpoints to $v$. As $D=(z-x)|R|/(2A)$ and the ordered abscissa density is $6c(x)c(y)c(z)/A^3$, we get, integrating over $x<y<z$ in the projection interval,
\[
\begin{split}
 M_1(t)&=\frac3{A^4}\int (z-x)c(x)c(z)\left(\frac{c(y)^2}6+Q_t\right)\,dx\,dy\,dz,\\
 M_2(t)&=\frac3{2A^5}\int (z-x)^2c(x)c(y)c(z) Q_t\,dx\,dy\,dz.
\end{split}                                                       \tag{1}
\]
In particular both moments are quadratic, and their second derivatives are unchanged by affine modifications of $\beta$.

Set
\[
            m_j^\pm=\int_0^\infty v^j c(\pm v)\,dv,\quad
            R_\pm=\frac{(m_1^\pm)^2}{m_2^\pm},\quad
            B_K=R_++R_--\frac{2A}3 ,
\]
using zero chord length outside the projection. For $F=M_1-2M_2$ the exact formulas are
\[
\begin{split}
 M_1''&=\frac{2}{A^4}m_2^-m_2^+,\\
 M_2''&=\frac{3}{A^5}m_2^-m_2^+(A-R_+-R_-),\\
 F''&=\frac{6}{A^5}m_2^-m_2^+ B_K.
\end{split}                                                       \tag{2}
\]
Indeed $B$ vanishes unless $x<0<z$. Then it is $-z(y-x)/(z-x)$ for $y<0$ and $x(z-y)/(z-x)$ for $y>0$. The integral of $(z-x)B^2$ in $y$ is
\[
         \frac{z^2(-x)^3+x^2z^3}{3(z-x)}=\frac{x^2z^2}3 .
\]
For $(z-x)^2B^2c(y)$ the two half-integrals, after integrating also in $x,z$ against $c(x)c(z)$, give
\[
 m_2^+\big(m_0^-m_2^--(m_1^-)^2\big)
 +m_2^-\big(m_0^+m_2^+-(m_1^+)^2\big),
\]
by symmetrizing the same-half integral with kernel $(v-w)^2$. This proves (2).

For any nonnegative concave density $f$ on $[0,b]$, positive in the interior and zero outside, its unnormalized moments obey
\[
                              m_1^2\ge \tfrac23 m_0m_2,             \tag{3}
\]
with equality only for a decreasing linear tent vanishing at $b$, up to endpoint values. To see this, $f(v)/(b-v)$ is nondecreasing by concavity, so the mean abscissa under $f$ is at least $b/3$ (compare with density proportional to $b-v$ by the nonnegative covariance of two increasing functions). The tent $g(v)=2m_0(1-v/T)_+/T$ on $v\ge0$, with $T=3m_1/m_0\ge b$, has the same mass and first moment as $f$. On $[0,b]$ the difference $f-g$ is concave and beyond $b$ it is nonpositive. Unless equal almost everywhere its positive set is an interval $(a,c)$ up to endpoints. Pairing $f-g$ with $(v-a)(v-c)$ gives a strictly negative integral. Thus $m_2<\int v^2g(v)\,dv=3m_1^2/(2m_0)$ in that case. This proves (3).

Since widths are concave, (3) on each half gives $B_K\ge0$. Thus $F$ is convex under the indicated slides.

## 3. Sharp inequality and polygon equality

For a convex polygon with at least four genuine vertices, select one vertex and take the line through its two neighbors as $x=0$, with the vertex in $x>0$. Translation by $tx_+$ slides the vertex parallel to the line, keeping the remaining polygon fixed. Both endpoint parameters of convexity are finite, of opposite sign, and each drops a vertex: in the upper triangular cap the two bounding lines through the neighbors tilt until one is a continuation of the adjoining lower edge. In more detail, the lower endpoint function of chords must stay convex and the upper one concave at zero; these give the lower and upper bounds on the changed slopes, strict initially since the neighbors are genuine corners. The two cap slopes change by the same amount. Endpoint shapes still have area $A$. Polygon induction by convexity of $F$ reduces the upper bound to a triangle.

On the standard triangle $0\le x\le1,\ 0\le Y\le1-x$, $A=1/2$. For clarity the first line of (1) evaluates to
\[
           M_1=\frac12\int_0^1(1-r)^2 r
                                   \left(\frac43(1+r^2)+r\right)dr=\frac1{12}.
\]
Indeed the chord midpoints are affine, so $12Q_0=c(y)^2+((z-y)c(x)/(z-x))^2+((y-x)c(z)/(z-x))^2$; integrate first in $y$ and set $1-z=r(1-x)$. For every body,
\[
                M_2=\frac{3}{2A^2}\det\operatorname{Cov}(X),           \tag{4}
\]
by expanding the square of the determinant of the three independent lifted rows $(1,X)$, which gives $3!$ times the determinant of the lifted second-moment matrix. The triangle covariance has diagonal entries $1/18$ and off-diagonal $-1/36$, giving $M_2=1/72$. Hence $F=1/18$ on triangles. On a square (4) gives $1/96$, so the triangle-to-square second-moment gap is nonzero.

For a quadrilateral both pieces of the split are triangles, so (2) is affine in the sense $F''=0$ and both endpoint triangles give the same value. Conversely if both half profiles are tents, the polygon has at most four vertices: on each side both the upper concave endpoint and the negative of the lower convex endpoint are affine since their sum is affine, and the widths vanish at the two tips. Thus a polygon with five or more vertices has strict curvature and cannot be an equality body. Approximation by polygons and continuity of the moments under Hausdorff convergence give the numerical bound on all convex bodies.

## 4. Strictness for arbitrary bodies: normalized random endpoint slides

The numerical bound by approximation alone does not exclude a nonpolygonal equality body. We give the details of that step. Normalize $A=1$, and fix a body $K$ not a triangle or quadrilateral.

**Uniform strict ratio.** For any oriented cut $\langle w,X\rangle=s$ meeting $K$ (support lines allowed), take $x=\langle w,X\rangle-s$ in (2), with $w$ unit. Use the convention $R_\pm=0$ when that half has zero area. The resulting $B_K(w,s)$ is continuous in the body for the Hausdorff topology and in $(w,s)$ jointly: the moments are integrals over the body of the indicated powers of the signed distance restricted to a half-plane, and $0\le R_\pm\le m_0^\pm$ by Cauchy–Schwarz handles vanishing halves. For an interior cut, equality $B_K=0$ would make both half profiles tents by (3), forcing a triangle or quadrilateral by the endpoint argument of §3, which applies without polygonality. At a support cut equality would give a single tent over the entire body, forcing a triangle. Thus by compactness of oriented cuts through a fixed bounded neighborhood, there are $\eta,v>0$ such that for every nearby unit-area convex body and every admissible cut,
\[
                 B_K(w,s)\ge\eta,\qquad
                 \operatorname{Var}(\langle w,X\rangle)\ge v.        \tag{5}
\]
Here and below the subscript in (5) refers to the current body. The variance bound follows by continuity and nonempty interior. For any interior hinge, (2) therefore gives
\[
                                   F''\ge 2\eta\, M_2''              \tag{6}
\]
since $0<A-R_+-R_-\le1$. The constants apply to the entire slide as a quadratic comparison based at that starting body, even if its endpoints are far away.

We may take this neighborhood to be a ball of radius $\epsilon>0$ about the uniform measure $\mu_K$ in quadratic Wasserstein distance $W_2$, restricted to unit-area convex bodies in their actual positions, with no quotient by affine transformations. Here $W_2^2$ is the minimum expected squared distance over couplings. To justify this, if uniform measures of unit-area convex bodies converge to $\mu_K$ in $W_2$, their supports are uniformly bounded: choose a nondegenerate triangle with small neighborhoods of its vertices inside $K$, hence eventually hit by each body by weak convergence. The resulting triangles contain a common disk, and an arbitrarily distant point together with this disk would force unbounded area. Hausdorff compactness now gives subsequential limits, all with the same uniform law by continuity, hence all equal to $K$. This proves the asserted neighborhood property. Conversely Hausdorff approximation of $K$ by unit-area polygons gives $W_2$ convergence, for example by coupling the common area identically and using the bounded diameter for the remaining mass.

**The martingale.** Start with any unit-area polygon $K_0$ at distance less than $\epsilon/2$ from $\mu_K$. While the current polygon is in the $\epsilon$-ball, choose a vertex slide as in §3. It is not a triangle or quadrilateral (each would admit a zero-$B$ cut). Replace $x_+$ by its residual $\beta_0$ after least-squares projection onto $1,x$ for the current uniform law. This subtracts a shear and a translation from each member of the slide, hence leaves the feasible interval, endpoint vertex drop, and both moment polynomials unchanged. Choose one of the two endpoint parameters $T$ at random, independently of the sampled point conditionally on the polygon history, with probabilities giving $\mathbb E[T]=0$. Stop at the first exit; this occurs after finitely many steps bounded by the initial vertex count.

Start a particle $Z_0$ uniformly in $K_0$ and move it with the chords, so $Z_{j+1}=Z_j+T\beta_0(x_j)e_j$ with $e_j$ the current unit chord direction. Conditional on the polygon history the particle is uniform in the current polygon, and its position is a martingale even when its past positions are included in the filtration, because the next endpoint choice has conditional mean zero. There is no unaccounted recentering of the polygon.

By (4), conditional on the polygon history through step $j$,
\[
 \mathbb E[M_2(K_{j+1})-M_2(K_j)]
 =\tfrac32\operatorname{Var}(x_j)\,\mathbb E|Z_{j+1}-Z_j|^2 .
\]
Indeed the base variance and the covariance of $x,Y$ remain fixed because $\beta_0$ is orthogonal to $1,x$. The chord-coordinate variance has a linear term averaging to zero and the quadratic increase $\mathbb E[T^2]\mathbb E[\beta_0^2]$. By (6) and the zero-mean choice the conditional $F$ gain is at least $2\eta$ times the conditional $M_2$ gain. Summing to the exit time $\tau$ and using orthogonality of martingale increments gives
\[
 \frac1{18}-F(K_0)\ \ge\ \mathbb E[F(K_\tau)-F(K_0)]
 \ \ge\ 3\eta v\,\mathbb E|Z_\tau-Z_0|^2
 \ \ge\ 3\eta v\,\epsilon^2/4 .
\]
The last step conditions on the entire endpoint history: $Z_0$ is still uniform in $K_0$ since the choices use no particle data, and $Z_\tau$ is uniform in the exit polygon. Thus every conditional coupling costs at least the squared $W_2$ distance of the two laws, at least $\epsilon^2/4$ by the triangle inequality. All expectations here are finite: the construction for a fixed starting polygon is a finite binary tree of bounded bodies.

Passing along polygonal approximations proves strictness at the fixed $K$, completing the equality classification.
