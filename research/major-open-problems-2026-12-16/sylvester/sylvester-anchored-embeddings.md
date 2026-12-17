# A corner law for determinant-weighted affine embeddings

Research checkpoint, 17 December 2026. A sharp tangent of a sufficient comparison for the ordinary Sylvester–Blaschke problem; neither the full comparison nor that problem is proved. No priority claim.

## 1. Why triangular prisms arise in dimension three

For convex bodies P,Q in dimension n define
\[
 E(P,Q)=\int |\det X|\,\mathbf1_{\{XP+b\subseteq Q\}}\,dX\,db
\]
using matrix and vector Lebesgue measure. Let $\Delta=\{x\in\mathbb R^n:x\ge0,\ \sum x_i\le1\}$, and write $\Delta_{n+1}$ for its one-dimension-higher counterpart. A sufficient condition for a pointwise cone inequality implying the ordinary Sylvester–Blaschke conjecture is
\[
 \frac{E(P,Q)}{E(\Delta,Q)}\ \ge\
 \frac{E(P,\Delta)}{E(\Delta,\Delta)}                                      \tag{G}
\]
for every input P and every full n-dimensional section Q of $\Delta_{n+1}$ by an affine hyperplane. Here Q can be given any affine coordinates on its plane, since its affine scale cancels. In dimension three almost every such section is a tetrahedron (tautological equality) or a projective triangular prism: one vertex of the 4-simplex versus four, or two versus three, according to which sides are separated. For the latter, in the nonnegative homogeneous coordinates of the 4-simplex rescale the positive and negative coefficients of the section equation separately to unit absolute value; then equate the two group sums and renormalize them to one. This is a projective chart on the section giving a segment times a triangle.

To see sufficiency, put $d=n+1$, let C be a full pointed closed cone in dimension d, w interior, and use coordinates in which the dual base $P=C^*\cap\{\xi:\langle \xi,w\rangle=1\}$ has coordinates $(x,1)$ and $w=e_d$. Define
\[
 A_C(w)=\int_{\substack{y_1,\ldots,y_d\in C\\\sum y_i=w}}|\det(y_1,\ldots,y_d)|,\qquad
 B_C(w)=\int_{\substack{y_1,\ldots,y_{d+1}\in C\\\sum y_i=w}}1
\]
where the first integral uses Lebesgue measure on the first $d-1$ rows and the second on the first $d$, the final row being determined. For the chosen coordinates $y=(a,b)\in C$ precisely when $a\cdot x+b\ge0$ on P. Taking the first n rows as parameters, $\sum_{i=1}^{n+1}y_i=w$ with all rows in C describes exactly affine maps $P\to\Delta$. Adding all rows into the last gives the determinant of their linear part. Thus $A_C(w)=E(P,\Delta)$ in these coordinates. Likewise $B_C(w)$ is the ordinary Lebesgue volume of affine maps $P\to\Delta_{n+1}$. These two quantities have the same transformation factor upon changing the original cone coordinates.

For completeness parameterize almost every such final affine map by the first n coordinates $Xx+b$ and last coordinate $u\cdot(Xx+b)+t$, with $\det X\ne0$. At fixed $X,b$ the Jacobian for $(u,t)$ is $|\det X|$, so
\[
 B_C(w)=\int_{\mathbb R^n\times\mathbb R}
 E(P,Q_{u,t})\,du\,dt,\qquad
 Q_{u,t}=\{z:(z,u\cdot z+t)\in\Delta_{n+1}\}.
\]
Null sections contribute zero. Integrate (G) in these same coordinates. To identify the reference, let $C=\{(tx,t): x\in K,\ t\ge0\}$ for an arbitrary n-dimensional convex body K. Integrating each convolution against $e^{-w_d}dw$ and using $dy=t^n\,dt\,dx$ gives
\[
 \frac{\int_C e^{-w_d}A_C(w)\,dw}{\int_C e^{-w_d}B_C(w)\,dw}
 =\frac{(d!)^d n!\,|K|^{d+1}m_n(K)}{(n!)^{d+1}|K|^{d+1}}
 =d^d m_n(K),
\]
where $m_n$ denotes the mean volume of the hull of $n+1$ independent uniform points divided by the volume of the body. When K is a simplex the ratio $A_C(w)/B_C(w)$ is constant on the interior, since ray rescalings act transitively and both transform by the same power of the absolute determinant. Equivalently this is the reference $P=\Delta$ after an affine choice of coordinates. Hence (G) would imply $A_C(w)/B_C(w)\le d^d m_n(\Delta)$ for every base P, and the same Laplace identity would give the ordinary n-dimensional conclusion. It is enough to prove (G) for **simple** polytopes P, dense among full convex bodies: approximate by circumscribed polytopes and perturb finitely many supporting constants to avoid meetings of more than n facets; continuity follows by squeezing between homotheties and scaling the embedding integral.

## 2. A sharp linear inequality

Assume $n\ge2$ and let $P_0$ be a polytope with a simple vertex 0, in coordinates in which its incident edges end at the standard vectors. Thus $\Delta\subseteq P_0\subseteq\mathbb R^n_+$. For a full convex body B containing 0, even on its boundary, set
\[
 L(P_0,B)=\int |\det X|\,\mathbf1_{\{XP_0\subseteq B\}}\,dX.
\]
Then
\[
 \frac{L(P_0,B)}{L(\Delta,B)}
 \ \ge\ q(P_0):=\frac{L(P_0,\Delta)}{L(\Delta,\Delta)}
 =\Pr\left\{\max_{p\in P_0}\sum_j p_j R_j\le1\right\},                 \tag{1}
\]
where the $R_j$ are iid $\operatorname{Beta}(n+1,1)$.

Indeed sample the columns $X_j\in B$ with density proportional to $|\det X|$. Their radial gauges $R_j=\inf\{r\ge0:X_j\in rB\}$ have joint CDF $\prod r_j^{n+1}$ for $0\le r_j\le1$, by the separate substitutions $X_j=r_j X_j'$. The event in (1) ensures $XP_0\subseteq B$ by convexity using the points $0,X_j/R_j$ (zero radii are null). For $B=\Delta$ it is also necessary: nonnegative columns have $R_j=\sum_i X_{ij}$. This proves (1); the same proof with any nonnegative determinant power $\alpha$ replaces the beta exponent by $n+\alpha$.

## 3. Sharp corner truncations

Fix $\ell(x)=\sum_i \ell_i x_i$ with each $\ell_i>0$. For a simple full-dimensional polytope P sample $\mathcal T(x)=Xx+b$ among embeddings into $\Delta$ with the determinant density in E. Define
\[
 H(P,\ell)=\lim_{\varepsilon\downarrow0}\varepsilon^{-n}
               \Pr\{\min_{p\in P}\ell(\mathcal T(p))<\varepsilon\}.
\]
Then
\[
 H(P,\ell)\le H(\Delta,\ell)
  =\frac{(n+1)L(\Delta,\Delta)}
         {n!\,(\prod_i\ell_i)\,E(\Delta,\Delta)},                      \tag{2}
\]
with equality only for simplices. In particular (G) holds strictly for fixed simple nonsimplex P and $Q=\Delta\cap\{\ell\ge\varepsilon\}$ for all sufficiently small $\varepsilon>0$, with threshold depending on $P,\ell$. These are genuine sections: add the extra nonnegative affine coordinate $c(\ell-\varepsilon)$ with c small and adjust the last barycentric coordinate; more explicitly choose the first n new coordinates $(1-c\ell_i)x_i/(1-c\varepsilon)$, next coordinate $c(\ell(x)-\varepsilon)/(1-c\varepsilon)$ and last $(1-\sum x_i)/(1-c\varepsilon)$, where $0<c<1/\max_i\ell_i$ and $0<\varepsilon<\min_i\ell_i$.

Proof. For every vertex v let $R_v$ be its outgoing-edge basis matrix, $P_v=R_v^{-1}(P-v)$ and $a_v=|\det R_v|^{-(n+1)}$. Almost surely the minimum occurs at a unique vertex, since vertex ties lie on finitely many null hyperplanes. At fixed image $y=\mathcal T(v)$ the admissible columns of $XR_v$ are precisely the anchored maps
\[
 (XR_v)P_v\subseteq B_y:=(\Delta-y)\cap\{z:\ell(z)\ge0\}.
\]
Thus the unnormalized density of the image of the minimizing vertex at y is
\[
 f_P(y)=\sum_v a_v L(P_v,B_y).
\]
The Jacobian for replacing X by $XR_v$ contributes the inverse nth determinant power, and the extra determinant contributes one more. For $\Delta$ all $n+1$ bases have unit absolute determinant; hence $f_\Delta(y)=(n+1)L(\Delta,B_y)$. At 0, $B_0=\Delta$, and $f_P$ is continuous there from inside $\Delta$: the inclusion tests on finitely many nonzero vertices have boundary ties on null sets and the matrices lie in one bounded set since every $P_v$ contains the coordinate vectors. The zero vertex is always admitted. Consequently
\[
 H(P,\ell)=\frac{f_P(0)}{n!(\prod_i\ell_i)E(P,\Delta)}.
\]

For each interior y, (1) gives
\[
 \frac{f_P(y)}{f_\Delta(y)}
 \ \ge\ \frac{1}{n+1}\sum_v a_v q(P_v)
 \ =\ \frac{f_P(0)}{f_\Delta(0)}.                                  \tag{3}
\]
Integrating proves (2). For strictness assume P is not a simplex. For each v, $M=\max_{p\in P_v}\sum p_i>1$ and every vertex attaining M has at least two positive coordinates, as each coordinate ray ends at $e_i$. For interior y sufficiently near 0 choose independent $W_i\in B_y$ with precisely the i-th lower facet active, i.e. $(W_i)_i=-y_i$ and all other defining inequalities strict. Each such patch exists (take the other coordinates small but much larger than $\max_j y_j$), and its linear span is full since $y_i>0$, so independence is possible successively. Every maximizing vertex p maps by columns $W_i/M$ to a mixture of two or more distinct patches, hence a strict interior point. Every other nonzero vertex does too by adding the residual weight at zero: the lower facets and sum constraint gain slack and the $\ell$ value is positive. We may thus increase the common multiplier $1/M$ a little while preserving membership at all vertices, whereas the radial test in (1) now fails, since every $W_i$ has radial gauge one. This persists on an open set of matrices with nonzero determinant (failure already follows from the strict lower-coordinate gauge bounds). Hence (3) is strict on a positive-volume set, as needed.

The local density minimum at the corner in (3) does **not** by itself compare the masses of arbitrary finite sublevel sets. No limit in (2) is asserted uniform under coalescence of nonsimple vertices, nor is the result a classification of arbitrary n-dimensional sections.


## 4. A tempting ray strengthening fails

One cannot prove (G) by showing that each individual anchored ratio $L(P_v,B_y)/L(\Delta,B_y)$ is nondecreasing along every ray from $y=0$. Take $\ell=\sum x_i$, $y=s e_1$, $0<s<1$, and $P_0=\operatorname{conv}(\Delta,\mathbf1)$. Applying the linear change
\[
  t=\sum_i z_i/(1-s),\qquad u=(z_2,\ldots,z_n)/s
\]
to the target $B_y$ makes it
\[
 Q_a=\{(t,u):0\le t\le1,\ u\ge0,\ \sum_i u_i\le1+a t\},\qquad a=(1-s)/s.
\]
Write $N(a)=L(P_0,Q_a),\ D(a)=L(\Delta,Q_a)$. We show $N/D$ has **positive** right derivative at $a=0$, so that as $s$ increases to 1 the finite-ray ratio cannot be nondecreasing.

For N, the columns $(t_j,u_j)$ are nonnegative, $T=\sum_j t_j\le1$, $\sum_{i,j}u_{ij}\le1+aT$ and individually $\sum_i u_{ij}\le1+a t_j$. Dropping the individual upper bounds gives error $O(a^{1+(n-1)^2})$: if the j-th fails then its coordinate sum lies in $(1,1+a]$, all the other $(n-1)^2$ coordinates of u sum to at most a, and the determinant is bounded. In the relaxed integral scale all u variables by $1+aT$; the Jacobian and determinant give power $n^2-1$. Under the relaxed $a=0$ integral T has CDF $t^{n+1}$ on $[0,1]$ by scaling the entire first row. Therefore
\[
 N'(0+)/N(0)=(n^2-1)(n+1)/(n+2).
\]

For D, put $F(t_1,\ldots,t_n)=\int |\det(t;U)|\,dU$, where the first row is t and the remaining columns of U range independently over the $(n-1)$-simplex of nonnegative sum at most one. This is a convex, permutation-invariant, Lipschitz, positively homogeneous function. Scaling each column's u entries by $1+a t_j$ and factoring each such multiplier out of the determinant gives
\[
 D(a)=\int_{[0,1]^n} F\big((t_j/(1+a t_j))_j\big)\prod_j(1+a t_j)^n\,dt.
\]
Differentiate at zero by a.e. differentiability and dominated convergence. With expectation under density $F/D(0)$,
\[
 D'(0+)/D(0)= n E T -\frac{\int\sum_j t_j^2\partial_j F}{D(0)}
            =(n+2)ET-(n+1).
\]
Here T is again the sum, this time in the cube. Indeed on every upper coordinate face $t_j^2=t_j=1$, and integrating $\sum_j\partial_j(t_j F)$ gives $(n+1)D(0)$ by Euler's identity; the lower faces vanish. Convexity and symmetry imply $(t_i-t_j)(\partial_i F-\partial_j F)\ge0$ at differentiability points by comparing with the transposition. Hence by the weighted Chebyshev inequality,
\[
  \sum_j t_j^2\partial_j F\ge\frac{\sum_j t_j^2}{T}\sum_jt_j\partial_j F
        \ge (T/n)F.
\]
The two formulas give $ET\le n(n+1)/(2n+1)$. Consequently
\[
 D'(0+)/D(0)\le (n^2-1)/(2n+1)\cdot(n+1)<N'(0+)/N(0).
\]
The obstruction persists for rays through the interior by continuity at any two fixed violating values of s. It also persists for simple P: approximate $P_0$ by simple polytopes keeping the n coordinate facets fixed at zero, perturbing the other supporting constants in general position and renormalizing the incident edge lengths to one (which tend to one). To see continuity of L here, Hausdorff convergence and the fixed axes imply convergence of the indicators a.e.: vertex images of $P_0$ other than 0 avoid the finitely many target planes for a.e. matrix, and for feasible matrices with strict inequalities there the portion near 0 is controlled by the unchanged tangent cone. Equivalently one can squeeze the polytopes by homotheties around 0 using the perturbed positive supports. No obstruction to the **pooled** vertex density, the integrated comparison (G), or ordinary Sylvester follows.
