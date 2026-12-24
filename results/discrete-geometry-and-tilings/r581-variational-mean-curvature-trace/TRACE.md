# The exact boundary trace criterion for variational mean curvature on Lipschitz domains

## 1. Statement and scope

Let $\Omega\subset\mathbb R^d$ be bounded and open with Lipschitz boundary, $d=m+1\ge2$. Write $P$ for full Euclidean perimeter and $\nu$ for the measure-theoretic outer unit normal on $\partial\Omega$. A **global variational mean curvature** (VMC) is $H\in L^1(\mathbb R^d)$ such that
$$
               P(\Omega)-\int_\Omega H \ \le\ P(E)-\int_E H
               \qquad\text{for all measurable } E\subset\mathbb R^d .
 \tag{1}
$$
We follow [Schmidt–Schütt, *Variational mean curvatures for general $C^{1,\alpha}$ domains*, Definition 1.1](https://arxiv.org/pdf/2610.24224#page=2). This is a minimizing property for Massari's functional, not a prescribed pointwise boundary trace of $H$.

**Theorem.** Let $1<p<\infty$, $q=p+1$ and $s=(p-1)/(p+1)$. The following are equivalent:

1. Some global VMC of $\Omega$ belongs to $L^p(\mathbb R^d)$.
2. $\nu\in W^{s,q}(\partial\Omega;\mathbb R^d)$, i.e.
$$
        \boxed{\quad
          \int_{\partial\Omega}\!\int_{\partial\Omega}
          \frac{|\nu(X)-\nu(Y)|^{p+1}}{|X-Y|^{m+p-1}}\,
                    d\mathcal H^m(X)\,d\mathcal H^m(Y)<\infty .
        \quad}
 \tag{2}
$$
3. There is a compactly supported field $\xi\in L^\infty(\mathbb R^d;\mathbb R^d)$ with $|\xi|\le1$, $H=\operatorname{div}\xi\in L^p(\mathbb R^d)$ in distributions, and $\int_\Omega H=P(\Omega)$.

In (3) the divergence itself is a compactly supported global VMC. The result applies also for $p\ge d$, and does not require convexity or connected boundary. Necessity of the local version of (2) only uses (1) for variations inside the corresponding chart, with $H$ locally in $L^p$ there.

In particular, this criterion is about existence of an admissible VMC, not about all such functions. It recovers the sufficient range $p<(1+\alpha)/(1-\alpha)$ for $C^{1,\alpha}$ domains in [Schmidt–Schütt, Theorem 1.2](https://arxiv.org/pdf/2610.24224#page=2) just by testing (2). At equality one must test the actual normal, not just its Hölder exponent. Their introduction, pp. 3–4, also discusses the simpler sufficient criterion $\nu\in W^{1-1/p,p}$ via extension with the full derivative of $\xi$ in $L^p$. Their [Lemmas 3.7–3.8 and Remark 3.10](https://arxiv.org/pdf/2610.24224#page=14) already provide related normalized calibration and localization principles. The new assertion here is the exact normal criterion for existence; only the divergence is controlled. The proof does not assume either smoothness of the Lipschitz graph or regularity of minimizers of (1).

We use two classical interior estimates for scalar elliptic equations: De Giorgi–Nash interior Hölder regularity for divergence-form equations with bounded uniformly elliptic measurable coefficients, and the interior $C^{1,\gamma}$ Schauder estimate in divergence form with $C^{0,\gamma}$ coefficients, $0<\gamma<1$. Their application is spelled out in §5. No estimates up to rough boundaries are needed.

## 2. Graph charts

After a rigid motion a chart is the subgraph of a Lipschitz function $f$ over an open ball in $\mathbb R^m$. Write $g=\nabla f$ and
$$
                n(b)=(-b,1)/\sqrt{1+|b|^2}.
$$
On any fixed bounded range of slopes $n$ and its inverse on its image are Lipschitz. The graph map is bi-Lipschitz and its surface Jacobian is bounded above and below. Thus (2) is equivalent to $g\in W^{s,q}_{\rm loc}$ in the base of every chart: use a finite subcover by smaller charts, a Lebesgue number for pairs near the diagonal, and boundedness of the normal for the other pairs. The orientations are chosen separately in each chart.

For sufficiency we may work on $\mathbb R^m$ with $f$ compactly supported and Lipschitz and $g\in W^{s,q}(\mathbb R^m)$. Indeed multiply $f$ by a smooth cutoff supported in the original base and equal to one over a smaller chart, then extend by zero. The product rule preserves this fractional regularity since $0<s<1$, $f$ is Lipschitz and the cutoff support stays away from the original boundary.

## 3. Sufficiency: extension at an adaptive transverse scale

First work with a smooth mollification of this extended $f$, still denoted $f$. Its slope bound and $W^{s,q}$ bound for $g$ are uniform, by convolution. Constants below may depend on $m,p$, the slope bound and fixed kernels, but not on the mollification scale.

Take a nonnegative even smooth probability kernel $\psi$ supported on the unit ball and a probability kernel $\varphi(z)=c(1+|z|^2)^{-M}$ with $2M>m+p+3$. Subscripts denote dilation $\psi_r(z)=r^{-m}\psi(z/r)$ and similarly for $\varphi$. For $0<r\le1$ set
$$
 \begin{gathered}
 F_r=\psi_r*f,\quad G_r=\nabla F_r,\quad v_r=\psi_r*n(g),\quad
 \bar g_r=\varphi_r*g,\\
 a_r(x)=\left(r^2+\int\varphi_r(x-y)|g(y)-\bar g_r(x)|^2\,dy\right)^{1/2},
 \qquad b_r(x)=\int_0^r a_u(x)\,\frac{du}{u}.
 \end{gathered}
$$
We have $r\le a_r\le C$, and for each fixed smooth mollification $a_r=O_f(r)$ by the second moment of $\varphi$. The latter bound is not needed uniformly. We use the following estimates:
$$
 \begin{aligned}
 |\nabla_x a_r|&\le C a_r/r, &
 |\partial_r F_r|+|G_r-\bar g_r|&\le C a_r,\\
 |\nabla_x v_r|+|\partial_r v_r|&\le C a_r/r, &
 |(-G_r,1)\cdot\partial_r v_r|&\le C a_r^2/r .
 \end{aligned}
 \tag{3}
$$
For the first estimate differentiate the weighted variance: the derivative of $\bar g_r$ cancels and $|\nabla\varphi_r|\le C\varphi_r/r$. In $\partial_r F_r=-\int\psi(z)z\cdot g(x-rz)\,dz$ subtract $\bar g_r(x)$ by evenness. The remaining first-order bounds use $|\psi_r|+r|\nabla\psi_r|+r|\partial_r\psi_r|\le C\varphi_r$, cancellation for the kernel derivatives and the Lipschitz bound for $n$. The last estimate uses the extra cancellation
$$
          n(G_r)\cdot(n(g(y))-n(G_r))=-\tfrac12|n(g(y))-n(G_r)|^2 .
$$
Indeed $\partial_r v_r$ is convolution against $\partial_r\psi_r$ of mean zero, and the weighted mean square of $g(y)-G_r(x)$ is $O(a_r(x)^2)$.

Choose $A$ greater by at least one than the constant bounding $|\partial_r F_r|/a_r$. Define two foliations, one on each side of the graph:
$$
          Y_\pm(x,r)=F_r(x)\ \pm A\int_0^r a_u(x)\,du .
$$
They start at $f(x)$, satisfy $a_r\le\pm\partial_rY_\pm\le C a_r$, and $|\nabla_xY_\pm-G_r|\le C b_r$. Their ranges include the vertical intervals from $f(x)$ to $f(x)\pm1/2$ because $a_r\ge r$. Define the field in these coordinates by
$$
               \xi(x,Y_\pm(x,r))=v_r(x).
$$
It satisfies $|\xi|\le1$ and tends on both sides to $n(g(x))$ as $r\downarrow0$. If $v'_r$ denotes the first $m$ **components**, the physical divergence at $(x,Y_\pm(x,r))$ is
$$
       \operatorname{div}_x v'_r+
              \frac{(-\nabla_x Y_\pm,1)\cdot\partial_r v_r}
                   {\partial_rY_\pm}.
$$
The $x$ derivatives on the right are at fixed $r$. By (3) the absolute value is at most $C(a_r+b_r)/r$. The quadratic cancellation in (3) is essential when the vertical scale is small.

On any bounded base region $U$ the $p$-th power of the divergence integrates over both foliations to at most
$$
 C\int_U\int_0^1 r^{1-p}(a_r^q+b_r^q)\,\frac{dr}{r}\,dx
 \ \le\ C'\int_U\int_0^1 r^{1-p}a_r^q\,\frac{dr}{r}\,dx
 \ \le\ C''\big(|U|+[g]_{W^{s,q}(\mathbb R^m)}^q\big).
 \tag{4}
$$
The Jacobian is $|\partial_rY_\pm|\le C a_r$, giving the first bound since $q=p+1$. For the middle bound write $r^{-s}b_r=\int_0^1 v^s(rv)^{-s}a_{rv}\,dv/v$ and use Minkowski in $dr/r$ and $s>0$. For the last inequality replace the minimizing weighted mean $\bar g_r$ by $g(x)$ and apply Jensen for $q/2>1$:
$$
      a_r^q\le C\left(r^q+\int\varphi_r(x-y)|g(y)-g(x)|^q\,dy\right).
$$
Now $\int_0^1r^{1-p}\varphi_r(z)\,dr/r\le C|z|^{-m-p+1}$ by scaling and the decay of $\varphi$, and $q+1-p=2$.

## 4. Traces, gluing and the limit

On an open chart neighborhood compactly inside the slab $|y-f(x)|<1/2$, the computed divergence $H$ is also the distributional divergence across the graph. For a smooth test function $\phi$ compactly supported there,
$$
          \int_{\{y<f(x)\}}(\phi H+\nabla\phi\cdot\xi)
                =\int_{\mathbb R^m}\phi(x,f(x))\sqrt{1+|g(x)|^2}\,dx .
 \tag{5}
$$
Indeed first integrate on the lower side truncated at $Y_-(x,\varepsilon)$; apply the divergence theorem and then let $\varepsilon\downarrow0$. For each fixed smooth mollification, $b_\varepsilon=O_f(\varepsilon)$, $\nabla_xY_-(x,\varepsilon)\to g(x)$, and $v_\varepsilon\to n(g)$ locally uniformly. This gives the right side. The upper side gives the opposite sign, so there is no extra measure on the graph. Integrability up to the graph follows from (4).

Now pass back to the original Lipschitz $f$. Use a fixed smaller bounded chart neighborhood inside $|y-f(x)|<1/4$ for the original function, hence inside all the indicated slabs for sufficiently fine mollifications by uniform convergence. Take a weak-* subsequence of the fields in $L^\infty$ and a weak subsequence of their divergences in $L^p$ by (4). The limits satisfy $|\xi|\le1$ and $\operatorname{div}\xi=H$. Identity (5) passes to the limit: the subgraph indicators converge strongly in every finite $L^a$ on the neighborhood, and on the right the functions converge uniformly and the gradients strongly in $L^1$ on compact subsets. Thus in each original chart we obtain
$$
           \int_\Omega(\phi H+\nabla\phi\cdot\xi)
                                =\int_{\partial\Omega}\phi\,d\mathcal H^m.
$$

Choose finitely many such neighborhoods covering the boundary. Take smooth nonnegative functions $\chi_i$ compactly supported in them with sum one near the boundary and sum at most one everywhere. After undoing the rigid motions, set $\xi=\sum_i\chi_i\xi_i$ extended by zero off the neighborhoods. Then $|\xi|\le1$, and
$$
 \operatorname{div}\xi=\sum_i(\chi_i H_i+\nabla\chi_i\cdot\xi_i)
         \in L^p,\qquad
 \int_\Omega\operatorname{div}\xi=\sum_i\int_{\partial\Omega}\chi_i=P(\Omega).
$$
Thus (2) gives assertion 3, with no restriction on boundary components. Conversely, in assertion 3 use smooth convolutions of the global compactly supported $\xi$. They have norm at most one and their divergences converge in $L^1$ to $H$ since $H\in L^p$ has compact support. Hence $\int_E H\le P(E)$ for every measurable $E$ by the definition of perimeter, including unbounded competitors. Equality on $\Omega$ proves (1).

## 5. Necessity: a comparison on each base ball

Suppose now that (1) holds with $H\in L^p$. Work on a subgraph chart. Let $U$ be a ball compactly contained in the base. Choose $r_0>0$ so that all balls $B=B_r(x)$ with $x\in U$ and $0<r\le r_0$ stay inside this chart's base, and vertical changes on $B$ between the minimum and maximum of $f$ there stay inside the chart. We can restrict $H$ to the bounded chart neighborhood and extend that restriction by zero. Define
$$
 a(x,r)=\left(\dashint_B|g-(g)_B|^2\right)^{1/2},\qquad
 D(y,t)=|H(y,f(y)+t)|+|H(y,f(y)-t)|\quad(t>0).
$$
Use $D=0$ outside the base. Thus $\|D\|_{L^p(dy\,dt)}\le2\|H\|_p$ by vertical translation. Here and below $\dashint$ denotes the average integral and $(g)_B=\dashint_Bg$.

Let $\Phi(b)=\sqrt{1+|b|^2}$. Choose a smooth uniformly convex function $\Psi\ge\Phi$ on $\mathbb R^m$ agreeing with $\Phi$ on a ball larger than the slope range of $f$, with bounded Hessian and third derivatives. For example add a smooth convex nondecreasing function of $|b|$ vanishing on this ball, with second derivative smoothly increasing from zero to one beyond it and then constant one. The radial and tangential eigenvalues of the total Hessian are then bounded above and bounded away from zero.

Let $h=h_{x,r}$ minimize $\int_B\Psi(\nabla h)$ with $h-f\in W^{1,2}_0(B)$. Existence and uniqueness follow by coercivity and uniform convexity. Truncation to the range of $f$ on $\bar B$ cannot increase the integral since $\Psi$ is minimized at zero, so $h$ takes values in that range. Put
$$
 w_{x,r}=h_{x,r}-f,\qquad
 E(x,r)=\dashint_B\int_0^{|w_{x,r}(y)|}D(y,t)\,dt\,dy .
$$
We have
$$
 \dashint_B|\nabla h-g|^2\le C E(x,r),\qquad
 \dashint_B|w_{x,r}|^2\le C r^2 a(x,r)^2 .
 \tag{6}
$$
For the first inequality replace the graph of $f$ over $B$ by $h$ in (1). This gives
$$
 c\int_B|\nabla h-g|^2
 \le\int_B(\Psi(g)-\Psi(\nabla h))
 \le\int_B(\Phi(g)-\Phi(\nabla h))
 \le |B| E(x,r).
$$
The first bound uses stationarity of $h$. To justify the replacement, approximate $w_{x,r}$ in $W^{1,2}_0(B)$ by smooth compactly supported functions, add $f$ and truncate to its range on $\bar B$. These Lipschitz functions agree with $f$ near the edge, and converge strongly in $W^{1,2}$ to $h$ by continuity of truncation. Perimeter differences are graph area differences and converge since $\Phi$ is Lipschitz. The volume integrals against $H$ converge by almost everywhere convergence of subgraph indicators along a subsequence. For the second bound in (6), subtract the affine tangent of $\Psi$ at $(g)_B$ from the energy; its integral is fixed by the trace. Uniform convexity and bounded Hessian give
$$
            \dashint_B|\nabla h-(g)_B|^2\le C a(x,r)^2 .
 \tag{7}
$$
Apply Poincaré to $w_{x,r}$.

The replacements can be taken jointly measurable in center and base variable at each radius used below. Indeed on translating $B$ to the centered ball, the boundary-data functions $f(x+\cdot)$ vary continuously in $W^{1,2}$ by translation continuity. The minimizers depend continuously in $W^{1,2}$ on those functions: subtract the two weak equations and test by the difference of the zero-trace corrections, using uniform monotonicity and the global Lipschitz bound of $\nabla\Psi$, then Poincaré. This supplies jointly measurable representatives, for instance by approximation with simple functions in the center variable.

There is a constant $C$ uniform in the balls such that for $0<\theta\le1/4$,
$$
        a(x,\theta r)\le C\theta\, a(x,r)+C\theta^{-m/2} E(x,r)^{1/2}.
 \tag{8}
$$
Here are details of the interior estimate used. Rescale to the unit ball by $h(x+r z)/r$, preserving the slope. Each partial derivative of the rescaled minimizer is a local $W^{1,2}$ solution of the scalar linear divergence equation with coefficient matrix $D^2\Psi(\nabla h)$ in rescaled coordinates. This follows by difference quotients: the quotient solves the equation with Hessian averaged on the segment between translated gradients, so interior Caccioppoli gives bounded local $W^{1,2}$ norms from the $L^2$ bounds for the quotient. Passage to the limit uses almost everywhere convergence along a subsequence and boundedness of the matrices. Subtract the corresponding constant component of $(g)_B$. De Giorgi–Nash gives an interior $C^{0,\gamma}$ norm on the three-quarter ball bounded by $C a(x,r)$ by (7). Thus the coefficients themselves have a uniformly bounded $C^{0,\gamma}$ norm there by bounded third derivatives and $a(x,r)\le 2\|g\|_\infty$. Interior divergence-form Schauder applied to each of the same scalar solutions now bounds the gradient of each derivative on the half ball by $C a(x,r)$. In dimension $m=1$ the minimizer is affine and this is immediate. Consequently the oscillation of $\nabla h$ on $B_{\theta r}(x)$ is at most $C\theta\, a(x,r)$. Combining with (6) proves (8).

## 6. Summing the comparison without a loss at the critical exponent

Fix $\theta\in(0,1/4)$ sufficiently small, depending only on the constants in (8), $p$ and $m$. Since $a(x,\theta r)\le\theta^{-m/2}a(x,r)$ by testing the larger-ball mean, (8) implies
$$
 a(x,\theta r)^q
 \le (2C\theta)^q a(x,r)^q+C_\theta a(x,r)^{p-1} E(x,r).
 \tag{9}
$$
In fact if the first term does not suffice, use the second term of (8) to bound two powers of $a(x,\theta r)$ and the trivial bound for the remaining $q-2=p-1$ powers. We choose $\theta$ with $\theta^{1-p}(2C\theta)^q<1/2$, possible since $q+1-p=2$.

Let $r_j=r_0\theta^j$, $a_j(x)=a(x,r_j)$ and, for finite $J$,
$$
 S_J=\sum_{j=0}^J r_j^{1-p}\int_U a_j(x)^q\,dx,\qquad
 T_J=\sum_{j=0}^J\int_U
                    (a_j(x)/r_j)^{p-1} E(x,r_j)\,dx .
$$
Integrating (9) and summing gives
$$
                      S_J\le 2S_0+C_\theta T_J .
 \tag{10}
$$
We claim the uniform estimate, with $p'=p/(p-1)$,
$$
                      T_J\le C_\theta\|D\|_p S_J^{1/p'} .
 \tag{11}
$$

Use the probability measure $d\mu(v)=dv/|B_1|$ on the unit base ball, $y=x+r_j v$ in the average defining $E$, and then $x_j=y-r_j v$ to change the center variable to $y$ for fixed $v$. Thus $T_J$ is the integral of $D(y,t)\Xi(v,y,t)$ in $d\mu(v)\,dy\,dt$ for $t>0$, where
$$
 \Xi=\sum_{j=0}^J {\bf1}_{x_j\in U}
            (a_j(x_j)/r_j)^{p-1}
            {\bf1}_{\,0<t<|w_{x_j,r_j}(y)|}.
$$
Terms of zero weight are omitted. Split this sum as $\sum_{\ell\in\mathbb Z}\Xi_\ell$ by requiring for each summand
$$
                     2^\ell r_j a_j(x_j)\le t
                                  < 2^{\ell+1}r_j a_j(x_j).
 \tag{12}
$$
For fixed $(v,y,t,\ell)$ the nonzero weights are comparable within factors depending only on $p$ to $(2^{-\ell}t/r_j^2)^{p-1}$, a geometric progression in $j$. Thus $\Xi_\ell^{p'}$ is bounded by a constant times the sum of the $p'$ powers of its summands: the sum is at most a fixed multiple of the last nonzero weight. This uses $p>1$.

Integrate that power sum, changing $y$ back to $x$ separately in each term. At fixed $j,x$, (12) leaves an interval of length $2^\ell r_j a_j(x)$ in $t$. The average over $v$ of the extra indicator is at most
$$
                   \min\{1,C\,2^{-2\ell}\}
$$
by (6) and Chebyshev, since $|w_{x,r_j}(x+r_j v)|>t\ge2^\ell r_j a_j(x)$. Therefore
$$
 \begin{aligned}
 \|\Xi_\ell\|_{p'}^{p'}&
 \le C_\theta\sum_{j=0}^J\int_U
       (a_j/r_j)^p\,2^\ell r_j a_j\min\{1,C2^{-2\ell}\}\,dx\\
 &\le C_\theta 2^{-|\ell|} S_J .
 \end{aligned}
$$
Minkowski over $\ell$ followed by Hölder against $D$ proves (11). Together (10) and (11) yield
$$
               \sup_J S_J\le C_\theta(S_0+\|D\|_p^p)<\infty .
 \tag{13}
$$

## 7. Recovery of the boundary seminorm

At almost every $x\in U$, by telescoping ball averages and Lebesgue differentiation,
$$
        |g(x)-(g)_{B_{r_j}(x)}|\le C_\theta\sum_{k\ge j}a_k(x).
$$
For $x,y\in U$ with $|x-y|\le r_j$, the two balls of radius $r_j$ overlap in a fixed positive fraction of their volumes. Comparing each mean with the mean on the overlap bounds their difference by $C(a_j(x)+a_j(y))$. Thus for almost every such pair,
$$
                    |g(x)-g(y)|\le C_\theta
                             \sum_{k\ge j}(a_k(x)+a_k(y)).
$$
On integrating for $r_{j+1}<|x-y|\le r_j$ and summing, the part of $[g]_{W^{s,q}(U)}^q$ at distances $\le r_0$ is at most
$$
       C_\theta\sum_{j\ge0}r_j^{1-p}
                    \int_U\left(\sum_{k\ge j} a_k(x)\right)^q dx
       \le C'_\theta\sum_{j\ge0}r_j^{1-p}\int_U a_j^q\,dx<\infty .
$$
The last inequality is the discrete Hardy bound: $r_j^{-s}a_{j+\ell}=\theta^{s\ell}r_{j+\ell}^{-s}a_{j+\ell}$, so Minkowski in the product of counting and base measure applies. Larger distances are harmless by boundedness. This proves the required local boundary regularity. The finite-chart argument in §2 proves (2) and completes the equivalence.
