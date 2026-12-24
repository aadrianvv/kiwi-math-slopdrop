# A non-Gaussian tangent limit for the $L^p$ surface area of a Poisson polygon

Boundary-origin example accompanying the [interior-origin surface-area theorem](LP-SURFACE.md). This concerns a planar Poisson disk tangent to the adjoined origin.

## Theorem and relevance

Let $K=B((1,0),1)$ be a planar disk tangent to the origin, let $\eta_n$ be a homogeneous Poisson sample of intensity $n$ on $K$, and set $P_n=\operatorname{conv}(\eta_n\cup\{0\})$. For $1/2<p<1$ write $q=1-p$ and use the standard supporting-line convention
$$
 A_p(P_n)=\sum_{F\text{ edge}} |F|\,\operatorname{dist}(0,\operatorname{aff}F)^q,
$$
with value zero for a deficient hull. In particular an edge through zero contributes zero. Parametrize outward normals as $N(\theta)=(-\cos\theta,\sin\theta)$ for $-\pi\le\theta\le\pi$. Put $k(\theta)=1-\cos\theta$ and $A_p(K)=\int_{-\pi}^\pi k^q\,d\theta$.

**Claim.** With $a=n^{-1/3}$ the normalized deficit
$$
 X_a=a^{-1-2q}\big(A_p(K)-A_p(P_n)\big)
$$
converges in law and in its first two moments to an explicit nonnegative, unbounded, square-integrable random variable $X$. In fact there is an $L^2$ coupling. Thus
$$
 \operatorname{Var}A_p(P_n)\sim
   (\operatorname{Var}X)n^{-(2+4q)/3},\qquad 0<\operatorname{Var}X<\infty,
$$
and even after standardization the limit is not Gaussian.

[Schulte and Trapp, EJP 29 (2024), no. 72, Remark 4.6](https://tore.tuhh.de/dspace-cris-server/api/core/bitstreams/8b5ae0f8-fdd4-4333-8ef5-cad70d91fa14/content#page=28) suggest replacing the centered ball by a $C^2$ positively curved body in their two-coordinate result. This example shows that merely having the origin in the body is insufficient if the adjoined-origin model is retained. It does not challenge their proved theorem. The companion gives an affirmative result with the origin in the **interior**. No classification for all boundary bodies or exponents is claimed.

## 1. A deterministic sign and lower bound

For a full-dimensional polygon $0\in P\subset K$ write $h(\theta)$ for its support function and $\delta=k-h\ge0$. Let $S_h=h''+h$ denote the distributional curvature measure in angle, with $h$ in this expression understood as density against $d\theta$. It equals the sum of atoms of mass edge length at the edge normals: between transitions the active vertex gives $h''=-h$, and a derivative jump has magnitude the length of the joining edge. Also $S_k=d\theta$. Thus
$$
 A_p(P)=\int h^q\,dS_h
       =\int\big(h^{1+q}-q h^{q-1}(h')^2\big)\,d\theta .
 \tag{1}
$$
The last equality is integration by parts. On intervals where $h=0$ the energy is set to zero; a nontrivial vertex piece at a zero vanishes linearly, so $h^q$ is absolutely continuous and the singularity in its derivative is integrable. The same formula holds for $k$ by integration by parts away from zero and passage to the limit.

The function $(s,t)\mapsto s^{q-1}t^2$ is convex for $s>0$; for example its Hessian has nonnegative diagonal and determinant $2q(1-q)s^{2q-4}t^2$. The supporting inequality extends to $(0,0)$ with value zero. Also $k^{1+q}-h^{1+q}\ge k^q\delta$. Consequently (1) gives
$$
 \begin{aligned}
 A_p(K)-A_p(P)&\ge
 \int k^q\delta\,d\theta\\
 &\quad+q\int\big((1-q)k^{q-2}(k')^2\delta
             -2k^{q-1}k'\delta'\big)\,d\theta\\
 &=\int\big((1-q-q^2)k^q+2q^2 k^{q-1}\big)\delta\,d\theta\\
 &\ge 2q^2\int k^{q-1}\delta\,d\theta .
 \tag{2}
 \end{aligned}
$$
In the equality integrate by parts and use $(k')^2=2k-k^2$ and $k''=1-k$. The boundary term at zero vanishes because $\delta\le k$ and $k^{q-1}k'\delta=O(|\theta|^{1+2q})$. All terms are integrable; in the last inequality $0<q<1/2$. For deficient random hulls the deficit is also nonnegative by definition.

## 2. The limit on bounded angular scales

Use a single unit intensity Poisson process $\Pi$ on
$\mathcal D=\{(u,z):z\ge u^2/2\}$. Restrict to $2z\ge u^2+a^2z^2$ and map points to $(a^2 z,a u)$. This gives exactly the required Poisson sample on $K$, because $na^3=1$. Denote the support of $P_n$ by $h_a$ and set
$$
 H_a(v)=a^{-2}h_a(av),\qquad
 H(v)=\max\big(0,\sup_{(u,z)\in\Pi}(uv-z)\big).
$$
On every compact interval $H_a\to H$ almost surely uniformly. Indeed a point contributing a nonnegative value to $H_a(v)$ satisfies
$$
 0\le (\sin(av)/a)u-\cos(av)z,\qquad z\ge u^2/2.
$$
For bounded $v$ and small $a$ this confines all relevant points to a fixed bounded box, as does the limiting inequality. Almost surely its finitely many points lie strictly above the parabola and eventually occur in the restriction; their functions converge uniformly. In particular $H$ is locally a finite maximum of affine functions and $H''$ is a locally finite positive measure.

Fix an even smooth cutoff $0\le\chi\le1$, equal to one on $[-1,1]$ and zero outside $[-2,2]$. For $R\ge1$ let
$$
 X_{a,R}=a^{-1-2q}\int \chi(\theta/(Ra))
                 \big(k^q\,d\theta-h_a^q\,dS_{h_a}\big).
$$
On deficient samples set the second term to zero. Such samples have probability $O((1+n)e^{-\pi n})$ and almost surely cease for small $a$ under the coupling (the restrictions increase to $\mathcal D$). Under $\theta=av$, the measure $S_{h_a}$ on this chart pulls back to $a(H_a''+a^2H_a)$ in distributional notation. Hence for each fixed $R$,
$$
 X_{a,R}\ \longrightarrow\
 X_R=\int_{\mathbb R}\chi(v/R)
       \left[(v^2/2)^q\,dv-H(v)^q\,dH''(v)\right]
 \quad\text{in }L^2 .
 \tag{3}
$$
Here $dH''$ denotes integration against the distributional second derivative. To verify the measure passage, uniform convergence gives distributional convergence of the positive measures. On any larger compact interval their masses are uniformly bounded, by testing a smooth majorant of that interval and using $0\le H_a(v)\le a^{-2}k(av)\le v^2/2$. Thus convergence holds against continuous compactly supported functions and also against the uniformly converging weights. The same bounds give deterministic domination for fixed $R$, proving (3).

## 3. Uniform control beyond the tangent scale

We show
$$
 \limsup_{a\downarrow0}\|X_a-X_{a,R}\|_2
 \le C R^{2q-1}(1+\log R)^{2/3}.
 \tag{4}
$$
The exponent $2q-1<0$ is the point of the chosen range. Write $\delta_a=k-h_a$. At every fixed angle, if $\delta_a>t$ then a disk cap of height $t$ is empty, so
$$
 \mathbb P(\delta_a(\theta)>t)\le C e^{-cnt^{3/2}},
 \qquad 0\le t\le 2 .
$$
This follows by integrating the circular cross-sections (the cap area is bounded below by $ct^{3/2}$ on this range). In particular $\|\delta_a(\theta)\|_2\le C a^2$.

For $a\le r\le\pi$ we also have
$$
 \left\|\sup_{r\le|\theta|\le \min(2r,\pi)}
      \delta_a(\theta)\right\|_2
 \le C a^2(1+\log(r/a))^{2/3}.
 \tag{5}
$$
Indeed a net of mesh $a$ on the two intervals needs $O(1+r/a)$ points. If $x$ realizes the support at a net direction $\phi$, let $b=x-(1,0)$, so $|b|\le1$. Then $\delta_a(\theta)\le 1-N(\theta)\cdot b\le 2\delta_a(\phi)+C|\theta-\phi|^2$, by writing $2(1-N\cdot b)=|N-b|^2+1-|b|^2$. Apply the union bound for the net and integrate the resulting tail $\min(1, C(1+r/a)e^{-c t^{3/2}})$ for the rescaled maximum. This gives (5).

The edge measure in each such shell satisfies the deterministic bound
$$
 S_{h_a}(\{|\theta|\le\min(2r,\pi)\})\le C r
 \tag{6}
$$
for full-dimensional samples. A supporting point $x$ at angle $\theta$ satisfies $0\le N(\theta)\cdot x$ and $|x|^2\le 2 x_1$ by the disk condition, hence $|x|\le 2|N(\theta)+(1,0)|\le 2|\theta|$. The contributing edges therefore lie inside the ball of radius $4r$. Their total length is bounded by the perimeter of the polygon intersected with a ball of radius $5r$, which is at most $10\pi r$ by monotonicity of planar convex perimeter (equivalently the Cauchy projection formula).

Put $\psi=1-\chi(\theta/(Ra))$ and $G=\psi k^q$. For fixed $R$ and small $a$, $G$ is smooth periodic. The unnormalized tail integral on full-dimensional samples equals
$$
 \int \delta_a(G''+G)\,d\theta
 +\int \psi(k^q-h_a^q)\,dS_{h_a}.
 \tag{7}
$$
This is distributional integration by parts applied to $S_k-S_{h_a}$. On the support of $G$, $|G''+G|\le C|\theta|^{2q-2}$, using $k\asymp\theta^2$ on $[-\pi,\pi]$ and cutoff derivative bounds. The first term thus has $L^2$ norm at most $Ca^2(Ra)^{2q-1}$ by the pointwise moment bound. Since $0\le k^q-h_a^q\le k^{q-1}\delta_a$, the second term has $L^2$ norm, by (5)–(6) and shells $r=2^jRa\le\pi$, at most
$$
 C a^2\sum_{j\ge0}(2^jRa)^{2q-1}
                 (1+\log(2^jR))^{2/3}
 \le C a^{1+2q}R^{2q-1}(1+\log R)^{2/3}.
$$
Deficient samples cost exponentially little after normalization, so (4) follows.

Equations (3)–(4) make $(X_R)$ Cauchy in $L^2$ as $R\to\infty$, and give $X_a\to X=\lim_{R\to\infty}X_R$ in $L^2$ in the same coupling. The cutoff does not affect the limit. In particular $X$ is nonnegative by (2).

## 4. The limit is nonconstant and unbounded

Fix $B>1$. With probability bounded below by $\exp(-CB^3)>0$ for all small $a$, the cap $\{x\in K:N(Ba)\cdot x>0\}$ contains no Poisson point. Its height is $k(Ba)=O(B^2a^2)$, so its area is $O(B^3a^3)$. Except for the exponentially rare deficient samples, on this event $h_a(\theta)=0$ for $0\le\theta\le Ba$: the intermediate normals belong to the positive cone of $N(0),N(Ba)$ and zero belongs to the polygon. Equation (2) yields
$$
 X_a\ge 2q^2 a^{-1-2q}\int_0^{Ba} k(\theta)^q\,d\theta
 \ge c_q B^{1+2q}.
$$
By convergence in law and the closed-set inequality,
$\mathbb P(X\ge c_q B^{1+2q})\ge e^{-C B^3}$, decreasing the bound if necessary. Since $B$ is arbitrary the limit is unbounded, while it is nonnegative with finite second moment. Its variance is strictly positive, and no nonconstant Gaussian can have this support. The asserted asymptotic variance and failure of a scalar matching-Gaussian approximation follow. Any multivariate convex-set comparison containing this coordinate also fails, by projection onto the coordinate.

This is a boundary-support obstruction, not random sampling on the boundary. All samples except the deterministic origin are taken from the interior-volume Poisson process. The supporting-plane convention is the usual one in [Hoehner, Li, Roysdon and Thäle, §1](https://doi.org/10.1002/mana.202200495). A targeted source search found no matching limit; no priority certificate is claimed.

The local paraboloid support-defect process is a known ingredient; see [Calka–Schreiber–Yukich, §5.1 and Proposition 5.1](https://arxiv.org/pdf/0912.4339#page=27). The claim here is the singularly weighted global surface functional, its square-integrable coupling and non-Gaussian limit at a tangent origin, not novelty of the local Poisson–paraboloid process itself.
