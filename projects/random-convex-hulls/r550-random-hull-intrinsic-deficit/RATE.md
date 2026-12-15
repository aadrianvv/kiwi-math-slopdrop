# Geometry of the face-process rate

An evaluation of the variational problem (T1) in [TAIL.md](TAIL.md), also applicable to [MODERATE.md](MODERATE.md). This is logically separate from the probabilistic arguments in those notes. We first separate the rate into a local cone factor and a scalar convex optimization on each face. For unweighted normal measure we identify the cone factor using Schneider's coconvex Minkowski theory. In normal dimension two this yields an elementary expression.

## 1. Angular form and local constants

Keep $j,r,a,\beta,g$ and the notation of TAIL. Put $p=a/(a-1)$, let $\sigma$ be unnormalized spherical area in the normal space, and set $\Omega_F=\operatorname{relint}N_F\cap S^{r-1}$. For nonempty closed convex sets $D\subset C_F$ satisfying $D+C_F=D$ write
$$
 \ell_F(D)=\frac1{\kappa_{r-1}}\int_{\Omega_F}
                \inf_{w\in D}(-\theta\cdot w)\,d\sigma(\theta),
 \qquad q_F(D)=\lambda_F(C_F\setminus D).
$$
Define the constants
$$
 \begin{aligned}
 b_F&=\sup\{\ell_F(D): D\text{ as above},\ q_F(D)\le1\},\\
 B_F&=\sup\left\{\int_F s(z)\,dz:
        s\ge0\text{ finite and convex on }\operatorname{relint}F,\quad
                    \int_F g(z)s(z)^a\,dz\le1\right\}.
 \end{aligned} \tag{G1}
$$
Here $dz$ has mass one at a vertex, and $s$ is then just a number. The exact rate is
$$
                  \boxed{I_j=\left(\sum_F (b_F B_F)^p\right)^{1-a}} .
 \tag{G2}
$$
Both suprema are attained. In particular if $g$ equals a constant $g_0$ on all these faces, then
$$
                  I_j=g_0\left(\sum_F |F|_{j-1}\, b_F^p\right)^{1-a}.
 \tag{G3}
$$
For arbitrary continuous positive $g$ the scalar convex optimization in (G1) is retained.

To check the angular factor in $\ell_F$, use the line $E\cap U_F^\perp$ for Haar-almost every $j$-plane $E$. Weight both unit directions of this line by $J_F(E)$. The expected resulting measure is rotationally invariant in $U_F^\perp$ with total mass $2\mathbb E J_F(E)$. Moreover
$$
                 \mathbb E J_F(E)=c_{j,j-1}/c_{d,j-1}.
$$
Indeed project a unit $(j-1)$-volume body in $U_F$ first onto $E$, then onto a uniform $(j-1)$-plane inside $E$. By Kubota the conditional expected final volume is $J_F(E)/c_{j,j-1}$, while unconditionally it is $1/c_{d,j-1}$ by rotational invariance. For $j=1$ use $J_F=1$ and $c_{m,0}=1$. Thus the factor in (T1) after restricting to $\Omega_F$ is
$$
            \frac{2c_{d,j} c_{j,j-1}}{r\kappa_r c_{d,j-1}}
                            =\frac1{\kappa_{r-1}}.
$$
Only one orientation ever belongs to $\Omega_F$. Consequently, for any tuple $A$ of convex, cone-upper finite-cost supports as in §3 of TAIL,
$$
  L(A)=\sum_F\int_F \ell_F(A_F(z))\,dz,\qquad
  I(A)=\sum_F\int_F g(z)q_F(A_F(z))\,dz .
 \tag{G4}
$$
Here $A_F(z)$ is the normal fiber, nonempty on the relative interior; no value on relative boundaries is needed.

## 2. Proof of the factorization and form of the optimizer

Both constants in (G1) are finite and positive. For $b_F$, any $D$ of cost at most one meets a fixed normal ball because $\lambda_F(C_F\cap B(0,R))$ grows as a positive constant times $R^a$. A positive example comes from $C_F\cap\{-\theta_0\cdot w\ge1\}$ for $\theta_0\in\Omega_F$, after rescaling; (3) of POLYTOPE makes its complement bounded and its minimum height uniformly positive on a patch of directions. Compactify closed subsets of the cone as in TAIL. A limit of a maximizing sequence has cost at most one, hence is nonempty, convex and cone-upper (approximate finite points of the limit by sequence points). Its value of $\ell_F$ dominates the limsup by approximating individual points in the infima and using the uniform bound for reverse Fatou. Thus a maximizer $D_F^*$ exists, of cost exactly one by homogeneity. In general,
$$
                         \ell_F(D)\le b_F q_F(D)^{1/a}.
 \tag{G5}
$$
At cost zero $D=C_F$ by closedness and full support. For $B_F$ use a positive constant test function and Hölder:
$$
                   B_F\le\left(\int_F g(z)^{-1/(a-1)}\,dz\right)^{1/p}.
 \tag{G6}
$$
Equality in (G6) holds in particular if $g^{-1/(a-1)}$ is convex on the face, by taking a positive multiple of it.

It suffices to optimize over convex cone-upper supports by TAIL §3. For such a tuple the function $z\mapsto\ell_F(A_F(z))$ is finite, nonnegative and convex on $\operatorname{relint}F$, because each linear height infimum is convex there by convexity of the joint support. Apply (G1) to this function and (G5) pointwise. With $I_F$ the corresponding face contribution in (G4) we obtain
$$
               L(A)\le\sum_F b_F B_F I_F^{1/a}
                            \le S^{1/p} I(A)^{1/a},\qquad
               S=\sum_F(b_F B_F)^p.
 \tag{G7}
$$

Conversely let $s\ge0$ be finite and convex on $\operatorname{relint}F$. Take the joint support with normal fibers $s(z)D_F^*$ there, using $C_F$ at scale zero, and then take the closure in $F\times C_F$. This support is convex and cone-upper. Indeed dilates of $D_F^*$ are nested decreasingly in the positive scale since $D_F^*+C_F=D_F^*$, and Minkowski interpolation of two fibers gives the fiber at the interpolated scale, also when either scale is zero. Convexity of $s$ gives the required inclusion. Closure does not change interior fibers by continuity of $s$ and closedness of $D_F^*$ at positive scale, and at zero scale the fiber was already maximal. The contributions in (G4) are exactly $b_F\int_F s$ and $\int_F g s^a$.

Now take profiles of unit weighted cost approaching each $B_F$, multiplying them by $(b_F B_F)^{1/(a-1)}$. The resulting tuples have cost $S$ and their objective tends to $S$. Rescale each tuple to objective one. Together with (G7) this proves (G2). Equality in (G7) for the minimizer from TAIL forces every $I_F>0$ by equality in finite-dimensional Hölder. On each face the normalized integrated height then attains $B_F$ and has unit weighted cost. Thus optimal profiles exist. Using them in the preceding construction, followed by the common scaling $1/S$, gives the unique optimal support by TAIL. In particular (G6) gives (G3) when $g$ is constant on these faces.

## 3. Ordinary normal measure and the elementary codimension-two formula

Suppose $\beta=0$, so $a=r$. For a cone $C=C_F$ let $K_C$ be the unique closed convex subset of $C$ with finite complement volume in $C$ whose surface area measure on $\Omega_F$ is $\sigma|_{\Omega_F}$. Existence and uniqueness are [Schneider, *Minkowski type theorems for convex sets in cones*, Theorems 1 and B](https://arxiv.org/pdf/2008.07248#page=3); the prescribed spherical measure is finite. Write $Q_F=|C_F\setminus K_{C_F}|_r$. This is positive since the entire cone has zero area measure on these interior normal directions. Also $K_C+C=K_C$: for each $v\in\operatorname{int} C$ and large $m$ there are points of $K_C$ at distance at most $\sqrt m$ from $mv$, since the corresponding balls lie in $C$ and their volumes diverge. Taking convex combinations with any fixed point of $K_C$ in proportion $1/m$ and passing to the limit gives addition of $v$; use closedness for all of $C$.

For any admissible $D$ of positive finite cost, [Schneider, *A Brunn–Minkowski theory for coconvex sets of finite volume*, (27)–(28)](https://arxiv.org/pdf/1706.03573#page=16) applied to $C\setminus K_C$ and $C\setminus D$ gives
$$
       \frac1r\int_{\Omega_F}\inf_{w\in D}(-\theta\cdot w)\,d\sigma(\theta)
                    \le Q_F^{(r-1)/r} |C\setminus D|_r^{1/r}.
$$
Indeed the left side is the first mixed covolume by the area-measure formula, and the inequality is the reversed first Minkowski inequality. Equality holds at $D=K_C$ and its dilates. Hence
$$
                    b_F=\frac r{\kappa_{r-1}} Q_F^{(r-1)/r}.
$$
For uniform sampling on $K$ the rate becomes
$$
                   I_j=\frac{(\kappa_{r-1}/r)^r}
                      {|K|_d\,(\sum_F |F|_{j-1} Q_F)^{r-1}} .
 \tag{G8}
$$
This is geometric but need not be elementary in general.

If $j=d-1$, the normal cone coordinates are two-dimensional. Let $\alpha_F\in(0,\pi)$ be the opening angle of the **inward** wedge $C_F$. The unit disk tangent to both rays from inside the wedge has center on the bisector at distance $\csc(\alpha_F/2)$ from the apex. Adding $C_F$ to this disk gives $K_{C_F}$: the remaining arc has precisely the normals in $\Omega_F$ up to endpoints, with arclength equal to the angle measure, and the other boundary pieces are rays with endpoint normal directions. The complement is bounded and has area
$$
                       Q_F=\cot(\alpha_F/2)-(\pi-\alpha_F)/2 ,
$$
the sum of the two right triangles from the apex to the tangencies and center, minus the unit circular sector of angle $\pi-\alpha_F$. Therefore in the uniform case
$$
       I_{d-1}=
          \frac{1}{|K|_d\sum_{\dim F=d-2}|F|_{d-2}
                 [\cot(\alpha_F/2)-(\pi-\alpha_F)/2]} .
 \tag{G9}
$$
The intrinsic volume here is $V_{d-1}$, i.e. half the surface area. For the full surface-area deficit the quadratic rate constant in (G9) must be divided by four.
