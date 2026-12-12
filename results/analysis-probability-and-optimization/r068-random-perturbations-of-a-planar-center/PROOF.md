# The two perturbed-center conjectures of Lundberg

Consider the planar field
$$
     (\dot x,\dot y)=(y+\varepsilon p_d(x,y),-x+\varepsilon q_d(x,y)),
     \qquad (p_d,q_d)=\sum_{1\le j+k\le d}(a_{jk},b_{jk})x^jy^k
$$
with $0<\varepsilon=\varepsilon_d\to0$. Let $N_d(\rho)$ count limit cycles contained in the open disk of radius $\rho$. Use either of the following laws on the $D=d(d+3)$ coefficients.

* In the **ball model**, the coefficient vector is uniform in the Euclidean unit ball.
* In the **cube model**, the coefficients are independent uniform on $[-1,1]$.

Write $(A_{jk},B_{jk})$ for independent standard Gaussians in the first case, and independent uniforms on $[-1,1]$ in the second. Define
$$
 Z_m=\int_0^{2\pi}\sum_{j+k=2m+1}
     (A_{jk}\cos t+B_{jk}\sin t)\cos^j t\sin^k t\,dt,
 \qquad F(s)=\sum_{m\ge0} Z_m s^m .
$$
Let $X(\rho)$ count the roots of $F$ in $(0,\rho^2)$.

**Theorem.** For every fixed $0<\rho<1$ there is a coupling in which $N_d(\rho)=X(\rho)$ almost surely for all sufficiently large $d$. For some $c_\rho>0$ and all sufficiently large deterministic $d_0$,
$$
      \mathbf E\exp\{c_\rho\sup_{d\ge d_0} N_d(\rho)\}<\infty .
$$
In particular all moments converge. In either model,
$$
      \mathbf E X(\rho)\sim \frac1\pi\sqrt{\log\frac1{1-\rho}}
                  \qquad (\rho\uparrow1).
$$
The first conclusion gives the conjectured $O(1)$ in [Lundberg, §1.2, p. 4](https://arxiv.org/pdf/2007.00724#page=4) for Brudnyi's ball model at $\rho=1/2$, $\varepsilon=1/(40\pi\sqrt d)$. The second proves the [conjecture on p. 6](https://arxiv.org/pdf/2007.00724#page=6) for the limiting series of the cube model. The almost sure convergence in the cube model is already Lundberg's Theorem 1.4. The exponential integrability permits taking expectations in the convergence.

## 1. An analytic return map with an integrable zero bound

For the ball model take one infinite Gaussian array as above and an independent uniform $U$ on $(0,1)$. Divide the degree-$d$ truncation of the array by
$$
 R_d=U^{-1/D}\Big(\sum_{1\le j+k\le d}(A_{jk}^2+B_{jk}^2)\Big)^{1/2}.
$$
Spherical symmetry gives the required law. For the cube take $R_d=1$. Denote the two unscaled polynomials by $P,Q$ and put $\eta=\varepsilon_d/R_d$. Almost surely $\eta\to0$. In clockwise polar coordinates $x=z\cos t,\ y=-z\sin t$, with $t$ now the angle, the radial equation is
$$
      \frac{dz}{dt}=\eta z\frac{a(z,t)}{1+\eta b(z,t)},\qquad
      a=\frac{xP+yQ}{z^2},\quad b=\frac{yP-xQ}{z^2}.
$$
Both apparent singularities at $z=0$ are removable. Choose $\rho<r<R<1$. On $|z|\le R$,
$$
   |a|+|b|\le 2W,\qquad W=\sum_{j+k\ge1}(|A_{jk}|+|B_{jk}|)R^{j+k-1}.
$$
This has finite moments of every order by Minkowski. Moreover for the degree-$d$ truncation $W_d$ one has $\eta W_d\le C_R\varepsilon_d$ deterministically since each scaled coefficient is bounded by one. For all sufficiently large $d$, the denominator is therefore bounded away from zero, the angle is strictly increasing on the real punctured disk, and solutions from $|z|\le r$ stay inside $|z|<R$ for a full turn. Indeed their moduli grow by a factor at most $\exp(C_R\varepsilon_d)$.

By analytic dependence on the initial condition, the return map $P_d^*(z)$ is holomorphic near $|z|\le r$, and
$$
      H_d(z)=\eta^{-1}(P_d^*(z)/z-1),\qquad
      \sup_{|z|\le r}|H_d(z)|\le C_R W_d.
$$
This follows by exponentiating the integrated logarithmic radial derivative, including by continuity at zero. Almost surely $H_d(z)\to F(z^2)$ uniformly there. In fact $a,b$ converge uniformly on the larger disk to their infinite series and the solution stays within $O_R(\varepsilon_d)$ of its initial point. Integrating the limiting $a$ over a full period gives the displayed coefficients after reflecting the angle, with even total degrees vanishing.

There is also a lower bound with no additive remainder,
$$
     |H_d(0)|\ge c |A_{10}+B_{01}|.
$$
The linearization at the origin has eigenvalues $\eta (A_{10}+B_{01})/2\pm i\omega$, with $1/2\le\omega\le 2$ for all large $d$ since the scaled perturbation is $O(\varepsilon_d)$. Its one-turn multiplier is $\exp(\pi\eta(A_{10}+B_{01})/\omega)$. Indeed the matrix exponential at $2\pi/\omega$ is this scalar times the identity, and the angular speed is uniformly $1+O(\varepsilon_d)$, so exactly one turn occurs. This multiplier equals $(P_d^*)'(0)$ by the variational equation at zero. The lower bound follows since $\eta|A_{10}+B_{01}|$ is small.

Every cycle inside the disk yields a distinct positive fixed point below $\rho$. To see this, the angle increases, the trajectory must make a positive integer number of turns, and the return map on real radii preserves order by uniqueness, precluding orbits of higher period. Jensen's formula now gives
$$
    N_d(\rho)\le
     \frac{\log(C_R W/|A_{10}+B_{01}|)}{\log(r/\rho)}.
$$
The sum in the denominator inside the logarithm has bounded density. Cauchy–Schwarz gives the stated exponential moment by taking $2c_\rho<\log(r/\rho)$.

Finally $Z_0=\pi(A_{10}+B_{01})$ has a density and is independent of the remaining coefficients. Conditioning on those coefficients excludes zeros at either endpoint and all multiple real zeros almost surely, since the nonconstant analytic part has countably many critical values. Thus the positive roots below $\rho$ of $F(z^2)$ are simple and finite. Uniform analytic convergence gives exactly one real simple zero of $H_d$ near each, and none elsewhere on $[0,\rho]$. Each produces an isolated cycle entirely inside the disk for large $d$, because its radius changes by $o(1)$ over the turn and the limiting roots are strictly interior. This proves eventual equality.

## 2. A local limit calculation at the critical variance

The $Z_m$ are independent centered variables with log-concave laws (linear images of products of Gaussians or uniforms). Let $v$ be the variance of one array entry. Then
$$
 c_m^2=\operatorname{Var}Z_m=\frac{8\pi v}{m}(1+O(m^{-1})).
$$
Indeed the two pure powers have integrals $2\pi\binom{2m+2}{m+1}/4^{m+1}\sim 2\sqrt{\pi/m}$ with relative error $O(1/m)$. Each other nonvanishing integral has even exponents, both positive. Its ratio to the pure integral is at most $1/(2m+1)$ by the beta integral and log-convexity in the first exponent. There are $O(m)$ such terms. In particular the array variance $v=1/3$ for the cube contributes a factor which cancels from the zero asymptotic.

Put $T=1-s^2$, $J=\log(1/T)$ and $C=8\pi v$. As $s\uparrow1$,
$$
   V=\mathbf E F(s)^2\sim C J,\qquad
   W_1=\mathbf E F'(s)^2\sim C/T^2,\qquad
   \mathbf E F(s)F'(s)\sim C/T.
$$
These follow by summing the power series. The vector $(F/\sqrt V,F'/\sqrt{W_1})$ tends in law to two independent standard normals. Indeed its covariance tends to the identity and the largest norm of a vector coefficient of $Z_m/c_m$ tends to zero, bounded by $O(J^{-1/2}+\sqrt T)$ using $\sup_m\sqrt m\,s^{m-1}=O(T^{-1/2})$. The standardized fourth moments are uniformly bounded by independence of the array entries and expansion of the fourth power. Thus the Lyapunov argument applies to every linear combination, truncating first so that the omitted variance tends to zero.

Write $p_s$ for the density of this normalized vector. It is continuous and log-concave. Indeed the pair of terms $Z_0,Z_1$ alone has a bounded continuous joint density after the invertible linear change, so the full density exists and is continuous. Finite truncations have log-concave densities by Prékopa and their densities converge pointwise by conditioning on the terms of degrees at least two.

For clarity, these properties imply convergence of $p_s$ uniformly on compact sets to the standard Gaussian density and an upper bound $C_1e^{-c_1|x|}$ for all $s$ sufficiently near one. On any fixed disk the density is uniformly bounded below for such $s$. Choose small balls about three vertices of a triangle such that any choices of one point per ball enclose the disk. Each ball receives mass bounded below by weak convergence, hence contains a point of density bounded below. Apply log-concavity. The lower bound $a>0$ on the unit disk also gives a uniform global upper bound, since on the half-size disk about $x/2$ the density is at least $\sqrt{a p_s(x)}$. The same argument and tightness show that $p_s(x)\le a/2$ outside a fixed large disk. Concavity of $\log p_s$ along rays from zero then gives the exponential estimate. The two-sided compact bounds give equicontinuity of the log densities on smaller disks by concavity, and weak convergence identifies every subsequential limit.

Condition on all terms except $Z_0$ and apply the one-dimensional area formula to the nonconstant part of the series. The expected number of zeros per unit $s$ is therefore
$$
      \sqrt{W_1/V}\int_{\mathbb R}|y|p_s(0,y)\,dy
           \sim \frac1{\pi(1-s^2)\sqrt{\log(1/(1-s^2))}} .
$$
Indeed the area formula integrates the density of $Z_0$ at the negative of that part times $|F'(s)|$. Averaging gives the joint-density expression by independence and the continuous density of $Z_1$, and the integral tends to $1/\pi$ by the bounds just proved. Integrating to $s=\rho^2$, using $dJ/ds=2s/(1-s^2)$, proves the theorem.
