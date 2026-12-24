# Partial volumes, centroids and second moments of high-dimensional Poisson cells

Use [the linear regime](p17b-typical-cell.md), $r=bm$ for fixed $b>0$, $k=1/b$, and set $\rho=b/(2+b)$. In particular $b=1$ gives the typical Poisson–Voronoi cell in dimension $m=n$ and $\rho=1/3$. Identify the section space with $\mathbb R^m$. Take $R=c^{-1/r}$, so $X=\mu(A_x)=(|x|/R)^r$, and use
$$
   dM(x)=\frac{\mathbf1_{x\in Z\cap L}\,dx}{\mathbf EV},
    \qquad \mathbf EM=P,\qquad Y=M(1),\qquad z=\sqrt m\,x/R .
$$
Here $M(f)$ denotes integration, and $v_m$ is the variance equivalent in [the linear case](p17b-typical-cell.md).

## Partial-volume limit

For any finite list of bounded almost everywhere continuous functions $f=f(X,z_1,\ldots,z_d)$ with $d$ fixed,
$$
     (M(f)-P(f))/\sqrt{v_m}\Rightarrow \mathcal G(f)
$$
jointly, with convergence of covariances. The limit is centered Gaussian with
$$
    \mathbf E\mathcal G(f)\mathcal G(g)=\mathbf E[f(B,U)g(B',U')].
$$
Here $B,B'$ are independent gamma variables of shape $k+1/2$ and rate one. Independently of them $U,U'$ are jointly Gaussian standard $d$-dimensional vectors with cross covariance $\rho I_d$. The same result holds using $\sqrt m\,x/|x|$ instead of $z$. In particular a halfspace through zero in the typical Voronoi model gives variance asymptotic to
$$
           v_m\left(\tfrac14+\tfrac1{2\pi}\arcsin(1/3)\right).
$$
For $f=\mathbf1_{z_1\le t}$ convergence holds in continuous functions of $t$ on each compact interval, with covariance the bivariate normal distribution function at correlation $\rho$. For a ball $X\le a$, the limiting fluctuation is the full-volume fluctuation multiplied by $\Pr(B\le a)$. In particular this describes an entire family of partial-volume fluctuations beyond the degeneracy bounds of [Yao (2010)](https://doi.org/10.1239/aap/1275055233).

To prove the assertion, put $w_f(h)=\int\mathbf1_{h\in A_x} f(x)dP(x)$ and $S_f=-\int w_f(d\mathcal P-d\mu)$. The Poisson void formula and independence outside $A_x$ give
$$
 \mathbf E[(M(f)-P(f))S_g]=\mathbf E S_f S_g
                 =\iint f(x)g(y)I(x,y)dP(x)dP(y).
$$
The same covariance for $M$ uses $e^I-1$ instead. For $|f|\le1$ it follows that
$$
   \mathbf E|M(f)-P(f)-S_f|^2\le C\mathbf E_s J^2
                                    \le e^{-c_1m}v_m                 \tag{1}
$$
for some $c_1>0$. Indeed the [angular localization](p17b-typical-cell.md#angular-localization) proves exponential smallness of $\mathbf E_s J^2/\bar J$, separating a compact neighborhood of $u_*=(1+b)/(2+b)$ from its complement. Also $|w_f|\le w$ and $\int w^3d\mu\le e^{-c_2m}v_m^{3/2}$ by [normal approximation](p17b-typical-cell.md#normal-approximation).

Under the probability measure $I(x,y)dP(x)dP(y)/\tau$, the two radii in intensity coordinates converge to $B,B'$ and their directional scalar product $s$ converges to $2u_*-1=\rho$. This follows by the limit $I/J\to\sqrt{XX'}$, domination by $(X+X')/2$ and angular localization. Given these data, the two directions have law $e,se+\sqrt{1-s^2}e'$ for a uniform orthonormal pair. Its first $d$ coordinates scaled by $\sqrt m$ tend to independent standard normal vectors, immediately by orthogonalizing two standard Gaussian vectors and the law of large numbers. The extra radial factors $X^{1/r}$ tend to one. This proves covariance convergence since $\tau\sim v_m$. Taylor expansion of the compensated Poisson characteristic exponent as in the linear case gives the joint normal limit.

For the halfspace process take any interval of length $h$ in the first coordinate. Conditionally on $s,X,X'$ the probability both coordinates lie in it is at most
$$
             C h^2 (XX')^{-1/r}(1-s^2)^{-1/2}.
$$
Indeed the pair $(\sqrt m e_1,\sqrt m e'_1)$ has uniformly bounded density, proportional to $(1-|u|^2/m)_+^{(m-4)/2}$ with normalizer $(m-2)/(2\pi m)$. In the covariance formula bound $e^I-1$ by $J(X+X')e^{(X+X')/2}/2$. The extra radial factors have bounded integrals against this gamma weight for large $m$. Also $\mathbf E_s[J(1-s^2)^{-1/2}]=O(\bar J)$ by the same beta tilt, since the inverse factor has bounded second moment under the tilt and the complement of the compact neighborhood is exponentially small. Thus the normalized second moment of each centered increment is $O(h^2)$, proving tightness by the continuity criterion. The processes themselves are continuous by absolute continuity of the volume measures.

## Simultaneous Gaussian approximation of shape

Let $a=M(z)/Y$ and $C=M(zz^\top)/Y-aa^\top$ be the centroid and covariance matrix in the displayed scaled coordinates, and write $C^\circ=C-(\operatorname{tr}C)I_m/m$. Define deterministic scales
$$
  s_m^2=\operatorname{Var}S_{z_1}/v_m,\qquad
  t_m^2=\operatorname{Var}S_{z_1z_2}/v_m .
$$
Then $s_m^2\to\rho$ and $t_m^2\to\rho^2$. There is a coupling with a standard normal vector $G_m$ and an independent GOE matrix $D_m$ (off-diagonal variance one and diagonal variance two) such that, for every fixed $A>0$,
$$
  \left\|a/\sqrt{v_m}-s_mG_m\right\|_2+
  \left\|C^\circ/\sqrt{v_m}-t_mD_m^\circ\right\|_{\rm F}
                 =o_P(m^{-A}).                                     \tag{2}
$$
The norm on matrices is Frobenius. In particular for the physical centroid $\bar x$,
$$
   \sqrt{m/2}\left(\frac{|\bar x|^2}{R^2v_m s_m^2}-1\right)\Rightarrow N(0,1).
$$
Also $\lambda_{\max}(C^\circ)/\sqrt{m v_m}\to2\rho$ in probability by the GOE edge law. With the finite-dimensional scale $t_m$, the largest eigenvalue has the [GOE Tracy–Widom limit](https://arxiv.org/abs/solv-int/9509007),
$$
   m^{1/6}\left(\lambda_{\max}(C^\circ)/(t_m\sqrt{v_m})-2\sqrt m\right)
           \Rightarrow \mathrm{TW}_1 .
$$
Subtracting $\operatorname{tr}D_m/m=O_P(m^{-1/2})$ from the GOE eigenvalues does not affect that limit.

Here are the details of the approximation. The covariance convergence above extends to coordinate polynomials of degree at most two by uniform integrability. Indeed fixed moments of the $\sqrt m$-scaled directional coordinates are bounded (by the spherical beta integral), also conditional on $s$ for each marginal. The radial factors are controlled by gamma moments using $I\le J(X+X')/2$. This gives the two scale limits. Likewise (1) holds up to polynomial factors for the full arrays of linear and quadratic coordinates, by $|z|\le\sqrt m(1+X)$ for large $m$ and the same exponential gamma weight used for increments. Their centered array divided by $\sqrt{v_m}$ therefore differs from the corresponding array of $S_f/\sqrt{v_m}$ by exponentially little in mean Euclidean norm.

For a quantitative Gaussian coupling of this latter vector, first truncate all weights $f$ to $X\le m^2$. The normalized vector error in mean square is superexponentially small by $I\le(X+X')/2$, the gamma tail and $v_m^{-1}=e^{O(m)}$. Write $u(h)$ for the truncated vector of integrands including normalization. Its dimension $D$ is $O(m^2)$ and
$$
      \int \|u\|_2^3d\mu\le m^{O(1)}v_m^{-3/2}\int w^3d\mu
                            \le e^{-c_3m}.
$$
For any 1-Lipschitz function on $\mathbb R^D$, smoothing with a Gaussian of coordinate standard deviation $\delta$ costs at most $\delta\sqrt D$ in uniform error and gives third directional derivative along any unit vector bounded by $C/\delta^2$, by differentiating twice along that direction after one Lipschitz derivative. For the smooth test, replacing the compensated Poisson integral by a centered Gaussian of matching covariance costs at most $C\delta^{-2}\int\|u\|^3d\mu$. Indeed interpolate from time zero to one with independent compensated Poisson increments of intensity $t\mu$ and Gaussian noise of covariance $(1-t)\int uu^\top d\mu$. The derivative of the expectation is the integrated Taylor remainder after second order, by differentiating the Poisson series and the Gaussian expectation. The truncated integrands are supported on halfspaces with offset bounded by $R(m^2)^{1/r}$, hence finite intensity, justifying differentiation directly. Choose $\delta=e^{-c_3m/4}$. Wasserstein duality gives a coupling with exponentially small mean error. Undo Gaussian truncation by adding the omitted integrand using the same Gaussian random measure (the truncated and full Gaussian vectors can be jointly sampled conditional on the truncated one).

By orthogonal invariance the linear part of this full Gaussian vector is $s_mG_m$, independent of the quadratic part by reflection. Its trace-free quadratic part has law $t_mD_m^\circ$. Indeed coordinate sign flips and permutations make distinct off-diagonal entries uncorrelated with each other and with the diagonal, and make the diagonal covariance exchangeable. Rotating by $\pi/4$ shows that half a diagonal difference has variance $t_m^2$, determining the trace-free diagonal law. Finally $P(z)=0$ and $P(zz^\top)$ is scalar. Since $Y=1+O_P(\sqrt{v_m})$ and the normalized centered arrays have norms at most polynomial in probability, division by $Y$ and subtraction of $aa^\top$ after taking trace-free parts cost only exponentially small errors on the normalized scale. This proves (2).

For scope, [Yao](https://doi.org/10.1239/aap/1275055233) bounds the variance of a partial volume by that of the total volume and obtains high-dimensional degeneracy. This motivates the fluctuation problem considered here. In addition to [the volume searches](supporting/poisson/poisson-prior.md), targeted DataCite and Zenodo checks combining Poisson–Voronoi with partial volumes, centroid fluctuations, inertia tensors and Tracy–Widom limits did not identify a matching law. These checks are incomplete.
