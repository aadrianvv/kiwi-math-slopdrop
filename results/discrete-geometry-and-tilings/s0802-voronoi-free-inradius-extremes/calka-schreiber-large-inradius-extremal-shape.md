# Sharp largest protrusions and the change of law when a large Poisson cell is recentered

[Calka (2002), Theorems 4–5 and 9–10](https://lmrs.univ-rouen.fr/sites/lmrs.univ-rouen.fr/files/styles/circumradius.pdf) gives planar conditional outer-radius formulas for the typical Poisson–Voronoi and Crofton cells and upper tails away from the critical power. [Calka–Schreiber (2005), pp. 1626–27, Result A](https://projecteuclid.org/journals/annals-of-probability/volume-33/issue-4/Limit-theorems-for-the-typical-PoissonVoronoi-cell-and-the-Crofton/10.1214/009117905000000134.pdf#page=2) recalls the planar power-scale result, and [Calka (2009), §0.3.2 and (0.15)](https://lmrs.univ-rouen.fr/sites/lmrs.univ-rouen.fr/files/styles/0109chapter2-4.pdf#page=17) gives higher-dimensional power-scale estimates. We obtain the actual logarithmically enlarged critical thickness, its Gumbel window for a *fixed* center, the spatial extreme process, and a different law for the *smallest enclosing ball* with free center. The covering representation itself is Calka's; the homogeneous covering input is Janson's. This is one cell-shape package, not the spatial maximum taken over many different tessellation cells. Calka–Yukich's [uniform-interior random-hull announcement](https://www.mathematics.uni-bonn.de/him/video-recordings/tp_2024_01_ws_1_video) is also a distinct model.

### 1. Centered outer radius and arbitrary positive anisotropy

Let \(d=m+1\ge2\), let \(d\sigma\) be surface area on \(S^m\) (total \(\omega_m\)), and let \(f>0\) be Hölder with \(\int f\,d\sigma=1\). Take Poisson halfspaces \(\{x:x\cdot u\le p\}\) with intensity
\[
 \gamma p^{\alpha-1}\,dp\, f(u)d\sigma(u),\qquad \alpha,\gamma>0 .
\]
Condition on no \(p<r\), optionally appending a bounded number of extra halfspaces at distance \(r\) with normals independent of the outside process. This describes the Poisson–Voronoi typical cell at its nucleus, with \(\alpha=d,\ f=1/\omega_m,\ \gamma=2^d\lambda\omega_m\) for spatial intensity \(\lambda\), since the bisecting plane of a point with polar radius \(2p\) has support distance \(p\). It describes the centered Crofton cell with \(\alpha=1\) and any even \(f\) as above, where the mean number of hyperplanes hitting \(B(0,r)\) is \(\gamma r\). In those models the no-inner-plane condition is \(R_{\mathrm{in},0}\ge r\); the exact conditioning \(R_{\mathrm{in},0}=r\) is the outside process plus the one nearest halfspace, by independence of later points of the marked Poisson process after its first radial arrival.

Fix \(k\ge1\). Let \(R_{r,k}\) be the worst centered outer radius after deleting at most \(k-1\) halfspaces; \(k=1\) is the actual cell. Let \(Y=\sqrt{U}\) with \(U\) uniform on \([0,1]\), \(v_m\) be the unit \(m\)-ball volume, and write
\[
 \theta=\frac m{m+2},\quad \nu=\frac{m+2}2,\quad b=v_m\mathbb E Y^m=\frac{2v_m}{m+2},\quad
 B_r=\frac{\gamma b f_*}2 r^\alpha,\qquad
 D=\frac{c_m(\mathbb E Y^{m-1})^m}{(k-1)!(\mathbb E Y^m)^{m-1}},
\]
where \(f_*=\min f\), and \(c_m\) is the Janson ball constant given in [Penrose (2023), (3.1), Lemma 7.2](https://link.springer.com/article/10.1007/s00440-022-01182-5). Write \(F=f/f_*\). Let \(u_r\) be the unique large positive root of
\[
 \frac D b B_r^\theta u_r^{m+k-1-\theta}e^{-u_r}
       \int_{S^m} F^{m+k-1}e^{-u_r(F-1)}\,d\sigma=1. \tag{1}
\]
Then
\[
 B_r\left(\frac{2(R_{r,k}-r)}r\right)^\nu-u_r \ \Longrightarrow\ G,
 \qquad \Pr(G\le x)=e^{-e^{-x}}. \tag{2}
\]
Under isotropy, \(L_r=\theta\log B_r\) and
\[
 u_r=L_r+(m+k-1-\theta)\log L_r+\log(D\omega_m/b)+o(1). \tag{3}
\]
In particular at \(k=1\) the thickness is asymptotic in probability to
\(\frac r2(\theta\log B_r/B_r)^{2/(m+2)}\) under arbitrary \(f\). The planar Voronoi order is \(r^{-1/3}(\log r)^{2/3}\); for the planar Crofton cell it is \(r^{1/3}(\log r)^{2/3}\).

**Proof.** At radius \(r+s\) a plane with \(p\in[r,r+s]\) excludes directions in a spherical cap about \(u\) of angular radius \(\arccos(p/(r+s))\). Robust containment in the ball is squeezed by full open and closed \(k\)-coverage of the sphere: along a ray any \(k\) strict exclusions prevent escape despite \(k-1\) deletions, while fewer than \(k\) non-strict exclusions permit escape by deleting them and increasing the radius slightly, since only finitely many planes have \(p\le r+s+1\). The open/closed difference may be sandwiched by a further \(1+o(1/u_r)\) radius perturbation. Points with \(p>r+s\) are irrelevant. The shell's directions are Poisson with intensity \(\gamma r^{\alpha-1}s(1+O(s/r))f\,d\sigma\). Conditional on a direction, \(T=(r+s-p)/s\) has density \(1+O(s/r)\) uniformly on \([0,1]\); its quantile coupling gives \(T=U(1+O(s/r))\) even at small positive \(U\). Thus the cap radius is \(aY(1+O(s/r))\), \(a=\sqrt{2s/r}\).

Apply the relative-box and inhomogeneous marked covering lemmas in [the companion §§1–2](../s0567-boundary-hausdorff-density-laws/sonnleitner-nonuniform-hausdorff-gumbel.md), with \(\rho(z)=\gamma r^{\alpha-1}s f(z)\). They give exponent \(\int D\rho \mu^{m+k-2} e^{-\mu}\,d\sigma\), \(\mu(z)=\rho(z)b a^m=F(z) B_r a^{m+2}\). For \(u=B_r a^{m+2}=u_r+x\), the exponent is exactly the left side in (1) with \(u\) in place of \(u_r\). As there, a shrinking neighborhood of a minimizer gives a polynomial lower bound for the integral, so \(u_r=\theta\log B_r+O(\log\log B_r)\), the tilted measure concentrates at \(F=1\), and the ratio of the two exponents tends to \(e^{-x}\). The relative radius and intensity changes above are \(O(s/r)=o(1/u_r)\), so they do not alter the limit. Appended halfspaces each affect a region of radius \(O(a)\) at this threshold. On any such cap, a net of mesh \(a/u_r^2\) has \(O(u_r^{2m})\) points; an originally undercovered point there implies one of those points has fewer than \(k\) covers after eroding each cap radius by the mesh. The pointwise mean is at least \(u_r-o(1)\). The union bound \(O(u_r^{2m+k-1}e^{-u_r})=o(1)\) holds uniformly in the chosen contact direction, so the extra planes do not change the result. Solving (1) when \(F=1\) gives (3).

For a stationary anisotropic Poisson hyperplane mosaic with the indicated even positive density this also applies to the typical cell at its **actual incenter**, conditional on inradius \(r\). By [Schneider–Weil, Theorem 10.4.6 and the anisotropic extension following its proof](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=499), conditional on inradius \(q\) the centered typical cell is constructed from the Poisson process outside \(B(0,q)\) plus \(d+1\) independent-of-it tangent planes. The density hypothesis makes the general-position requirement hold. By [their Theorem 10.4.8](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=501), its true inradius has rate \(\gamma\) exponential distribution in this normalization (the void probability of the inball), so conditioning on inradius at least \(r\) instead replaces \(r\) by \(q=r+O_{\mathbb P}(1)\), negligible on the window of (2) for \(\alpha=1\). In general, at the power-law first radial arrival the comparable overshoot is \(O_{\mathbb P}(r^{1-\alpha})\). More explicitly, on the window \(s\asymp r(u_r/B_r)^{1/\nu}\), either overshoot changes \(B_r(2s/r)^\nu\) by \(o_{\mathbb P}(1)\) since \(u_r r^{1-\alpha}/s\to0\). The root in (1) changes by \(O(|\log(q/r)|)\), from the logarithmic derivative in \(u\) being at most \(-1/2\) for large \(u\).

### 2. Spatial extremes and the genuinely free enclosing ball under isotropy

Set \(f=1/\omega_m\), \(k=1\), \(s_r=\frac r2(u_r/B_r)^{1/\nu}\), \(q_r=s_r/(\nu u_r)\). Let \(\rho_r(z)\) be the boundary radius in direction \(z\) from the designated center, and let \(R_r^{\mathrm{free}},W_r\) be the radius and center of the smallest enclosing Euclidean ball. Then jointly
\[
 \left(\frac{R_r^{\mathrm{free}}-r-s_r}{q_r},\,\frac{W_r}{q_r}\right)
 \ \Longrightarrow\ (T,V),\qquad
 T=\inf_{v\in\mathbb R^d}\ \sup_{(z,x)\in\Xi}(x-v\cdot z), \tag{4}
\]
where \(\Xi\) is Poisson on \(S^{d-1}\times\mathbb R\) of intensity \(d\sigma_0(z)e^{-x}\,dx\) with \(\sigma_0=\sigma/\omega_m\), and \(V\) is the almost surely unique minimizer. The normalized *fixed*-center radius has limit \(\sup_\Xi x\) jointly on this same process; in the limit the free radius is strictly smaller almost surely, and its limit law is not a location-scale Gumbel law.

Here are the additional spatial and optimization steps. For \(X_r(z)=(\rho_r(z)-r-s_r)/q_r\) and any fixed mark bounds \(-A<H\), use the same disjoint trimmed mesoscopic cubes as in the marked covering proof, at a multiplier large enough that cap data up to threshold \(r+s_r+q_rH\) cannot cross the trim from outside its cube. Centers in different cubes are independent; put one mark on a cube at the maximum \(X_r\) over its trimmed target and give it a fixed representative direction in that cube. Marks may be clipped above \(H\), since all tail tests \(x<H\) see only planes arriving by that upper radius. Uniformly in the cubes, (3) of the companion gives exceedance probability \((1+o(1))|Q| e^{-x}/\omega_m\) at each fixed \(x\in[-A,H)\), since the intensity is uniform and
\(B_r(2(s_r+q_r x)/r)^\nu=u_r+x+o(1)\).
Here \(|Q|\) is spherical volume; uniform Euclidean frozen approximation gives the same relative factor as before. Differences at finitely many height thresholds, and independence, give the Poisson limit of the marked point measures on bounded height windows (triangular arrays, with each cube of vanishing probability). Finite partitions of the sphere with boundary of zero spherical volume are enough, since cube diameter tends to zero and the total limiting intensity on each such strip is finite. The omitted strip has no point above \(-A\) with probability tending to one by the net bound (5) in the companion. On each relevant height window, the bounded number of extra contact caps is also ineffective: use the footprint of their caps at the upper mark and the vacancy bound at the lower mark, as in §1. The ordinary centered maximum is tight by (2), allowing the upper mark bound to grow after taking \(r\to\infty\).

For each fixed bound \(K\) and \(|v|\le K\),
\[
 \max_{y\in C_r}|y-q_rv|
   =r+s_r+q_r\sup_z(X_r(z)-v\cdot z)+o(q_r)
\]
uniformly. The endpoint of each radial segment, not the origin, gives the maximum, and the expansion of \(|\rho_r(z)z-q_r v|\) has error at most \(C_K q_r^2/r=o(q_r)\) since \(\rho_r(z)\ge r\). In the supremum the marks below \(-A\) can be dropped on the event that the centered maximum exceeds \(-A+2K\), whose probability tends to one as \(A\to\infty\). Within a retained cube, the effect of replacing its direction by the representative is \(O(K\ell)\). The marked point convergence thus gives convergence jointly with the centered maximum, as a random function of \(v\) on each compact set with the uniform norm.

To localize minimizers, choose \(d+1\) disjoint small open directional caps about a regular simplex. For some \(c>0\), any choice of one direction per cap satisfies \(\min_i v\cdot z_i\le-c|v|\) for all \(v\). With probability arbitrarily close to one, each of these caps has a mark \(\ge-A\), first choosing \(A\) large by the Poisson limit. In the finite model this gives actual boundary points, with the same bound after a fixed shrink of the directional caps. For all \(v\), even unbounded, \(|\rho_r(z)z-q_r v|\ge\rho_r(z)-q_r v\cdot z\). Thus any near minimizer has bounded \(|v|\) in probability by comparing to the tight centered maximum. This gives the same coercivity for the limiting optimization. For the finite body uniqueness of the center follows from the strict squared-norm midpoint inequality. The limit objective is locally a maximum of finitely many planes. At any minimum its active directions positively span: \(0\) is in their convex hull by the elementary minimum/subgradient criterion, no set of at most \(d\) random directions in general position can contain \(0\) in its convex hull, and no \(d+2\) of the marked planes meet at one \((t,v)\) since their heights have a joint density. Thus the active \(d+1\) directions enclose \(0\) in their interior, and every nonzero displacement strictly increases at least one active plane. This proves uniqueness of \(V\), and localization plus compact uniform convergence and uniqueness prove (4). The ball with free center strictly wins in the limit because at \(v=0\) the largest mark is unique with a positive gap to the second; moving a little toward its direction decreases the objective.

### 3. Explicit free limiting law

Let \(Z(v)=\int e^{-v\cdot z}\,d\sigma_0(z)\), and let
\[
 A(v)=\frac{1}{(d+1)!}
 \int_{\{0\in\operatorname{int}\operatorname{conv}(z_1,\ldots,z_{d+1})\}}
 \left|\det\!\begin{pmatrix}1&z_1^\top\\\vdots&\vdots\\1&z_{d+1}^\top\end{pmatrix}\right|
 e^{-v\cdot\sum_i z_i}\prod_{i=1}^{d+1}d\sigma_0(z_i).
\]
The joint density in (4) is
\[
 f_{T,V}(t,v)=A(v)e^{-(d+1)t}\exp[-e^{-t}Z(v)]. \tag{5}
\]
Indeed the active tuple with its \(d+1\) heights \(x_i=t+v\cdot z_i\) is unique up to permutations; conditional on its presence the remaining Poisson process must have no \(x>t+v\cdot z\). Its void probability is the last factor in (5), and the displayed determinant is the height-coordinate Jacobian. Conversely a positive-spanning tuple with that void condition is minimizing, by the active-plane argument.

In particular \(E=e^{-T}Z(V)\) is independent of \(V\), has \(\operatorname{Gamma}(d+1,1)\) law, and \(V\) has density \(g(v)=d!\,A(v)Z(v)^{-d-1}\). This follows by the monotone change of variable in (5), and \(g\) is continuous and positive at \(0\) (take simplex neighborhoods). It also shows precisely why the new limit is not Gumbel. Since \(Z(v)\ge1\), equality uniquely at \(0\), and \(Z(v)=1+|v|^2/(2d)+O(|v|^4)\), the Gamma tail and Laplace's formula give, as \(w=e^{-t}\to\infty\),
\[
 \Pr(T\le t)\sim \frac{g(0)(2\pi d)^{d/2}}{d!}\, w^{d/2}e^{-w}.
\]
For the outside of any fixed neighborhood of zero, radial symmetry and monotone growth of \(Z\) bound the Gamma tail there by \(O(w^d e^{-(1+c)w})\) against the probability density of \(V\); inside use the quadratic expansion. No location-scale Gumbel law has this left tail.
