# Programming Steklov conductivities on arbitrary fixed embedded fillings

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending. This generalization uses the isolated conducting tubes from the [flat programmable theorem](steklov-fixed-boundary-programmable-conductivity.md). It drops flatness, a global projection chart, and a global choice of normal in that manuscript.

**Theorem.** Let \(M^n\subset\mathbb R^m\), \(m>n\ge3\), be any smooth compact connected embedded manifold with nonempty smooth boundary \(\Sigma\). Let \(g\) be its induced metric and \(\mathcal B\) any smooth \(g\)-self-adjoint uniformly positive endomorphism of \(TM\). There exist smooth normal sections \(f_H\) along \(M\), vanishing on a neighborhood of \(\Sigma\) and tending uniformly to zero, whose embedded normal images \(M_H=\{x+f_H(x):x\in M\}\) satisfy
\[
 \frac{\sigma_k(M_H)}H\longrightarrow\sigma_k(M,g;\mathcal B)
       \quad (k=0,1,\ldots),\qquad
 \frac{\operatorname{Vol}_n(M_H)}H\longrightarrow
                              \int_M\operatorname{tr}\mathcal B\,dV_g.       \tag{1}
\]
Here the limiting Steklov problem uses the energy \(\int_M g(\mathcal B\nabla_g u,\nabla_g u)\,dV_g\) and the unchanged boundary measure \(dS_g\). The original embedding, ambient space, and boundary subset are fixed; the filling topology is not changed. In particular, taking \(\mathcal B=I\) gives the optimal linear order of first Steklov frequency in filling volume for every such embedded background, not merely flat fillings. The linear order is sharp: any ambient coordinate with nonconstant boundary trace, after subtracting its boundary mean, is an admissible test with intrinsic gradient bounded by one, so \(\sigma_1\le C_\Sigma\operatorname{Vol}_n\).

**Prior.** The fixed-embedded-boundary *unboundedness* question posed by [Colbois–Girouard–Gittins, arXiv:1711.06458, Remark 1.7](https://arxiv.org/abs/1711.06458) already has the general claim of [Jin, October 2026, Theorem 1.1](https://github.com/MColbrook/AIM/blob/24edaadc6bb272737d8da0745c662c992db07b22/research/solutions/112-fixed-embedded-boundary-steklov/paper/manuscript.tex), using intrinsic deformations and relative Nash–Kuiper. Their work does not give the trace-volume formula, the sharp linear order or programmable effective Steklov spectrum by normal sections. [Duncan–Elliott–Pavliotis–Stuart, arXiv:1311.1007, Proposition 2](https://arxiv.org/abs/1311.1007) uses the surface Dirichlet cell tensor in forward diffusion homogenization, with normalization by the mean interior surface density. [Braides–Cancedda–Chiadò Piat, arXiv:1511.04250](https://arxiv.org/abs/1511.04250) programs effective metrics for *curve* energies on oscillating surfaces. Neither gives (1).

## 1. Local conductivity in an arbitrary chart

In an \(n\)-dimensional parameter chart with reference metric matrix \(g(x)\), a rank-one graph gradient \(v\) produces the Dirichlet coefficient \(\sqrt{\det(g+vv^\top)}(g+vv^\top)^{-1}\). With \(v=H\theta\) and after division by \(H\), its limit is
\[
 a_{\infty,g}(\theta)=\sqrt{\det g}\,|\theta|_{g^{-1}}
 \left(g^{-1}-\frac{g^{-1}\theta\theta^\top g^{-1}}{|\theta|_{g^{-1}}^2}\right)
\]
with value zero at \(\theta=0\). The normalized finite-\(H\) matrix exceeds this limit by a nonnegative matrix of norm at most \(C_g/H\), uniformly in \(\theta\): conjugate by \(g^{1/2}\) and use the two graph eigenvalues in the flat construction. If \(g\) and \(g^{-1}\) are bounded, these constants are uniform in \(x\).

Write \(D(x)\) for the desired positive coefficient matrix in coordinates including the density, so that \(p^\top Dp=\sqrt{\det g}\,g(\mathcal B g^{-1}p,g^{-1}p)\) for a covector \(p\). Then
\[
                     \operatorname{tr}(gD)=\sqrt{\det g}\operatorname{tr}\mathcal B .
\]
Decompose \(D(x)=\sum_i w_i(x)e_i e_i^\top\) into a fixed finite list of unit rational directions with smooth nonnegative weights as in the programmable flat theorem. Choose their disjoint periodic transverse tube bumps \(\psi_i(y)\). Set
\[
 q_i(x)=\frac{\sqrt{\det g(x)}}{g(x)(e_i,e_i)}
                  \int_{\mathbb T^n}|\nabla_y\psi_i|_{g(x)^{-1}}\,dy>0,\qquad
             \phi(x,y)=\sum_i\frac{w_i(x)}{q_i(x)}\psi_i(y).                \tag{2}
\]
The denominators are smooth: on each nonzero fixed \(\nabla_y\psi_i(y)\) all \(x\)-derivatives are controlled by constants times that vector's Euclidean length; at its zeros the entire integrand is zero for every \(x\).

On the \(i\)-th tube, \(\theta=\nabla_y\phi\) annihilates \(e_i\), and dual Cauchy–Schwarz gives
\[
 p^\top a_{\infty,g}(\theta)p\ \ge\
      \frac{\sqrt{\det g}\,|\theta|_{g^{-1}}}{g(e_i,e_i)}(p\cdot e_i)^2.
\]
One way to see it is to subtract from \(p\) its \(g^{-1}\)-projection along \(\theta\), which leaves evaluation at \(e_i\) unchanged. Equality holds at \(p=(p\cdot e_i)g e_i/g(e_i,e_i)\). The tube weight is independent of longitudinal coordinate; along every full longitudinal loop the average of a periodic corrector derivative is zero. Integrating gives the lower cell coefficient \(D\). For the upper bound, for each \(\xi\) use on the support of the \(i\)-th bump gradient a corrector with transverse constant differential
\[
                    (\xi\cdot e_i)\frac{g e_i}{g(e_i,e_i)}-\xi .
\]
This covector annihilates \(e_i\), so it is a transverse affine correction inside that tube. Cut it off inside the tube while keeping it unchanged near the bump support. Its \(y\)-gradient has norm \(O(|\xi|)\) uniformly in \(x\); outside all supports \(a_{\infty,g}=0\). This attains the lower bound for \(a_{\infty,g}\). Consequently the finite-\(H\) locally periodic cell tensor satisfies \(D\le D_H\le D+CH^{-1}I\). Likewise the normalized cell volume tends to
\[
               \int_{\mathbb T^n}\sqrt{\det g}\,|\nabla_y\phi|_{g^{-1}}\,dy
                      =\sum_i w_i\,g(e_i,e_i)=\operatorname{tr}(gD).       \tag{3}
\]

## 2. Disjoint chart cores, normal graphs, and their elliptic bounds

Take a finite smooth triangulation of \(M\) relative to \(\Sigma\), sufficiently subdivided that each closed \(n\)-simplex sits in a coordinate chart, and parametrize it by its standard closed affine simplex \(\Delta_\ell\). We use the smooth triangulation convention in which each simplex parametrization is a smooth embedding up to its faces, with full rank on its closure; thus the pulled-back \(g\) is smooth and nondegenerate there. Boundary components are unions of chart faces. Use the construction (2) separately on each \(\Delta_\ell\), and choose a smooth unit ambient normal field to \(M\) over its chart. Normal fields on different cells need not agree.

Write \(T_{\ell,t}(x)=(1-t)x+t b_\ell\) for affine contraction toward its barycenter. Let \(\delta=\delta_H=c_0 H^{-3}\), and choose a cutoff \(\rho_{\ell,H}\) equal to 1 on \(T_{\ell,2\delta}\Delta_\ell\) and zero near every original simplex face (it may be obtained by multiplying smooth cutoffs of barycentric coordinates). Define on that cell the scalar height \(h=H\varepsilon\rho_{\ell,H}(x)\phi_\ell(x,x/\varepsilon)\) and multiply by the chosen normal. Extend by zero near faces and glue the disjoint open-simplex sections. This is a smooth normal section vanishing near all of \(\Sigma\), since for each fixed \(H\) the zero neighborhoods cover the finite skeleton. For small uniform height it is embedded by the tubular neighborhood theorem (using a smooth collar extension across \(\Sigma\) if desired); unbounded slope does not obstruct an embedded section. Its uniform displacement is \(O(H\varepsilon)\).

On a cell with base parametrization \(X(x)\) and normal \(\nu(x)\) the graph metric is exactly \(g(h)+dh\otimes dh\), where \(g(h)=(dX+h\,d\nu)^\top(dX+h\,d\nu)\): cross terms with \(\nu\) vanish because \(dX\) and \(d\nu\) are perpendicular to \(\nu\). At fixed \(H\) as \(\varepsilon\to0\), \(g(h)=g+O_H(\varepsilon)\); on the contracted core the gradient is \(H\nabla_y\phi(x,x/\varepsilon)+O_H(\varepsilon)\). Dividing energy by \(H\), local coefficient errors against the intended cell coefficients thus go to zero there. Throughout the filling the normalized energy density lies between \(cH^{-2}\) and \(C\) times the base energy density for sufficiently small \(\varepsilon\) at each fixed \(H\), with constants independent of \(H\). This follows from bounded \(g(h)\) and inverse, \(|dh|\le C H\), and the graph eigenvalue formula in an orthonormal frame.

## 3. Lower convergence without assuming trace agreement of separate cores

At each fixed \(H\), take \(\varepsilon\to0\) along a liminf sequence of the rescaled \(k\)-th eigenvalue and the first \(k+1\) corresponding eigenfunctions. Their base \(H^1(M)\) norms are bounded at fixed \(H\) by the elliptic lower bound and the orthonormal boundary traces. Extract weak limits with strong boundary \(L^2\) limits. The locally periodic core liminf in the companion applies on each contracted simplex (the slow flux divergence is retained), giving total core limiting \(D\)-energy no larger than the liminf rescaled eigenvalue times \(|z|^2\) for any fixed coefficient vector \(z\in\mathbb R^{k+1}\) of a linear combination. The normalized eigenvalues are bounded independently of \(H\) by fixed smooth test functions and the uniform upper bound on coefficients.

Pull the weak limit on each core back by \(T_{\ell,2\delta}\) to its whole original simplex. Its \(D\)-energy changes by a factor at most \(1+C\delta\), since the contraction is \(O(\delta)\)-close to the identity in \(C^1\) and \(D\) is smooth uniformly positive. On any face \(F\) of that simplex, the pulled-back trace differs from the trace of the original fixed-\(H\) weak limit on \(F\) by a quantity bounded in squared \(L^2(F)\) by \(C\delta H^2\) times its normalized energy bound. Indeed along \(T_{\ell,t}(x)\) for \(x\in F,\ 0\le t\le2\delta\), Cauchy–Schwarz first supplies the factor \(2\delta\). The chart map from \(F\times[0,2\delta]\) to the thin transverse pyramid has Jacobian bounded above and below (the barycenter has strictly positive altitude above every face, and \(1-t\) is close to 1). Integrating over \(F\) and using the global \(H^{-2}\) lower bound proves the estimate. The estimate holds for Sobolev functions by smooth approximation in the simplex collar. At each shared face the original fixed-\(H\) limit was one \(H^1(M)\) function, so its two traces agree. Hence the jumps of the pulled-back traces tend to zero, and on the true boundary the pulled-back traces approach the original orthonormal traces.

For clarity, energy bounds alone on the separate cores do not control their independent constants. On each pulled-back simplex, subtract its mean and use the simplex Poincaré and face trace inequalities; the resulting \(H^1\) norm and each face trace are uniformly bounded by its gradient. On a simplex touching \(\Sigma\) along a face the mean is bounded because its trace norm on that face is bounded. Across each internal shared face the difference of the two means is bounded by the two bounded centered traces plus their small jump (the face has positive area). The finite simplex adjacency graph through codimension-one faces is connected, since the interior of the connected manifold remains path-connected after avoiding the codimension-at-least-two skeleton. Thus all means are bounded. Extract weak \(H^1\) limits on every simplex as \(H\to\infty\), with strong \(L^2\) traces on every face. The vanishing jumps imply matching traces, so the limits glue to \(H^1(M)\) (integration by parts on each coordinate simplex cancels the shared-face boundary terms). Their global boundary traces remain orthonormal. Weak lower semicontinuity of the \(D\)-energies and the variational characterization prove the spectral liminf in (1).

## 4. Upper convergence and volume

For a finite smooth test space on \(M\), apply the usual periodic recovery correction \(\varepsilon\chi_j(x,x/\varepsilon)\partial_j u\) separately in each chart, cutting it off to zero off the \(2\delta\)-core and taking it fully on the \(3\delta\)-core. This creates one smooth function equal to the original near all simplex faces, hence with exact global boundary trace. On the core-side transition use convexity of the squared conductivity norm, so its limiting energy is bounded by the uncorrected and fully corrected averaged coefficients, which are both uniformly bounded. Off the core the uncorrected gradients have energy \(O(\delta)\) over each chart layer by the global upper bound. Slow-variable and cutoff derivative remainders vanish as \(\varepsilon\to0\) at fixed \(H\), uniformly on the finite test space. Summing these estimates over finitely many cells and using \(D_H\to D\) uniformly proves the matching spectral limsup.

By periodic averaging and (3) each chart core has limiting normalized volume tending to its desired intrinsic trace integral, while the total omitted volume after normalization is \(O(\delta)\) by the uniform gradient bound. Choose a single small \(\varepsilon_H\) for each \(H\) as in the flat theorem for diagonal convergence of all fixed spectral indices and volume, with \(H\varepsilon_H\to0\). This proves (1), with all limits taken first at fixed \(H\) in the fast scale and then in the contrast.