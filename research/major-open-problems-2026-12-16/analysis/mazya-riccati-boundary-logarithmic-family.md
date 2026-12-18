# Maz’ya Problem 54: rigorous existence for every boundary logarithmic parameter

**Theorem (existence, not exhaustion of other solutions).** Let \(\Omega\subset\mathbb R^2\) be any smooth bounded domain, \(O\in\partial\Omega\), and \(A\) a smooth strictly positive-definite quadratic coefficient matrix on \(\overline\Omega\). For **every \(C\in\mathbb R\)** there is a nonnegative classical solution
\[
 \Delta u+\nabla u^T A(x)\nabla u=0,\qquad
 u|_{\partial\Omega\setminus\{O\}}=0
\]
with the exact non-tangential asymptotic
\[
 u(r,\theta)=\kappa\log(1/r)+\phi(\theta)+C+O_{\theta_*,C}(r^\sigma)
 \qquad(\theta_*\le\theta\le\pi-\theta_*,\ \theta_*>0), \tag{1}
\]
for some \(\sigma>0\). Use orthonormal flattened coordinates near \(O\) so that \(A_0=A(O)\) in these axes and \(\theta\in(0,\pi)\); original Euclidean polar coordinates at the tangent yield the same statement, perhaps lowering \(\sigma\). The profile is explicitly given by the scalar phase ODE in §1, normalized by \(\phi(\pi/2)=0\), and
\[
 (1+\kappa\lambda_1)(1+\kappa\lambda_2)=4,\qquad \kappa>0, \tag{2}
\]
where \(\lambda_1,\lambda_2\) are the eigenvalues of \(A(O)\). Distinct \(C\)'s give distinct solutions. Any bounded solution with the same punctured boundary data is zero. We do **not** prove uniqueness at fixed \(C\), that every unbounded solution has (1), or the full boundary-layer expansion from the formal theory.

**Exact comparison.** [Maz’ya 2018 §6.8 Problem 54, p.28 of PDF](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=28) (also [author version p.28](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=28)) states the diagonal case with smooth positive \(\alpha,\beta\) on the **closed** domain and asks for classification by an arbitrary logarithmic constant; its first alternative is printed \(u=0\) on \(\partial\Omega\), although punctured trace is already zero. This proves the existence part for the full smooth nondegenerate printed geometry/coefficients (and SPD cross-terms). [Maz’ya–Slutskiĭ 2004, (0.10), (0.14)](https://users.mai.liu.se/vlama82/pdf/article2.pdf#page=5) construct a **formal/asymptotic solution** including boundary layers and arbitrary \(C\), and identify the interior angular ODE; their definition of asymptotic solution is in terms of residuals, not existence of an exact PDE solution. The phase quadrature below evaluates that ODE at opening angle \(\pi\). [Maz’ya 2022/23 chapter](https://doi.org/10.1007/978-3-031-12244-6_35) restates an asymptotic conjecture (public abstract; no access to full chapter in this search). Zeroualia’s recent power-growth example to a looser interior-positive reading uses coefficient degeneration at the singular point, outside the author's closed-domain strictly positive assumptions. No exact arbitrary-domain existence theorem was located in the targeted search. Priority provisional; specifically credit the old angular profile/formal free parameter.

## 1. The exact frozen half-plane profile

In local orthonormal flattened coordinates \(x=r(\cos\theta,\sin\theta)\), the equation is
\[
 {\cal R}_x(u):=a(x):D^2u+\ell(x)\cdot\nabla u+\nabla u^TQ(x)\nabla u=0 ,
\]
where \(a(0)=I,\ Q(0)=A_0\succ0\), \(a-I,Q-A_0=O(r)\) and \(\ell=O(1)\); \(Q\) and \(a\) are smooth positive matrices. These are just the chain rule under a smooth boundary-straightening chart with derivative orthogonal at \(O\). Set \(e_r=(\cos\theta,\sin\theta),e_\theta=Je_r\). Put \(F_0(\omega)=e_r(\omega)^T A_0 e_r(\omega)>0\).

With \(s=\log(1/r)\), an exact frozen solution \(U=\kappa s+\phi(\theta)\) is obtained from \(p=\arctan(\phi'/\kappa)\), \(\psi=\theta-p\). The equation is \(p'=-\kappa F_0(\psi)\), i.e.
\[
 \psi'=1+\kappa F_0(\psi),\qquad \psi(0)=-\pi/2.
\]
Indeed \(\nabla U=r^{-1}[-\kappa e_r+\phi'e_\theta]=-\kappa r^{-1}(\cos p)^{-1} e_r(\theta-p)\), while \(r^2\Delta U=\phi''=\kappa(\cos p)^{-2}p'\). The right pole is at \(\theta=\pi\) exactly when \(\psi(\pi)=3\pi/2\), so
\[
 \pi=\int_{-\pi/2}^{3\pi/2}\frac{d\omega}{1+\kappa F_0(\omega)}
     =\frac{2\pi}{\sqrt{(1+\kappa\lambda_1)(1+\kappa\lambda_2)}}.
\]
The standard last integral follows by diagonalizing and \(\tan\omega\) on each quadrant. The elapsed \(\psi-\theta\) is strictly increasing; hence \(p\) stays in \((-\pi/2,\pi/2)\) in the strip. Let \(\beta_0=e_\theta(0)^TA_0 e_\theta(0)\) and \(d=\min(\theta,\pi-\theta)\). The phase crosses both endpoints transversely with \(p'=-\kappa\beta_0\), and
\[
 \phi'=\frac1{\beta_0\theta}+O(1)\quad(\theta\downarrow0),
 \qquad \phi'=-\frac1{\beta_0(\pi-\theta)}+O(1)\quad(\theta\uparrow\pi).
\]
Thus \(\phi=\beta_0^{-1}\log d+O(1)\), bounded above, with \(|\nabla U|\asymp r^{-1}d^{-1}\), \(|D^2U|=O(r^{-2}d^{-2})\). The actual local residue satisfies \(|{\cal R}_x(U)|\le C_0r^{-1}d^{-2}\le C_1 r|\nabla U|^2\).

## 2. A strict linearized radial barrier

In \((s,\theta)\) coordinates the linearization at \(U\) for the frozen equation is \(r^{-2}\mathcal L\), with
\[
 \mathcal L=\partial_s^2+\partial_\theta^2+2B_s\partial_s+2B_\theta\partial_\theta,\quad
 B_s=\kappa A_{rr}-A_{r\theta}\phi',\quad
 B_\theta=-\kappa A_{r\theta}+A_{\theta\theta}\phi',
\]
where \(A_{ij}\) are the polar components of \(A_0\). Let \(\nu>0\) be proportional to \(\exp\int 2 B_\theta\); it vanishes quadratically at both ends by the pole expansions, with positive limiting coefficients. The \(\nu\)-average \(m\) of \(B_s\) is **strictly positive**. To see this, solve the same phase ODE at variable \(k\) close to \(\kappa\) and let \(\theta_1(k)\) be its first right pole, characterized by \(\psi(\theta_1;k)-\theta_1=\pi/2\). Differentiation of the smooth ODE gives \(\partial_k\psi(\theta;k)>0\) for \(\theta>0\), and \(\partial_\theta(\psi-\theta)>0\); hence \(\theta_1'(\kappa)<0\). Set \(q(\theta;k)=k\tan(\theta-\psi(\theta;k))\). Differentiating its angular Riccati equation in \(k\) at \(\kappa\) gives \((\nu\partial_k q)'=-2\nu B_s\). The left pole is fixed and its leading residue \(1/\beta_0\) is independent of \(k\), so \(\nu\partial_kq\to0\) there. At the right pole, \(q(\theta;k)=-1/[A_{\theta\theta}(\theta_1(k))(\theta_1(k)-\theta)]+O(1)\). Transversal analyticity of the phase makes this simple-pole expansion differentiable in the moving pole, and \(\lim_{\theta\uparrow\pi}\nu\partial_kq\) has the strict negative sign of \(\theta_1'(\kappa)\). Integration proves \(m>0\).

Solve \(\chi''+2B_\theta\chi'=2(B_s-m)\) using \(\chi'=2\nu^{-1}\int_0^\theta\nu(B_s-m)\). Because \(B_s=O(1/d)\) and the full weighted mean is zero on the right, \(\chi'\) is bounded at both ends; more precisely it extends smoothly there (analytic simple-pole coefficients times \(\nu/d^2\) analytic and positive give the weighted integral a double zero at each end). Normalize \(\chi\) by any additive constant. Then
\[
 \frac{\mathcal L(e^{-\lambda s}e^{\lambda\chi})}{e^{-\lambda s}e^{\lambda\chi}}
 =-2\lambda m+\lambda^2(1+|\chi'|^2)<0
\]
uniformly for small fixed \(0<\lambda<1\). For any \(c\in(0,1)\), the angular operator on \((\sin\theta)^{-c}\) starts with \(c(c-1)d^{-c-2}\) at both ends, since the radial drift is only \(O(1/d)\). Thus for small \(\eta>0\) the barrier
\[
 \zeta=r^\lambda(e^{\lambda\chi}+\eta(\sin\theta)^{-c})
\]
satisfies \(L_U\zeta=r^{-2}\mathcal L\zeta\le -b\,r^{\lambda-2}d^{-c-2}\). In the middle this follows by a small bounded perturbation of the strict estimate; near endpoints the singular term has the favorable strict sign. We have \(|\nabla\zeta|\le C r^{\lambda-1}d^{-c-1}\), \(|D^2\zeta|\le C r^{\lambda-2}d^{-c-2}\). Consequently the variable-coefficient linearization differs by at most \(C r^{\lambda-1}d^{-c-2}\) and is still strictly negative throughout a fixed small half-disk.

## 3. Ordered local and global barriers, with all constants \(C\)

For any additive parameter \(C\), in that small half-disk
\[
 w_-=\max(U+C-B\zeta,0)
\]
is a subsolution for \(B\ge1\) large: before clipping its residual is \({\cal R}_x(U)-B L_{x,U}\zeta+B^2\nabla\zeta^TQ\nabla\zeta\ge0\), since \(r^{\lambda-2}d^{-c-2}\gg r^{-1}d^{-2}\) by \(\lambda<1\). Here \(\max\) of subsolutions is allowed; alternatively use the smooth lower branch only in its positive region. Take \(B\) large so that this lower barrier vanishes in an entire outer annular collar of the chosen small chart, and extend it by zero to all of \(\Omega\). It also vanishes near each true boundary point off \(O\), since \(U\to-\infty\) on the flattened rays for fixed \(r>0\).

For the local upper barrier take
\[
 H=F_\gamma(U+C),\qquad F_\gamma(z)=\gamma^{-1}\log(1+e^{\gamma z}),
\]
where \(0<\gamma\) is small enough that \(Q-\gamma a\) is uniformly positive, \(\gamma\kappa\le1/2\), and \(\gamma(|C|+\sup|\max(\phi,0)|)\le1\). For any \(v\),
\[
 {\cal R}_x(F_\gamma(v))/F_\gamma'(v)
 = {\cal R}_x(v)-(1-F_\gamma'(v))\,\nabla v^T(Q-\gamma a)\nabla v.
\]
For \(v=U+C\), the extra factor is \(\gtrsim r^{\gamma\kappa}\ge r^{1/2}\), uniformly in \(\theta\) and independently of \(C\) with the indicated choice of \(\gamma\). It dominates the \(O(r)|\nabla U|^2\) residue in a fixed small chart. Hence \(H\) is a supersolution there, \(H\ge w_-\), and tends zero on the two rays off \(O\).

**Exterior uniform bound by a log-sum supersolution.** Fix small \(0<r_0<r_1\) in the chart, with \(L_0=a:D^2+\ell\cdot\nabla\) and \(h\) its harmonic cap measure in the half-disk \(r<r_1\): boundary values \(0\) on the diameter, \(1\) on the semicircle, no need for continuity at their two joins. Then \(0<h<1\) inside and \(q_0=\sup_{r=r_0}h<1\) by the strong maximum principle and zero continuous trace at the two radius-\(r_0\) endpoints. If \(k\) is so large that \(ka-Q\succeq0\), \(V=M_1+k^{-1}\log h\) is a supersolution for every constant \(M_1\), by the chain rule. Log-sums at the lower exponent \(\gamma\) preserve supersolutions:
\[
 S=\gamma^{-1}\log(e^{\gamma H}+e^{\gamma V}).
\]
Indeed with weights proportional to the two exponentials, the residual is the weighted average of the two residuals plus the weighted gradient variance with quadratic form \(\gamma a-Q\preceq0\). This identity includes the linear drift.

Consider any nonnegative exact solution on a smooth truncation excluding a small neighborhood of \(O\), with zero true-boundary data and artificial data between \(w_-\) and \(H\). Set \(M_j\) to its maximum on the half-circle of radius \(r_j\). Exterior comparison with a constant gives \(M_1\le M_0\). With \(M_1\) in the just-defined \(V\), \(S\) dominates the solution on the cap \(r=r_1\), the real boundary and the artificial inner boundary; hence it dominates in between. If \(H_0=\sup_{r=r_0}H\), this gives
\[
 e^{\gamma M_0}\le e^{\gamma H_0}+q_0^{\gamma/k}e^{\gamma M_1}
 \le e^{\gamma H_0}+q_0^{\gamma/k}e^{\gamma M_0}.
\]
The positive deficit \(1-q_0^{\gamma/k}\) bounds both cap maxima independently of how close the truncation is to \(O\). Thus on the exterior the solution is uniformly bounded, and on the interior it is bounded by the above \(S\) with a fixed upper bound for \(M_1\). The comparison is classical: for two smooth solutions/barriers subtract equations, which produces a linear equation with positive-definite principal coefficient and a first-order term; any positive maximum when boundary ordering holds is on a compact interior set with bounded drift. Subsolution clipping is handled by restricting a putative positive excess to the smooth positive branch, since the solution is nonnegative.

## 4. Exact exhaustion and the profile

Take smooth truncations agreeing with the original boundary off shrinking chart neighborhoods and excluding \(O\) (round the two cut joins; no changes are needed outside the two small joining regions). Take smooth data \(g\) on the artificial arc between \(w_-\) and \(H\); for example use \(F_\Gamma(U+C)\) with \(\Gamma\ge\gamma\) there, multiplied by a smooth cutoff to zero near the joins where \(w_-=0\). Indeed \(F_\Gamma\ge\max(U+C,0)\) and \(F_\Gamma\le F_\gamma\). Take \(g=0\) on the remaining true boundary.

For clarity, finite-truncation existence uses only standard scalar linear elliptic theory, via the homotopy \(\Delta u+t\nabla u^TA\nabla u=0,\ 0\le t\le1\), on the original smooth domain coordinates with this fixed data. The weak/strong maximum principles give \(0\le u\le\max g\). For \(t>0\), harmonic extensions of \(e^{t k_-g},e^{t k_+g}\), \(0<k_-\le\lambda_{\min}(A)\) and \(k_+\ge\lambda_{\max}(A)\), sandwich \(u\) after taking \((t k_\pm)^{-1}\log\). This follows from the opposite signs of the Laplacians of \(e^{t k_\pm u}\). It uniformly bounds boundary gradients along the homotopy, also at \(t=0\) since \((e^{tk_\pm g}-1)/(tk_\pm)\) has bounded smooth norms. For \(w=|\nabla u|^2\), the differentiated equation and \(|D^2u|^2\ge(\Delta u)^2/2\) give
\[
 \Delta w+2t A\nabla u\cdot\nabla w\ \ge c t^2w^2-C t w^{3/2}
\]
on the fixed truncation. Taking the maximum yields a uniform bound on \(t|\nabla u|\), so the PDE right-hand side has size at most \(C|\nabla u|\). The linear Dirichlet \(W^{2,p}\) estimate and interpolation absorb this gradient term, bounding \(W^{2,p}\), then \(C^{1,\alpha}\) and \(C^{2,\alpha}\) by Sobolev embedding and Schauder. This gives closedness; openness follows from the invertible linearized Dirichlet operator (linear elliptic estimate and maximum principle). Thus each exact truncation exists.

Those solutions are above \(w_-\) and below the locally uniform bound from §3. On any compact interior ball the same differentiated inequality at \(t=1\) applied at the maximum of a cutoff-square times \(w\) gives a local gradient bound free of the truncation: if \(z=\chi^2 w\), the terms with derivatives of \(\chi\), including the drift, give \(c z^2\le C_{\chi}(z+z^{3/2})\) after multiplying by \(\chi^2\) at the maximum. Linear elliptic interior estimates and a diagonal subsequence give a classical limit. Its true boundary value at each point different from \(O\) is zero: on a small fixed boundary neighborhood the solutions are uniformly bounded, and \(e^{k_+u}\) is subharmonic with boundary 1 on the true-boundary portion. Compare with the harmonic function 1 on this portion and a uniform constant on the artificial sides. This tends to 1 at the boundary point and bounds the solutions there.

The limit is squeezed between \(w_-\) and \(S\) with a fixed bounded cap constant \(M_1\). On each compact angular sector in \((0,\pi)\), \(w_-=U+C-O(r^\lambda)\) for small \(r\); \(H=U+C+O(r^{\gamma\kappa})\), and \(0\le S-H=O(r^{\gamma\kappa})\) as \(0<h\le1\). This proves (1), with \(\sigma=\min(\lambda,\gamma\kappa)\). Finally any solution bounded also at \(O\) must be zero, by the opposite harmonic comparisons for its bounded positive transforms \(e^{k_\pm u}\): they have boundary value \(1\) off a single point, which has zero harmonic measure. This last assertion does not imply classification of unbounded solutions.
