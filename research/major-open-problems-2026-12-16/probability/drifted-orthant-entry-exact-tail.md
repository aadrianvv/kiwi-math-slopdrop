# The exact first-entry tail for drifted Brownian and lattice walks into an orthant

Research draft, 18 December 2026. Let \(X(t)\) start at a fixed \(x\) outside the closed positive orthant, and let \(\tau\) be its first entry there (integer times only in the lattice case). Consider either:
* Brownian motion with arbitrary positive definite covariance matrix and drift \(\mu\in\mathbb R^d\); or
* a walk on \(\mathbb Z^d\) with iid finite-support increment vectors, of mean \(\mu\), whose increment law gives positive probability to \(0,e_i,-e_i\) for every \(i\).

Coordinates need not be independent in either case. The Brownian theorem is equivalently for any nondegenerate simplicial target cone after an invertible linear change of coordinates.

**Theorem.** In every fixed dimension and for every such start:
1. If some \(\mu_i<0\), then \(\Pr_x(\tau>t)\sim\Pr_x(\tau=\infty)>0\).
2. If all \(\mu_i\ge0\) and \(J=\{i:\mu_i=0\}\ne\varnothing\), then \(\Pr_x(\tau>t)\sim C(x)t^{-p_J/2}\) with \(0<C(x)<\infty\). Here \(p_J\) is the homogeneous Brownian Dirichlet exponent of the exterior of the orthant in the \(J\)-coordinates, after whitening their marginal covariance. In particular \(p_J=1\) for \(|J|=1\). For the lattice walk, the same exponent uses the increment covariance of that marginal.
3. If all \(\mu_i>0\), put \(F(\theta)=\log E_0e^{\theta\cdot X(1)}\) and \(f_i=\min_{s\le0} F(s e_i)\). Then
\[
       \Pr_x(\tau>t)\sim C(x)t^{-3/2}\exp\{t\max_i f_i\},
       \qquad 0<C(x)<\infty.
\]
For Brownian motion \(f_i=-\mu_i^2/(2\Sigma_{ii})\). All tied minimizing-cost channels contribute additively. The formulas in the proof specify the constants, as convergent expectations at deterministic times with an exponentially small truncation error.

This addresses the fixed-dimensional drift direction of [Humbert–Raschel, p. 3](https://arxiv.org/pdf/2411.17023#page=3); no joint large-dimension/drift limit is asserted. [Garbit–Raschel 2014](https://arxiv.org/abs/1311.1459) gives the Brownian interior-drift and driftless cases on normal cones, and treats the boundary and exterior drift cases (Theorems D/E) under real-analytic spherical boundary. In the strictly positive drift case the nearest points are on flat facets, so the power \(3/2\) is also suggested by their local boundary analysis. The result here includes all corners with two or more zero drifts and higher-dimensional non-smooth exterior cones. [Garbit–Raschel 2016](https://arxiv.org/abs/1306.6761) focuses on the exponential rate for **convex** survival cones, not the nonconvex exterior and the exact polynomial prefactor above. For the centered input we use [Bañuelos–Smits](https://www.math.purdue.edu/~banuelos/Papers/cones.pdf) and [Denisov–Wachtel 2015, Theorems 1 and 3 with bounded-step Remark 4](https://arxiv.org/pdf/1110.1254#page=7). The one-dimensional killed local limit is classical and cited below.

## 1. A cutoff lemma that tolerates dependence between coordinates

Under a reference law of the indicated Brownian or lattice type, let \(J\ne\varnothing\) be a retained set of coordinates and suppose all omitted coordinates have strictly positive mean drift. Write \(D_J=\{y:\min_{i\in J}y_i<0\}\). Let \(g\), \(0\le g\le1\), be a terminal weight on \(D_J\), extended by zero elsewhere. Define the marginal killed expectation \(q(y,u)\) by starting the \(J\)-process from \(y\), requiring it to stay in \(D_J\) throughout \([0,u]\), and evaluating \(g\) at its endpoint. In discrete time the requirement is at each integer time. Put \(q=0\) for starts outside \(D_J\).

Assume for some \(s>0\) that \(u^s q(y,u)\to h(y)>0\) on \(D_J\), and that
\[
       u^s q(y,u)\le C(1+|y|)^m\qquad(u\ge1)
       \tag{4}
\]
for some fixed \(m\). Then
\[
 t^s E_x[g(X_J(t));\tau>t]\ \longrightarrow\
 \lim_{L\to\infty} E_x[h(X_J(L));\tau>L] \in (0,\infty),
 \tag{5}
\]
where \(h\) is zero outside \(D_J\).

Indeed the weight restricted to surviving to an integer \(L\) and having the \(J\)-process stay in \(D_J\) throughout \([L,t]\) equals \(E_x[{\bf1}_{\tau>L}q(X_J(L),t-L)]\) by Markov at \(L\). It is a lower bound on the desired expectation. By (4), its \(t^s\)-scaled limit is \(H_L=E_x[{\bf1}_{\tau>L}h(X_J(L))]\). These \(H_L\) are nondecreasing, since the approximating events are nondecreasing in \(L\) for each fixed \(t\).

For the error, a true survivor excluded by this restriction must see some omitted coordinate strictly negative at a time in \([L,t]\). Consider the last unit interval \([k,k+1]\), \(L\le k\le\lfloor t\rfloor\), having such an occurrence up to \(t\). On this event and \(\tau>t\), after \(k+1\) the \(J\)-process must stay in \(D_J\). Let \(E_k\) be the event of such a negative coordinate anywhere during \([k,k+1]\). Drop the requirement that it is the last occurrence, but keep the \(J\)-survival from \(k+1\). For \(k+1\le t\) its weighted expectation is then bounded by
\[
 E_x[{\bf1}_{E_k}q(X_J(k+1),t-k-1)]
\]
by Markov at \(k+1\). There is no conditioning on the future in this step. Use the trivial bound \(\Pr(E_k)\) for \(k>t/2\) and the final incomplete interval. A positive-drift omitted coordinate gives \(\Pr(E_k)\le C e^{-c k}\) by a marginal Chernoff bound (in continuous time split off the Gaussian one-interval maximum). For \(k\le t/2\) use (4) and Cauchy–Schwarz, along with polynomial moments of \(X(k+1)\). The total \(t^s\)-scaled error has limsup at most \(C e^{-c' L}\); the late part is exponentially small in \(t\). This proves (5), including the convergence rate of \(H_L\) and finiteness of its limit. Positivity follows by moving at least one retained coordinate into the negative half-line along a path that keeps an initially negative coordinate negative until then. Such a finite path has positive probability by nondegenerate Brownian support or by the coordinate unit moves; it can be followed until a deterministic integer cutoff with a retained coordinate still negative. This also covers the case of no omitted coordinates, when there is no error term.

## 2. Zero and outward drift

If a coordinate has negative drift, force it well into the negative half-line before the walk enters the orthant, using an initially negative coordinate to guard the finite initial path as above. The negatively drifting coordinate has a finite all-time supremum of its future displacement almost surely. From sufficiently deep negative start it therefore has positive probability never to become nonnegative. This proves the first case.

If the zero set \(J\) is nonempty and all others have positive drift, apply (5) with \(g=1\) on \(D_J\). The centered marginal, whitened by its positive definite covariance, has exponent \(p_J\). The cone is connected and strongly starlike: before whitening, translating by \(-{\bf1}\) sends the exterior uniformly inside itself (distance at least one from the boundary). After whitening the uniform distance is reduced at most by a fixed factor. It is also Lipschitz, as is seen by using \({\bf1}\) as the vertical direction. For Brownian motion the cone survival theorem gives \(q(y,u)\sim \kappa h_J(y)u^{-p_J/2}\) with positive homogeneous Dirichlet function \(h_J\) and \(q(y,u)\le C|y|^{p_J}u^{-p_J/2}\); see [Bañuelos–Smits, Theorem 1](https://www.math.purdue.edu/~banuelos/Papers/cones.pdf) or [Denisov–Wachtel, Lemma 18](https://arxiv.org/pdf/1110.1254#page=26). A half-line uses the usual one-dimensional formula.

For lattice walks use the bounded-jump starlike version in [Denisov–Wachtel, Remark 4](https://arxiv.org/pdf/1110.1254#page=7) of their fixed-start survival and conditioned endpoint theorems. The exponent is \(p_J/2\), the harmonic prefactor is positive for interior lattice starts since coordinate unit steps can move them arbitrarily deep while remaining in the cone, and the limiting endpoint density is positive on the interior after diffusive rescaling. In dimension one these are the classical centered renewal and meander statements (also discussed in their §1.7). Here is a uniform polynomial bound, to avoid needing a uniform version of the fixed-start result. Fix one exterior lattice start \(x_*\). For integer \(R\ge1\) sufficiently large, at time \(m=\lfloor R^2\rfloor\) it survives and lands in \([-2R,-R]^J\) with probability at least \(cR^{-p_J}\), by the conditioned endpoint theorem: after whitening and rescaling this box contains a fixed compact subbox of positive limiting mass. Coupling by the same increments, its survival from any such landing point dominates survival from any \(y\) with coordinates at least \(-R\). The Markov property and fixed-start upper bound \(P_{x_*}(\tau_J>n+m)\le C(n+m)^{-p_J/2}\) imply \(q(y,n)\le C R^{p_J}n^{-p_J/2}\). Take \(R\) a fixed large integer plus \(\lceil |y|\rceil\). This supplies (4) in every dimension, and proves the second case of the theorem by (5).

## 3. Strictly inward drift and the dominant tilted channels

For each coordinate \(i\) the strictly convex function \(s\mapsto F(s e_i)\) has a unique minimizer \(\theta_i<0\), with finite \(f_i=F(\theta_i e_i)<0\). This uses positive drift and both signs in the lattice marginal, and is immediate for Brownian motion. Let \(f_*=\max_i f_i\) and \(I_*=\{i:f_i=f_*\}\). Tilt the full path law by \(\theta_i e_i\):
\[
  P_x(\tau>t,X_i(t)<0)
   =e^{t f_i+\theta_i x_i}
       E_x^{(i)}[e^{-\theta_i X_i(t)};\tau>t,X_i(t)<0].
 \tag{6}
\]
Here the tilted increments have cumulant \(F(\theta_i e_i+\cdot)-F(\theta_i e_i)\), so coordinate \(i\) is centered. For \(i\in I_*\), every other coordinate has **strictly positive** tilted drift. Indeed strict convexity in full dimension gives, for \(j\ne i\),
\[
 f_j> f_i+\nabla F(\theta_i e_i)\cdot(\theta_j e_j-\theta_i e_i)
     =f_i+\theta_j\,\partial_jF(\theta_i e_i).
\]
Since \(f_j\le f_i\) and \(\theta_j<0\), this forces \(\partial_jF(\theta_i e_i)>0\). This is why one can discard all other coordinates after a cutoff under the right path law, even with dependent steps.

Apply (5) under this tilt with \(J=\{i\}\), \(g(y)=e^{-\theta_i y}\) for \(y<0\) and zero otherwise. The centered half-line killed expectation has \(s=3/2\) in (4). For Brownian marginal variance \(\sigma_i^2\), the reflection kernel at \(y,z<0\) is
\[
 \frac{e^{-(y-z)^2/(2\sigma_i^2 u)}}{\sigma_i\sqrt{2\pi u}}
       (1-e^{-2yz/(\sigma_i^2 u)}).
\]
Thus \(u^{3/2}q(y,u)\to 2(-y)/(\sigma_i^3\sqrt{2\pi}\,\theta_i^2)\), with bound a constant times \((-y)\), by \(1-e^{-v}\le v\) and integration against \(e^{-\theta_i z}\).

For the lattice half-line, reflect the tilted marginal to the strictly positive integers. Its span is one and it is aperiodic by the \(0,\pm1\) marginal masses. The fixed-endpoint killed local limit [Caravenna–Chaumont, Proposition 4.1, (4.5)](https://arxiv.org/pdf/1204.6148#page=9), which reviews the Vatutin–Wachtel and Doney estimates, gives
\[
 u^{3/2}p_u^-(y,z)\longrightarrow c_i V_i(y)\widehat V_i(z)>0
 \quad(y,z<0).
\]
The renewal functions here use the strict-positive convention after reflection. A uniform bound sufficient to sum over \(z\) is \(C(1+|y|)(1+|z|)u^{-3/2}\). To obtain it, split the killed kernel into three blocks of comparable length; bound the middle block by the free lattice local limit upper bound \(C/\sqrt u\), and sum the outer blocks to get the centered half-line survival probabilities, one for the reversed increments. Both are at most a constant times \((1+|y|)/\sqrt u\) or \((1+|z|)/\sqrt u\), by the same one-dimensional polynomial-bound argument from §2. Dominated summation against \(e^{-\theta_i z}\) now gives (4) with \(m=1\) and the positive limiting \(h_i(y)=c_i V_i(y)\sum_{z<0}e^{-\theta_i z}\widehat V_i(z)\). No periodicity correction is needed under the stated support condition.

Consequently the contribution of each \(i\in I_*\) in (6) is asymptotic to
\[
 e^{\theta_i x_i}\left(\lim_{L\to\infty}
     E_x^{(i)}[h_i(X_i(L));\tau>L]\right)t^{-3/2}e^{tf_*}.
\]
A nonmaximizing coordinate contributes at most \(e^{\theta_i x_i+tf_i}\) by Chernoff, hence is negligible. Finally for any \(i\in I_*\), \(j\ne i\), the strictly positive tilted \(j\)-drift implies \(F(\theta_i e_i+\varepsilon e_j)<f_*\) for some small \(\varepsilon<0\). The corresponding Chernoff bound on the two coordinates' simultaneous negativity at \(t\) is exponentially negligible. Since every survivor has some negative coordinate at \(t\), union plus two-term inclusion-exclusion adds exactly the displayed constants. This proves the last case.
