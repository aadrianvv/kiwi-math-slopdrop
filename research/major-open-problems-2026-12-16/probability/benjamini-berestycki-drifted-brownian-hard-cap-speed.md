# Drifted Brownian motion with a hard local-time cap has an oscillator speed

Let \(X\) be standard Brownian motion with drift \(\mu\in\mathbb R\), started at zero and with the usual occupation-density local time \(L(t,x)\). For \(a>0\) condition on
\[
 E_a=\{\tau_a<\infty,\ \sup_x L(\tau_a,x)\le1\},
 \qquad \tau_a=\inf\{t\ge0:X_t=a\}.
\]
In particular for negative drift the conditioning includes making the first passage. This is the exact first-passage convention in [Benjamini–Berestycki (2008 preprint), Theorem 2, PDF pp.3–4](https://arxiv.org/pdf/0805.3326v2#page=4); they ask the effect of drift in [§3(4), PDF p.6](https://arxiv.org/pdf/0805.3326v2#page=6).

Write \(\beta=\mu^2/2\) and let \(\Lambda(\beta)\) be the principal Dirichlet eigenvalue of
\[
 -\tfrac12\Delta+\beta|z|^2
 \quad\hbox{on the planar unit disk}.
\]
Then the conditioned path laws converge locally in total variation as \(a\to\infty\). Their limit depends only on \(|\mu|\) in this positive-target convention and satisfies
\[
 \boxed{\quad
 \lim_{t\to\infty}\frac{X_t}{t}
 =\Gamma(\mu):=\frac{1}{\Lambda'(\mu^2/2)}
 =\frac{\int_{|z|<1}u_\mu(z)^2\,dz}
 {\int_{|z|<1}|z|^2u_\mu(z)^2\,dz}
 \quad\text{almost surely},\quad}
\]
where \(u_\mu\) is the positive ground state. The speed is strictly increasing as a function of \(|\mu|\), with \(\Gamma(0)=4.5860\ldots\) as in the original paper, and \(\Gamma(\mu)>|\mu|\) for every finite \(\mu\). Thus there is neither a flat low-drift phase nor a finite drift above which the speed remains unchanged. For a cap \(C>0\) the speed is \(C^{-1}\Gamma(C\mu)\) by Brownian scaling.

The zero-drift eigenfunction scheme and speed are the original Benjamini–Berestycki theorem, with further almost-sure and conditioning-dependence results in [Mottram, *A universal exponent for Brownian entropic repulsion*](https://arxiv.org/abs/1411.6943). In particular deterministic-time conditioning has a different zero-drift speed. Here the new assertion is the original **drifted first-passage** law/speed and its strict comparison; no deterministic-time drifted result is claimed. Targeted searches for the exact drift question and radial-oscillator cap did not locate this result.

## 1. Ray–Knight and the tilted first-passage mass

Use \(P_0\) for zero drift. Stopped Girsanov on \(\{\tau_a\le T\}\), then monotone passage to finite \(\tau_a\), gives the density \(e^{\mu a-\beta\tau_a}\) on the stopped path, since \(X_{\tau_a}=a\). This statement remains valid for \(\mu<0\), for which under the drifted reference law there is also positive mass on \(\tau_a=\infty\), excluded by \(E_a\). The fixed factor \(e^{\mu a}\) cancels upon conditioning. Thus use the auxiliary law on the full zero-drift path with density
\[
 \frac{e^{-\beta\tau_a}\mathbf1_{E_a}}{Z_a(\beta)},
 \qquad Z_a(\beta)=E_0[e^{-\beta\tau_a};E_a].
\tag{1}
\]
It has exactly the requisite stopped law. For a deterministic prefix of length \(s\), the true drifted and auxiliary laws differ by at most a constant times their common probability of \(\tau_a\le s\), by agreeing on the prefix up to the first hit and using their own continuations after it. This probability tends to zero by the spectral mass estimate below and \(P_0(\tau_a\le s)\le 2P_0(X_s\ge a)\).

Under \(P_0\), the first Ray–Knight theorem gives \(Y_x=L(\tau_a,a-x)\), \(0\le x\le a\), as a BESQ(2) process from 0 (the squared radius of planar Brownian motion), followed for \(x\ge a\) by a BESQ(0) process from its terminal value, conditionally independent of the first portion given that value. The occupation formula gives \(\tau_a=\int_0^\infty Y_x\,dx\). Let \(T_t^\beta\) be the BESQ(2) semigroup killed upon hitting 1 and tilted by \(\exp(-\beta\int_0^t Y_u du)\). This is the radial disk Feynman–Kac semigroup in the variable \(y=|z|^2\); it is self-adjoint on \(L^2([0,1],dy)\), since area in that radial coordinate is a constant multiple of \(dy\). Brownian radial ground states are positive, and the ground state of the full disk is radial by rotational symmetry and simplicity. Boundary contact at 1 before a given terminal spatial time without subsequent crossing has probability zero by nondegeneracy near 1; equality at a fixed terminal time is null. The same convention holds for the BESQ(0) tail up to its absorption at 0.

Define
\[
 w_\beta(y)=E_y^{(0)}\!\left[e^{-\beta\int_0^\infty Y_u\,du};
                   \ \sup_{u\ge0}Y_u\le1\right].
\]
For \(\beta\ge0\) it is bounded by 1, and is strictly positive for \(0\le y<1\): the BESQ(0) process can hit 0 before 1 with positive probability. The weight remains uniformly bounded for \(\beta\) in a neighborhood on either side of 0. Indeed, on the cap event the area before absorption is at most the exit time of \((0,1)\). That exit time has a uniform exponential tail, since for an unrestricted BESQ(0) process started at \(y\le1\), absorption at 0 within one unit has probability \(\exp(-y/2)\ge e^{-1/2}\); either prior exit at 1 or absorption at 0 gives an exit. The same argument gives a uniform exponential bound for a capped BESQ(0) tail to stay strictly positive for spatial distance \(d\).

By Ray–Knight,
\(Z_a(\beta)=(T_a^\beta w_\beta)(0)\).
Let \(h_\beta(y)\) be the positive radial ground state in the squared-radius variable with \(L^2(dy)\)-norm 1. For every fixed \(\beta\ge0\), also for slightly negative \(\beta\) when needed, compact self-adjoint spectral theory and the positive gap give
\[
 e^{\Lambda(\beta)t}(T_t^\beta w)(0)
 \longrightarrow h_\beta(0)\langle h_\beta,w\rangle,\qquad
 |(T_t^\beta w)(0)|\le C_\beta e^{-\Lambda(\beta)t}\|w\|_2
 \quad(t\ge1).
\tag{2}
\]
For evaluation at 0, first run one unit of the semigroup: its kernel from the disk center has bounded radial density relative to \(dy\), by the ordinary Gaussian heat kernel bound and bounded potential on the disk. Apply the spectral theorem for the remaining time. In particular \(Z_a(\beta)\sim h_\beta(0)\langle h_\beta,w_\beta\rangle e^{-\Lambda(\beta)a}\) with a strictly positive coefficient. This also justifies the small fixed-prefix probability of already hitting \(a\) used after (1).

## 2. The random residual cap and the infinite conditioned law

Use the auxiliary law (1). Fix a finite physical time \(s\) and a zero-drift Brownian prefix with endpoint \(z=X_s\), old profile \(\ell(x)=L(s,x)\), and \(R=\max_{u\le s}X_u+1\ge1\). On this prefix a cap violation gives zero weight when \(\tau_a>s\). Otherwise, for \(a>R\) the future from \(z\) must respect the residual cap \(1-\ell(x)\) at every \(x\). There is no residual modification above \(R\). Apply Ray–Knight to the future Brownian motion from \(z\) hitting \(a\), and split its spatial profile at level \(R\). The remaining expected cap and tilt weight below \(R\), conditional on the profile value \(y\) at \(R\), is a measurable \(w_{\ell,z,R}(y)\in[0,1]\); it is defined by BESQ(2) down to \(z\) and BESQ(0) below \(z\), with the residual cap. The future expectation is exactly
\((T_{a-R}^{\beta} w_{\ell,z,R})(0)\).
No regularity or uniform positivity of the random \(w_{\ell,z,R}\) is required. By (2) divided by \(Z_a(\beta)\), this has a pointwise limit for every such fixed prefix, and for \(a-R\ge1\) is bounded by \(C e^{\Lambda(\beta)R}\). Include the prefix factor \(e^{-\beta s}\mathbf1_{\{\sup\ell\le1\}}\).

On prefixes with \(a-R<1\), use the bound \(C e^{\Lambda(\beta)a}\le C' e^{\Lambda(\beta)R}\) since all unnormalized conditional weights, including the case \(\tau_a\le s\), are at most 1. The same envelope dominates and has finite expectation, because the finite-time Brownian maximum has Gaussian tails. The original auxiliary density on the entire prefix therefore converges in \(L^1\) by dominated convergence, also covering the vanishing set that reaches \(a\) by time \(s\). Consistency gives an infinite path law with local total variation convergence, and the stopped-law observation transfers it to the actual drifted laws. Denote this unique limit by \(Q_\mu\).

We record a uniform comparison useful for speeds. For \(a\ge r+1\), apply strong Markov at \(\tau_r\) in (1) and **ignore** the old cap when bounding the future weight above. This future weight is at most \(Z_{a-r}(\beta)\), so for any event \(F\) at the stopped time,
\[
 P_{a,\beta}(F)\le
 C e^{\Lambda(\beta)r}\,
 E_0[e^{-\beta\tau_r};E_r,F].
\tag{3}
\]
Constants are independent of \(r\ge1\) and \(a\ge r+1\), by (2); finite-distance \(Z_\ell\)'s with \(\ell\ge1\) obey the same upper bound. The event \(\tau_r>s\) is in the deterministic prefix, so (3) and then \(s\to\infty\) show \(\tau_r<\infty\), \(Q_\mu\)-a.s. For general \(F\in\mathcal F_{\tau_r}\), first pass to the local limit for \(F\cap\{\tau_r\le s\}\) then let \(s\to\infty\). In particular \(Q_\mu\)'s marginal at \(\tau_r\) is bounded by a single constant times the honest finite-\(r\) tilted law (1), uniformly in large \(r\).

## 3. Almost-sure position speed, not just a first-passage equivalent

For \(\theta\) sufficiently small of either sign the finite-\(r\) tilted law satisfies
\[
 E_{r,\beta}e^{\theta\tau_r}=\frac{Z_r(\beta-\theta)}{Z_r(\beta)}.
\]
The slight negative tilt when \(\beta=0\) is legitimate by the exponential BESQ(0) tail bound in §1. The scaled log mgf tends to
\(\Lambda(\beta)-\Lambda(\beta-\theta)\), by (2). By the simple ground eigenvalue and bounded perturbing potential,
\[
 \Lambda'(\beta)=\int_0^1 y h_\beta(y)^2dy>0 .
\tag{4}
\]
For example the derivative follows from the two Rayleigh quotient bounds and continuity of the normalized ground state. Chernoff on both sides gives exponential concentration around \(\Lambda'(\beta)\) for \(\tau_r/r\). Use uniform comparison (3) and Borel–Cantelli to get that limit almost surely under \(Q_\mu\) along the integer levels.

Large backtracks between these first hits cannot be dismissed only from the clock estimate. Under the honest finite-\((r+1)\) tilted law, stop first at \(r\), bound the future by ignoring the old cap, and impose the event that the suffix from \(r\) to \(r+1\) dips below \(r-d\). Its expected capped and tilted mass is at most \(C e^{-c d}\): for the unconditioned suffix, the Ray–Knight BESQ(0) part below its starting level must stay under 1 and be unabsorbed through distance \(d\). Indeed reaching strictly below \(r-d\) forces positive local time at \(r-d\) before the target, by Brownian continuity and the strong Markov property there (Brownian local time at its own initial point is positive after each positive deterministic time). The tilt with \(\beta\ge0\) can only lower that probability. The resulting probability bound is \(C e^{-c d} Z_r(\beta)/Z_{r+1}(\beta)\le C' e^{-c d}\), by (2). Transfer at \(\tau_{r+1}\) via (3). Borel–Cantelli for \(d=\varepsilon r\) and then rational \(\varepsilon\downarrow0\) shows that between \(\tau_r\) and \(\tau_{r+1}\) the position lies between \(r-o(r)\) and \(r+1\), almost surely. Combined with the clock limit, this gives the stated position speed.

## 4. Strict increase and strict excess over the unconstrained drift

The Rayleigh principle makes \(\Lambda\) concave in \(\beta\). If \(\beta_1<\beta_2\) had equal derivatives, the two variational inequalities using their minimizing eigenfunctions would both be equalities, so these positive normalized eigenfunctions would coincide. Subtracting their eigenvalue equations would require \(y\) to be constant on the support of \(h_\beta>0\) in \((0,1)\), impossible. Thus (4) decreases strictly with \(\beta\), proving strict increase of speed with \(|\mu|\).

For \(m=|\mu|>0\), the unconstrained planar oscillator \(-\Delta/2+m^2|z|^2/2\) has ground energy \(m\) and radial ground function \(e^{-mr^2/2}\). Completing squares in the full-plane form gives energy \(m\|u\|^2+\tfrac12\|\nabla u+m z u\|^2\), with equality only for this Gaussian. The Dirichlet disk eigenvalue is strictly larger: otherwise its zero-extended eigenfunction would give equality in the full-plane form. For the radial disk ground state \(u(r)\), put \(g(r)=u(r)e^{mr^2/2}\). The radial equation says
\[
 (r e^{-mr^2}g'(r))'
 =-2(\Lambda(m^2/2)-m)\,r e^{-mr^2}g(r).
\]
Regularity at 0 gives the zero initial flux, so \(g\) strictly decreases on \((0,1)\). Set it zero beyond 1. The disk's ground-state radial probability is the full oscillator's radial probability (density proportional to \(r e^{-mr^2}\)) reweighted by the decreasing factor \(g^2\). Hence its expectation of \(r^2\) is strictly less than the full Gaussian value \(1/m\): the covariance of the increasing \(r^2\) with decreasing \(g^2\) is strictly negative, e.g. compare a radius below 1 and one above 1. Thus (4) is \(<1/|\mu|\), giving the strict comparison. At \(\mu=0\) the expression is the usual Dirichlet Bessel speed.

If instead first passage is to either \(+a\) or \(-a\), the same limit selects the drift direction when \(\mu\ne0\), with speed magnitude \(\Gamma(\mu)\), and has equal directional weights when \(\mu=0\). Indeed the two reflection-related zero-drift stopped weights are tilted by \(e^{\mu a}\) and \(e^{-\mu a}\), giving their exact ratio. The positive branch differs from the one-sided auxiliary law (1) only by excluding a dip to \(-a\) before \(+a\), whose weight under (1) is exponentially small: its capped BESQ(0) tail below 0 must survive spatial distance \(a\); insert the resulting \(O(e^{-ca})\)-bounded tail weight in (2). The negative branch is reflected.