# A law-independent local approximation to the uniformly elliptic corrector

Research draft. This resolves the universal-corrector Problem 4.20 in Marek Biskup, *Recent progress on the Random Conductance Model* (2011), including the explicitly suggested stronger route by almost-sure convergence of gradients of one sequence of local functions. No quantitative ergodicity or rate of convergence is asserted.

[Original problem, printed p. 348](https://www.math.ucla.edu/~biskup/PDFs/papers/CSnotes-final.pdf#page=55). The environment space is exactly \(\Omega=[a,b]^{\mathcal B(\mathbb Z^d)}\) for the nearest-neighbor bonds and \(0<a<b<\infty\). The problem asks for one function \(\Omega\times\mathbb Z^d\to\mathbb R^d\) agreeing with the usual corrector under every stationary ergodic law on \(\Omega\). The following paragraph explicitly asks for a possible construction by local environmental gradients and notes why law-dependent subsequences in covariant \(L^2\) do not suffice. Biskup's §3.1–3.2 already uses a finite-box harmonic relaxation and the Weyl projection. Our local functions are finite, full-lattice Cesàro relaxations; their law-independent almost-sure gradient convergence is the new conclusion. The qualitative large-scale regularity mechanism is closely related to Gloria–Neukamm–Otto [*A regularity theory for random elliptic operators*](https://arxiv.org/abs/1409.2678), Theorem 1 and Corollary 1, for continuum operators. We give the discrete argument to verify the exact assumptions. Targeted searches for this problem number/name and the local full-sequence assertion did not locate a prior solution. Biskup later asks a broader deterministic well-behaved-corrector question in [his later paper, §8.4](https://math.ucla.edu/~biskup/PDFs/papers/deterministic-cond-IP.pdf#page=46), Problem 8.8; we make no assertion about that general deterministic or degenerate setting.

## 1. The explicit local functions

Set \(K=4db\), and let \(P_\omega\) be the symmetric transition matrix on \(\mathbb Z^d\) with \(P_\omega(x,x+e)=\omega_{x,x+e}/K\) for unit lattice steps and with the remaining mass (at least \(1/2\)) at x. It has exactly the same harmonic functions as the original constant-speed walk. Let \((S_k)\) be this lazy walk. For \(n≥1\) set
\[
  \Phi_n(\omega)=\frac{1}{n^2}\sum_{k=0}^{n^2-1} E_0^\omega S_k .
\tag{1}
\]
Each component is a continuous local function, in fact a polynomial in the finitely many conductances accessible to walks of at most \(n^2\) steps. No probability law occurs in (1). For every stationary ergodic \(\mathbb P\), and \(\mathbb P\)-a.e. environment, simultaneously for all \(x\in\mathbb Z^d\),
\[
 \Phi_n(\tau_x\omega)-\Phi_n(\omega)\ \longrightarrow\ \chi_{\mathbb P}(\omega,x).
\tag{2}
\]
Here \(\chi_{\mathbb P}\) has sign convention \(x+\chi_{\mathbb P}(\omega,x)\) harmonic and \(\chi_{\mathbb P}(\omega,0)=0\), as in the source.

## 2. A pathwise large-scale bound for harmonic functions

Write \(B_R=\{x:|x|_\infty≤R\}\). Fix any stationary ergodic law and work below in a full-probability set, at the origin and at every integer translate. The usual Weyl construction (Biskup, §3.2) gives the normalized harmonic coordinates \(H_i(x)=x_i+\chi_i(\omega,x)\) with stationary square-integrable gradients. Each \(\nabla\chi_i\) is in the weighted \(L^2\) closure of environmental gradients of bounded local functions, hence has mean zero in every orientation by uniform ellipticity. For the deterministic ingredients we use the lattice mean-value and Harnack bounds and Gaussian upper bound of [Delmotte (1999), *Parabolic Harnack inequality and estimates of Markov chains on graphs*](https://ems.press/journals/rmi/articles/5107). Its hypotheses hold for the lazy \(P_\omega\): counting measure is reversible, holding and nearest-neighbor transition probabilities have uniform positive lower bounds, and lattice volume doubling and scale-\(R^2\) Poincaré are unaffected by uniformly comparable conductances. The needed elliptic consequences are an interior \(L^2\)-to-sup bound and an interior Hölder oscillation bound (apply the parabolic bounds to time-independent functions). Constants depend only on \(a,b,d\). We specify the remaining compactness and deterministic argument.

For a real scale \(R\to\infty\), use functions on the mesh \(R^{-1}\mathbb Z^d\) and gradient \(D_j^R u(z)=R[u(z+e_j/R)-u(z)]\). Integrals may be read as \(R^{-d}\) times lattice sums or by piecewise constant interpolation. The pointwise spatial ergodic theorem gives the weak local \(L^2(\mathbb R^d)\) convergence of rescaled stationary gradient fields to their means and locally bounded sums of their squares. This follows on rational boxes from the ergodic theorem (rectangular prefixes and subtraction for boxes off the origin), then on all compactly supported \(L^2\) tests by uniform local \(L^2\) bounds and density. In particular for \(v_i^R(z)=\chi_i(\omega,Rz)/R\), \(D^Rv_i^R\rightharpoonup0\). Norms of the mean-subtracted \(v_i^R\) on each fixed cube are locally bounded in discrete \(H^1\) by Poincaré. Piecewise affine lattice interpolation yields compactness in local \(L^2\): its \(H^1\) norm is controlled by the discrete gradient and its \(L^2\) difference from piecewise constant interpolation is \(O(R^{-1})\) times the discrete gradient norm. Every limit after mean subtraction is the zero constant (use the normalization of the mean in the same fixed cube). The mean-subtracted functions \(H_i(Rz)/R-\overline v_i^R\) are harmonic with bounded interior \(L^2\) norms, so the interior mean-value and Hölder bounds upgrade their convergence to \(z_i\) uniformly on smaller compact cubes. At zero this forces \(\overline v_i^R\to0\). Taking larger initial cubes as needed proves
\[
 \sup_{x\in B_R}|\chi(\omega,x)|=o_\omega(R).
\tag{3}
\]

Here is the same compactness argument for arbitrary harmonic functions. For any \(R_\ell\to\infty\) and \(P_\omega\)-harmonic \(h_\ell\) in the interior of \(B_{R_\ell}\), \(\sup_{B_{R_\ell}}|h_\ell|≤1\), every subsequence has a further subsequence for which \(u_\ell(z)=h_\ell(R_\ell z)\) converges locally uniformly in the open unit cube to a bounded constant-coefficient harmonic function \(u\). Equicontinuity is the interior Hölder bound, understood with mesh rounding (or piecewise affine interpolation), and Caccioppoli gives bounded local \(L^2\) norms of \(D^{R_\ell}u_\ell\). For completeness, with \(\omega^R_j(z)=\omega_{Rz,Rz+e_j}\), extract a weak local \(L^2\) limit \(q\) of the flux \(q_\ell=\omega^{R_\ell}D^{R_\ell}u_\ell\). It has distributional divergence zero by summation by parts. The harmonic-coordinate fluxes \(q_{i,\ell}=\omega^{R_\ell}D^{R_\ell}[H_i(R_\ell\cdot)/R_\ell]\) have weak local \(L^2\) limit \(A e_i\), the mean flux from the spatial ergodic theorem. The symmetric matrix A is uniformly elliptic: the orthogonality of the Weyl projection identifies its quadratic form with the minimum weighted stationary gradient energy for slope \(\xi\), which is at least \(a|\xi|^2\) by zero mean of gradient perturbations and at most \(b|\xi|^2\) by the zero perturbation. Symmetry follows by the same orthogonality applied to pairs of slopes. For every smooth compact test \(\zeta\), symmetry also gives the exact lattice identity
\[
 \sum_z \zeta\, q_\ell\cdot D^{R_\ell}[H_i(R_\ell\cdot)/R_\ell]
 =
 \sum_z \zeta\, q_{i,\ell}\cdot D^{R_\ell}u_\ell .
\]
On each side integrate by parts using the exact product rule and the corresponding divergence-free flux. The resulting terms have a difference of \(\zeta\) times the neighboring value of \(H_i(R_\ell\cdot)/R_\ell\), respectively \(u_\ell\). Multiply by \(R_\ell^{-d}\) and pass to the limit using the strong local convergence of these values and weak convergence of the fluxes. This gives
\(\int \zeta\,q\cdot e_i=\int \zeta\,(Ae_i)\cdot\nabla u\). Thus \(q=A\nabla u\), proving the claim about the limit.

Choose a fixed \(\theta\in(0,1/8)\) sufficiently small depending only on the ellipticity constants and dimension. A bounded A-harmonic \(u\) in the unit cube with \(|u|≤1\) has an affine Taylor approximation \(c+\xi\cdot z\) with \(|\xi|≤C\) and error ≤\(\theta/4\) on \(B_{2\theta}\), by the constant-coefficient interior second-derivative bound. By the preceding subsequence compactness and (3), there is a finite \(r_*(\omega)≥2/\theta\) such that for every \(R≥r_*\), every lattice-harmonic \(h\) as above with supremum ≤1 on \(B_R\) admits
\[
 \sup_{B_{\theta R}}\left|h(x)-c-\xi\cdot H(x)/R\right|\le \theta/2,\qquad |\xi|\le C .
\tag{4}
\]
Otherwise a sequence of counterexamples \(R_\ell\to\infty\) would converge on \(B_{2\theta}\) to \(u\) and use its affine approximation; the uniform error in replacing \(x/R_\ell\) by \(H(x)/R_\ell\) tends to zero there.

Iterate (4) on \(R_j=\theta^j R\), subtracting affine functions of \(H\), which are exactly lattice harmonic. Starting with \(M=\sup_{B_R}|h|\), the residual on \(B_{R_j}\) has supremum at most \(M(\theta/2)^j\), and the added coefficient of \(H\) at step j has magnitude at most \(CM2^{-j}/R\). Stop at the first \(R_j<r_*\); it remains ≥\(\theta r_*≥2\). The last residual has one-edge differences at most \(2M(\theta/2)^j≤2M r_*/R\). The coefficient increments form a geometric series, and \(H(e)-H(0)\) is finite for every unit e. We get, for \(R≥r_*\) and harmonic h in the interior of \(B_R\),
\[
 \max_{|e|=1}|h(e)-h(0)|\le C_\omega R^{-1}\sup_{B_R}|h| .
\tag{5}
\]
In particular this pathwise estimate does not require quantitative mixing or a law-uniform minimal radius.

## 3. An inhomogeneous bound and proof of convergence

The Gaussian upper bound for \(P_\omega^k\) gives \(E_x^\omega|S_k-x|\le C\sqrt{k}\) uniformly in x (summing \(C k^{-d/2}\exp(-c|y-x|^2/k)\); unreachable distances have probability zero). It also gives \(E_x^\omega\tau_{B_r}\le C(r+1)^2\) for all \(x\in B_r\): for a sufficiently large deterministic \(k\asymp(r+1)^2\), the probability to be in \(B_r\) at step k is at most \(1/2\), by the on-diagonal order and the volume of \(B_r\). Survival is bounded by the same probability and the Markov property gives the geometric tail on successive blocks.

For any real lattice function w and \(g=(P_\omega-I)w\), replace w on each \(B_r\) by \(h_r(x)=E_x^\omega w(S_{\tau_{B_r}})\), defined with the original w at the first exterior neighbors. The functions are harmonic in \(B_r\) and \(\sup_{B_r}|w-h_r|\le C(r+1)^2\sup_{B_r}|g|\), by the stopped generator identity. (Stopping first at a fixed time is sufficient; both w and g are bounded on the finite relevant ball and its first exterior neighbors.) For \(r=R,R/2,\ldots\), the difference \(h_r-h_{r/2}\) is harmonic on the smaller ball and its supremum there is at most \(C r^2\sup_{B_R}|g|\) for \(r≥2\). Apply (5) to these differences while \(r/2≥r_*\) and sum over the dyadic sequence. The last ball, with radius in \([r_*,2r_*)\), gives a difference of w and its replacement at the origin bounded by \(C_\omega R\sup|g|\) by the same exit estimate. For the initial term use \(\sup_{B_R}|h_R|\le\sup_{B_R}|w|+CR^2\sup|g|\). We obtain
\[
 \max_{|e|=1}|w(e)-w(0)|
 \le C_\omega \left[R^{-1}\sup_{B_R}|w|+R\sup_{B_R}|(P_\omega-I)w|\right],
 \qquad R≥r_*.
\tag{6}
\]

Now fix one component of \(\chi\) and write \(\chi(x)=\chi(\omega,x)\). For \(N=n^2\) put \(w_n=N^{-1}\sum_{k=0}^{N-1}P_\omega^k\chi\). Uniform sublinearity (3) means that for each \(\varepsilon>0\), \(|\chi(y)|≤C_{\varepsilon,\omega}+\varepsilon |y|\) at all sites. The Gaussian first moment bound therefore shows
\[
 \sup_{k≤n^2}\sup_{x\in B_n}|P_\omega^k\chi(x)|=o_\omega(n).
\]
Since \((P_\omega-I)w_n=(P_\omega^N\chi-\chi)/N\), this gives \(\sup_{B_n}|w_n|=o_\omega(n)\) and \(\sup_{B_n}|(P_\omega-I)w_n|=o_\omega(1/n)\). Bound (6) makes every origin-edge difference of \(w_n\) vanish. The harmonic identity \(P_\omega^k(\mathrm{id}+\chi)=\mathrm{id}+\chi\) is exact (finite-step paths), so
\[
 \Phi_n(\tau_x\omega)=\chi(\omega,x)-w_n(x),\qquad
 \Phi_n(\tau_e\omega)-\Phi_n(\omega)=\chi(\omega,e)-[w_n(e)-w_n(0)] .
\]
Apply this in each component and at each shifted environment in the common full set, then telescope along a finite lattice path to any x. The usual corrector is a cocycle, so this gives (2) simultaneously on the lattice. In d=1 the same proof is valid, including the affine constant-coefficient limit and the lattice bounds.

Finally define \(\chi^{\rm univ}(\omega,x)\) by the limit in (2) if all these limits exist, and zero otherwise. The common convergence set is Borel (countably many limits of continuous functions) and shift invariant: the limits at a shift are differences of two limits in the original environment. Thus this definition is an everywhere-defined Borel cocycle, including the zero assignment on the invariant complement. The set need not carry a law-independent quantitative radius or convergence rate, and the construction assumes no pointwise limit on every environment.

## 4. A shorter solution of the literal measurable selection problem

The remark about local functions is stronger than the literal Borel gluing. To see the distinction, the spatial empirical orbit measures along cubes on compact metrizable \(\Omega\) yield a Borel map \(\omega\mapsto\mathbb P_\omega\) on the set of weak convergence, equal to \(\mathbb P\) almost surely for each given stationary ergodic \(\mathbb P\). Use a fixed countable rational cylinder algebra dense in \(L^2(\mathbb P)\) for every such law and, for each coordinate, choose the first cylinder function in the list whose weighted Weyl energy under \(\mathbb P_\omega\) lies within \(2^{-3n}\) of the infimum. This is a Borel selection (the individual energies are continuous in the measure); Pythagoras bounds the squared \(L^2\) error of the selected gradient by \(2^{-3n}\). Borel–Cantelli gives almost-sure convergence of the selected gradients for each law, and spatial paths then glue the correctors. This solution does not produce local functions, since it reads the empirical limiting measure; (1)–(2) provide the additional local approximation actually suggested in the source.