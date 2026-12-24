# Root–critical Wasserstein limit with finitely many Cauchy zeros

Companion to *Exact root–critical Wasserstein asymptotics for a radial planar law*, 17 December 2026. Same research package. The radial Gaussian-field-free proof was independently checked; this wider scope is pending its own check.

Let \(\mu\) be a compactly supported probability measure on the complex plane with bounded area density. Define its continuous Cauchy transform \(m(z)=\int(z-w)^{-1}\,d\mu(w)\). Suppose its zeros are a finite set \(Z=\{\xi_1,\ldots,\xi_q\}\), and in a fixed disk \(D\) containing the support and the zeros with positive margin,
\[
 |m(z)|\ge c\,\min(1,\operatorname{dist}(z,Z)).
\tag{1}
\]
For example this holds when every zero is isolated and \(m\) is differentiable there with invertible real Jacobian. Let \(\iota_j\in\mathbb Z\) be the winding of \(m\) on a small positively oriented circle about \(\xi_j\), and put the finite signed measure \(\eta=-\sum_j\iota_j\delta_{\xi_j}\). It has mass one: for sufficiently large circle \(m(z)=z^{-1}+O(z^{-2})\), so the sum of the local indices is \(-1\). No density lower bound near the zeros is required.

For iid roots \(X_i\sim\mu\), let \(\mu_n\) and \(\nu_n\) be the empirical probability measures of the \(n\) roots and \(n-1\) critical points, respectively. For a signed compactly supported mass-zero measure \(\theta\), use the Kantorovich–Rubinstein norm
\[
 \|\theta\|_{\mathrm{KR}}=\sup_{\operatorname{Lip}(f)\le1}\int f\,d\theta .
\]
**Theorem.** With Euclidean transport cost, in probability
\[
 n W_1(\mu_n,\nu_n)\longrightarrow
 \int \frac{1}{|m(z)|}\,d\mu(z)+\|\eta-\mu\|_{\mathrm{KR}} .
\tag{2}
\]
The first term describes microscopic pair movement; the second is the signed normalization defect determined by the Cauchy zeros. Since \(\eta\) need not be nonnegative, it is important not to write it as a Wasserstein distance between probability measures in general. In the radial case \(\eta=\delta_0\) and (2) is exactly the companion's coefficient.

## 1. Uniform estimates and local counts

The bounded-density estimates in radial §1 use no symmetry. On \(D\), \(m\) has modulus \(O(h\log(e/h))\); the integral in (2) is finite by (1), finite \(Z\), and bounded density. With \(r_0=n^{-2/5}\), \(\delta=n^{-11/20}\), the regularized empirical log derivative \(B_n\) has \(\|B_n-nm\|_{\infty,D}=o(nr_0)\) with probability \(1-o(1)\); summands are \(O(\delta^{-1})\), have second moment \(O(\log n)\), and Bernstein followed by the \(n^{-3}\)-net gives the same exponents as before. The occupancy cap \(K\) in every \(4\delta\) disk holds by the same grid/binomial proof. Also whp each \(3r_0\) disk about a fixed \(\xi_j\) contains at most \(O(nr_0^2)\) roots, by the upper density bound and Chernoff even if its expected count is lower.

Now union the \(q\) core disks of radius \(r_0\) about \(Z\) with the root disks of radius \(\rho_i=A/(n s(X_i))\), \(s(z)=\max(r_0,\min(1,\operatorname{dist}(z,Z)))\), for \(A\gg K/c\). Increase radii by factors in \([1,1.1]\) avoiding tangencies and triple boundary crossings. The function \(s\) is 1-Lipschitz. Just as in radial §2 the graph components of root disks alone have at most \(K\) roots, since a connected collection of \(K+1\) would have all centers within \(O(Kn^{-3/5})=o(\delta)\) of the first. Thus each core gets its own connected component, wholly within radius \(2r_0\) about its center, and exterior components have diameter \(O(\rho_i)\) for every member \(X_i\). Distinct cores have a fixed positive separation so none are joined by a root-only component.

On every oriented boundary, \(L_n=P_n'/P_n\) and \(nm\) are homotopic in the nonzero plane: the cutoff difference has at most \(K\) terms, each bounded by \(1/\rho_i\le2n s(z)/A\), and \(s(z)\ge r_0\) with \(|m(z)|\ge c s(z)\). Contributions to the winding from positive outer and negative hole boundaries of any component sum to the indices of \(m\)'s zeros in that component. This is the elementary topological degree additivity for a continuous map nonzero off isolated points: remove small circles about the contained zeros and homotope the boundary cycle in the complement of the zeros, or use the induced winding class on its first homology. The exterior components have index zero and the core at \(\xi_j\) has \(\iota_j\). Therefore the argument principle gives exactly
\[
 \#\text{critical points}-\#\text{roots}=0\quad\text{outside the cores},\qquad
 \#\text{critical points}-\#\text{roots}=\iota_j\quad\text{in the core at }\xi_j.
\tag{3}
\]
Roots are distinct almost surely. The sum over all components yields \(n+\sum_j\iota_j=n-1\), so all critical points are accounted for. Pair within each component up to the smaller of its two counts. The leftover roots and criticals are finite deterministic total numbers \(\sum_j(-\iota_j)_+\) and \(\sum_j(\iota_j)_+\), respectively, and each is within \(2r_0\) of its associated \(\xi_j\).

## 2. Costs and the sharp dual estimate

Define good roots as exterior roots with no other root within \(4\delta\). As in radial §3 each good root has exactly one paired critical point \(b_i\) with
\[
 b_i-X_i=-\frac{1+o(1)}{n m(X_i)}
\]
uniformly: within its singleton disk the cutoff retains all other-root terms and omits its own, and (1) and the log-Lipschitz modulus give a relative \(o(1)\) comparison. The total good distance tends to \(I=\int |m|^{-1}d\mu\) by the LLN and weighted deletion of bad roots. Indeed the conditional bad-neighbor probability is \(O(n\delta^2)=o(1)\) uniformly, and both \(1/\min(1,\operatorname{dist}(z,Z))\) and \(|m(z)|^{-1}\) are integrable by (1). Deleting roots in the \(2r_0\)-core disks affects their integrable sums by \(o_{\mathbb P}(1)\). Exterior bad-pair cost is \(O(\rho_i)\) per root with the former integrable weight. Total core pair distance is \(O(nr_0^3)=o(1)\). Thus every bad-pair distance together is \(o_{\mathbb P}(1)\).

With \(A_n,B_n^{\mathrm{left}}\) denoting the unmatched root and critical multisets (the latter notation is unrelated to the regularized field), define
\[
 \theta_n=\sum_{a\in A_n}\delta_a-\sum_{b\in B_n^{\mathrm{left}}}\delta_b-\nu_n.
\]
It has mass zero, total variation \(O(1)\) deterministically on the good events, and by (3) and the core diameters the two sums minus \(\eta\) have KR norm \(O(r_0)\). For any 1-Lipschitz \(f\),
\[
 n(\mu_n-\nu_n)(f)=\sum_{\rm paired}(f(X_i)-f(b_i))+\theta_n(f).
\tag{4}
\]
Normalizing \(f\) at zero and using the bounded support (Gauss–Lucas for criticals), (4) first gives \(W_1(\mu_n,\nu_n)=O_{\mathbb P}(1/n)\); the empirical law converges in \(W_1\) to \(\mu\) on the compact support. Thus \(\theta_n\to\eta-\mu\) in KR. Taking the supremum of (4) and bounding each pair by its distance proves the upper half of (2).

For the lower half, fix a real 1-Lipschitz maximizer \(f_*\) of \(\int f_*d(\eta-\mu)\) on \(D\), which exists after normalizing at zero by compactness (an arbitrarily accurate maximizer suffices). Contract it to \(f_0=(1-n^{-1/40})f_*\). At every good root prescribe \(f_n(X_i)=f_0(X_i)\) and \(f_n(b_i)=f_0(X_i)-|X_i-b_i|\). As in radial §4 all cross-pair checks hold: distances are at least \(2\delta\), the correction is \(O(n^{-3/5})\), and \(n^{-1/40}\delta\gg n^{-3/5}\). Extend and clamp to within \(O(n^{-3/5})\) of \(f_0\); get a 1-Lipschitz function uniformly tending to \(f_*\). Each good pair contributes its full distance, every bad pair costs at most minus its distance, and \(\theta_n(f_n)\to\|\eta-\mu\|_{\mathrm{KR}}\) from the uniform approximation and bounded total variations. Substituting in (4) proves the lower half.

## 3. An exact signed-defect example

Take the equal mixture of uniform laws on the unit disks centered at \(-2\) and \(2\), the nonradial test case in [O'Rourke–Williams 2020, Example 2.7, equation (7) and Appendix A.2](https://arxiv.org/abs/1810.06781). The following Cauchy formulas and the zero locations \(0,\pm\sqrt3\) are already in that example and its appendix. Outside both closed disks \(m(z)=z/(z^2-4)\), so its zero at \(0\) has index \(+1\). In the left disk write \(u=z+2\); there \(m(z)=(\bar u+1/(u-4))/2\). The equation \(|u|^2-4\bar u+1=0\) forces \(u=2-\sqrt3\) as the only root in that disk. At \(z=-\sqrt3\) the antilinear derivative of magnitude \(1/2\) dominates the linear-part magnitude \(1/(2|u-4|^2)\), so the index is \(-1\). The right disk is symmetric. These simple zeros verify (1), and the additional index and transport calculation gives
\[
 \eta=\delta_{-\sqrt3}+\delta_{\sqrt3}-\delta_0,\qquad
 \|\eta-\mu\|_{\mathrm{KR}}=\sqrt3+
 \int\min\{|z-\sqrt3|,|z+\sqrt3|\}\,d\mu(z).
\]
For the second formula transport from the two positive atoms, one unit of mass each, to the central atom and the two half-mass disks. Assign each disk to its nearer atom and split the center equally: this attains the pointwise nearest-source lower bound for all destination mass. This example illustrates that the normalization term is not generally described by a single unmatched root or by a probability measure \(\eta\).

For prior work and the original logarithmic bound see the radial companion's citations. In particular O'Rourke–Williams Example 2.7 observes rate \(O((\log n)^9/n)\) for these two disks; their fixed-root and edge results do not give (2). Weaker sublevel-set assumptions without isolated simple-order zeros and unbounded laws are outside this theorem.