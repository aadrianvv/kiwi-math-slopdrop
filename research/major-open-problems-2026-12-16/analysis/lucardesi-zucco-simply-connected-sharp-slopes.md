# Exact eigenvalue–torsion vertex slopes for simply connected planar domains

Research note, 18 December 2026. Let \(\Omega\subset\mathbb R^2\) be an open simply connected domain of area 1, \(B\) the equal-area disk, \(\lambda_\Omega=\lambda_1(\Omega)\) its first Dirichlet eigenvalue, and \(T_\Omega=\int_\Omega w_\Omega\) its torsional rigidity for \(-\Delta w_\Omega=1\) with Dirichlet boundary data. Write \(j=j_{0,1}\). The slope of an attainable point near the vertex \(V=(\lambda_B,1/T_B)\) is
\[
 S(\Omega)=\frac{T_\Omega^{-1}-T_B^{-1}}{\lambda_\Omega-\lambda_B}.
\]

**Theorem.** Over all simply connected planar domains of area one, the sharp liminf and limsup of \(S(\Omega)\) as the diagram point tends to \(V\) off \(V\) are respectively
\[
 \frac{32}{j^2(j^2-2)} \quad\text{and}\quad \frac{16}{j^2}.
\]
Both sharp values are approached by smooth strictly convex domains. In particular the exact same two extremal slopes hold for the convex diagram, with no boundary-regularity assumption on the competing sets. The lower value is about \(1.4626\). There is no conclusion here for multiply connected or disconnected domains, and no claim that the entire diagram has no holes.

Lucardesi–Zucco, [*On Blaschke–Santaló diagrams for the torsional rigidity and the first Dirichlet eigenvalue*](https://arxiv.org/pdf/1910.04454#page=16), final version §5 asks whether the smooth-convex upper bound for the minimal convex slope is optimal. Their Proposition 2.7 and Lemma 3.5 give the smooth Fourier-mode coefficients used below (and the upper slope for all convex domains was already known there). The new step is a uniform perturbation expansion in the Bergman norm of a normalized conformal derivative, including highly irregular simply connected competitors. Direct title, theorem, and author searches did not locate this slope theorem beyond smooth perturbations.

## 1. A conformal normalization forced by torsion convergence

Put \(R=\pi^{-1/2}\). If \(\Phi_x:\mathbb D\to\Omega\) is conformal with \(\Phi_x(0)=x\), and \(\Phi_x(z)-x=\sum_{k\ge1} b_k z^k\), then
\[
 \sum_{k\ge1} k|b_k|^2=R^2,\qquad
 w_\Omega(x)=\tfrac14\sum_{k\ge1}|b_k|^2
       \le \tfrac18(R^2+|\Phi_x'(0)|^2).                            \tag{1}
\]
The first identity is the area change of variables and Parseval. For the second, use the Green function \((2\pi)^{-1}\log(1/|z|)\) at the disk center against \(|\Phi_x'|^2\). The angular modes integrate diagonally and \(\int_0^1 r^{2k-1}\log(1/r)\,dr=1/(4k^2)\). One can first do this on \(\Phi_x(r\mathbb D)\) and exhaust \(\Omega\): their torsion functions increase to \(w_\Omega\) by the Dirichlet variational principle and the density of compactly supported tests, and convergence at \(x\) follows by the mean-value property for the torsion differences on a fixed small ball. The last inequality in (1) uses \(k\ge2\) for the nonfirst terms.

If \(T_\Omega\to T_B\), then \(\sup w_\Omega\to R^2/4\). Indeed [Talenti's rearrangement theorem](https://numdam.org/item/ASNSP_1976_4_3_4_697_0/) gives \(w_\Omega^*\le w_B\); a fixed shortfall below \(w_B(0)\) in the supremum would create a fixed integral deficit on a subdisk of \(B\). Equation (1) then forces the maximal conformal radius to tend to \(R\).

Choose the base point of \(\Phi\) at a maximum of conformal radius, and rotate the parametrization to make \(\Phi'(0)>0\). A maximum is attained: conformal radius is a positive continuous function of the base point bounded by four times its distance to the complement by Koebe; for a finite-area domain that distance tends to zero on sequences escaping every compact subset of the domain. The latter assertion follows from the distance going to zero at finite boundary points and from disjoint fixed-radius balls contradicting finite area along an escaping sequence otherwise. In the conformal chart the radius is \((1-|z|^2)|\Phi'(z)|\), so stationarity at \(z=0\) gives \(\Phi''(0)=0\). Translate the chosen point to zero and write
\[
 \Phi(z)=R\big(cz+\sum_{m\ge2}a_m z^{m+1}\big),\qquad
 \sigma=\sum_{m\ge2}(m+1)|a_m|^2,\quad c=\sqrt{1-\sigma},\quad
 h(z)=\sum_{m\ge2}(m+1)a_m z^m .
\]
In normalized area \(dA=dx\,dy/\pi\) on the unit disk, \(\|h\|_{A^2}^2=\sigma\). The preceding argument gives \(\sigma\to0\) on every sequence approaching the vertex, not just on smooth sequences.

## 2. Uniform quadratic expansion at small \(\sigma\)

Let \(\mathcal H=H_0^1(\mathbb D)\) have energy inner product \(\int \nabla u\cdot\nabla v\,dA\), and let \(\rho=|c+h|^2\). Conformal invariance of Dirichlet energy and change of variables give
\[
 \lambda_\Omega=\frac{1}{R^2\,\mu(\rho)},\qquad
 T_\Omega=\pi R^4\,\|\ell_\rho\|_{\mathcal H^*}^2,
\]
where \(\mu(\rho)\) is the largest eigenvalue of the self-adjoint form operator \(A_\rho\) on \(\mathcal H\) defined by \(\langle A_\rho u,v\rangle_\mathcal H=\int \rho\,u v\,dA\), and \(\ell_\rho(u)=\int \rho u\,dA\). The pullback is first an energy isometry of compactly supported smooth tests and then of their energy completions, so no regular boundary extension is needed. Compactness of the weighted form follows also from its norm approximation by the forms of polynomial truncations of \(h\) below.

The disk Bergman pointwise estimate \(|h(z)|\le\sqrt\sigma/(1-|z|^2)\), by Cauchy–Schwarz in the normalized monomial basis, and the disk Dirichlet Hardy inequality imply
\[
 \int |h|^2 |u|^2\,dA \le C\sigma\|u\|_\mathcal H^2.
\]
For the Hardy estimate one-dimensional integration by parts and Cauchy–Schwarz on every ray in \(1/2<r<1\) bound \(\int |u|^2/(1-r)^2\) by \(4\int |u_r|^2\) in unweighted radial length, since the inner endpoint contributes a nonpositive term; compare weighted radial lengths there and use Poincaré on the inner disk. By polarization and Cauchy–Schwarz, multiplication by \(|h|^2\) has form norm \(O(\sigma)\), and by \(h\) norm \(O(\sqrt{\sigma})\). The same orders hold for the linear functionals \(\ell_{|h|^2}\) and \(\ell_h\): for the former use \((\int|h|^2)^{1/2}(\int|h|^2u^2)^{1/2}\). The bounds for two different Bergman functions follow by the same Cauchy–Schwarz estimates, giving polynomial approximation in these norms.

Write
\[
 \rho=1+L+Q+O(\sigma^{3/2}),\qquad
 L=2\operatorname{Re}h,\quad Q=|h|^2-\sigma ,
\]
where the error statement holds in both the form and forcing norms. The simple isolated largest eigenvalue of \(A_1\) is \(j^{-2}\) and its energy-unit eigenvector is radial. The usual isolated-eigenvalue Taylor formula in bounded operator norm gives linear evaluation of \(A_L+A_Q\) on that vector plus the quadratic term in \(A_L\) with the fixed reduced resolvent, with \(O(\sigma^{3/2})\) error. For example the formula follows by eliminating the component orthogonal to the top eigenvector with the gapped resolvent, and expanding that resolvent to first order in the perturbation; its error is \(O(\|A_\rho-A_1\|^3)\). The linear term from \(L\) vanishes by radiality. Similarly, expanding the squared dual norm for \(T\), the term linear in \(\ell_L\) vanishes because the constant forcing has a radial representer. The inversions giving \(\lambda\) and \(1/T\) preserve the order of this error.

Thus both diagram coordinates have a continuous real quadratic leading form in \(h\), with error \(O(\sigma^{3/2})\) uniform over all admissible conformal maps. The forms are defined on the entire Bergman coefficient space by the operator formulas and are invariant under \(h(z)\mapsto h(e^{i\theta}z)\), since pullback by disk rotation is unitary and the unperturbed vector and forcing are radial. It follows that each quadratic form is diagonal on the distinct angular modes, with a coefficient times \(|a_m|^2\) (rotate/average, first for finite sums, then extend by continuity).

For a single mode, the area-one curve
\[
 \Phi_\epsilon(z)=R\big(\sqrt{1-(m+1)\epsilon^2}\,z+\epsilon z^{m+1}\big)
\]
is smooth and strictly convex for small real \(\epsilon\) with \(m\) fixed. For example its derivative remains close to a positive constant on the closed disk (injectivity by the line-integral test), and its smooth boundary curvature tends uniformly to the disk curvature. Its first normal speed is \(R\cos(m\theta)\). The smooth area-constrained Hessians of Lucardesi–Zucco Proposition 2.7 apply to this curve: the disk is critical under the area constraint, so the constrained second derivative depends on the first normal speed. The resulting diagonal coefficients are
\[
 \begin{split}
 \lambda_\Omega-\lambda_B
 &=\pi j^2\sum_{m\ge2}\left(1+j\frac{J_m'(j)}{J_m(j)}\right)|a_m|^2
       +O(\sigma^{3/2}),\\
 T_\Omega^{-1}-T_B^{-1}
 &=16\pi\sum_{m\ge2}(m-1)|a_m|^2+O(\sigma^{3/2}).                  \tag{2}
 \end{split}
\]
In the second line, equivalently the \(T_B-T_\Omega\) coefficient is \((m-1)/(4\pi)\), using \(T_B=1/(8\pi)\). As a separate check, for one mode on the unit disk in normalized area, the \(L\)-forcing in \(G=(-\Delta)^{-1}\) is \(2(m+1)r^m\cos(m\theta)\) and its solution is \(\tfrac12(r^m-r^{m+2})\cos(m\theta)\); combining its quadratic energy with \(2\langle Q,G1\rangle\) gives \(-(m-1)/4\), then multiply by \(\pi R^4\).

## 3. Sharpness and removal of the error

For every \(m\ge2\), Lucardesi–Zucco Lemma 3.5, especially (3.10), bounds the ratio of the two coefficients in (2) by
\[
 r_2\le r_m=\frac{16(m-1)}{j^2(1+j J_m'(j)/J_m(j))}<\frac{16}{j^2},
\quad
 r_2=\frac{32}{j^2(j^2-2)},\qquad \lim_{m\to\infty}r_m=\frac{16}{j^2}.
\]
Their Bessel bounds have the required \(j<m+1/2\) for \(m\ge2\). Each coefficient is positive, and \(m-1\ge(m+1)/3\) for \(m\ge2\). It follows from both bounds on \(r_m\) that the two quadratic leading terms in (2) are uniformly bounded below by a positive constant times \(\sigma\). Thus for a nondisk approaching the vertex the \(O(\sigma^{3/2})\) remainders are negligible in the slope ratio, which is a weighted average of the \(r_m\) up to \(o(1)\). The mode \(m=2\) attains the lower limit. For the upper limit take \(m\to\infty\) and for each \(m\) choose \(\epsilon\) small enough to preserve strict convexity and sufficiently well approximate the \(m\)-th limiting slope. This proves the asserted limits and simultaneously sharpens the smooth lower trial slope to the exact convex and simply connected minimum.
