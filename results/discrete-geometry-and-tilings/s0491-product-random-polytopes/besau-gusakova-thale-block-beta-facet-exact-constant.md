# Exact expected facet asymptotics for every block-beta product

*Research draft. Independently checked; no external peer review.*

**Original question.** Besau–Gusakova–Thäle, [*Random polytopes in convex bodies: Bridging the gap between extremal containers*, arXiv:2411.19163 (2024), Open Problem 5.3](https://arxiv.org/pdf/2411.19163#page=34), ask for the leading constant in their expected facet-count theorem. Their Theorem 1.1 already determines the power of \(n\) and of \(\log n\). Here is a positive, finite, explicitly parameterized integral for the exact constant in the full scope of that theorem, including all ties and all \(\beta_i\ge0\). The genuinely mixed case retains the unscaled blocks rather than replacing them all by paraboloids. The equivalent also holds in the Poissonized model; the order assertion of their Conjecture 5.7 already follows from the original estimate and ordinary Poisson count concentration. The single-block uniform constant is credited to Affentranger in Open Problem 5.3 itself; single-block beta facet formulae are available in [Kabluchko–Temesvari–Thäle](https://arxiv.org/abs/1707.02253). The new conclusion is the full mixed-block leading equivalent. No negative beta parameter or variance assertion is made.

Let \(m\ge1\), \(d_i\ge1\), \(d=\sum_i d_i\), and independently in each block use probability density \(c_i(1-|x|^2)^{\beta_i}\) on \(B^{d_i}\), where
\[
c_i=\frac{\Gamma(d_i/2+\beta_i+1)}{\pi^{d_i/2}\Gamma(\beta_i+1)},\qquad \beta_i\ge0 .
\]
Let \(P_n\) be the convex hull of \(n\) independent samples from the product. Set
\[
q_i=\frac{d_i+1}{2}+\beta_i,\quad
\delta_i=\frac{d_i-1}{2q_i},\quad
\delta=\max_i\delta_i,\quad
I=\{i:\delta_i=\delta\},\quad J=[m]\setminus I,\quad \ell=|I|,\quad \lambda=d-\delta .
\]
If \(k_i=(d_i+\beta_i)/(1+\beta_i)\), then \(\delta_i=(k_i-1)/(k_i+1)\), so \(I\) is the original set of maximal beta-adjusted dimensions.

## 1. The constant

For variables \(t_i\in[0,\infty]\), use \(b_i=\min(t_i,1)\), \(a_i=b_i/t_i\), with the endpoint conventions \(a_i=1\) at zero and \(a_i=0\) at infinity. We will apply the following functions where at least one \(a_i=1\). Write \(z=(r_i,y_i)_i\in\prod_i(\mathbb R\times\mathbb R^{d_i-1})\) and define
\[
\begin{split}
D_b&=\{z:0\le r_i\le 2,\ |y_i|^2\le 2r_i-b_i r_i^2\text{ for all }i\},\\
\psi_b(z)&=\prod_i c_i(2r_i-b_i r_i^2-|y_i|^2)^{\beta_i}\quad(z\in D_b),\\
\mathscr C(t)&=\int_{D_b\cap\{\sum a_i r_i\le1\}}\psi_b(z)\,dz,\\
\mathscr F(t)&=|a|^{-d-1}\int_{(D_b\cap H_a)^d}
 \operatorname{vol}_{d-1}\!\big(\operatorname{conv}(z_1,\ldots,z_d)\big)
 \prod_{k=1}^d\psi_b(z_k)\,dH_a(z_1)\cdots dH_a(z_d),\qquad
 H_a=\{z:\textstyle\sum_i a_i r_i=1\}.
\end{split}
\]
Here \(|a|\) is the Euclidean norm and \(dH_a\) is Euclidean \((d-1)\)-measure. As usual the zero-dimensional volume of a one-point simplex is one. Powers of exponent zero in the density are one on the domain; outside it the density is zero. The apparent truncation at \(r_i=2\) does not affect the cap or section when \(b_i<1\), since then \(a_i=1\) forces \(r_i\le1\).

Write \(\omega_{j-1}=\operatorname{area}(S^{j-1})\), including \(\omega_0=2\). The answer is
\[
\boxed{\displaystyle
 \mathbb E f_{d-1}(P_n)\sim C_{\beta,\mathbf d}\,n^\delta(\log n)^{\ell-1},
 \qquad
 C_{\beta,\mathbf d}=
 \frac{\prod_i\omega_{d_i-1}}{d}\,
 \frac{\Gamma(\lambda)}{(\ell-1)!\prod_{i\in I} q_i}
 \int_{(0,\infty)^J}
 \frac{\mathscr F(0_I,t_J)}{\mathscr C(0_I,t_J)^\lambda}
 \prod_{j\in J}\left[t_j^{-d_j-1} b_j^{\,\delta q_j+(d_j+1)/2}\right]dt_J .
}\tag{1}
\]
When \(J\) is empty there is no integral beyond evaluation of the displayed ratio. In particular every highest-dimension block is a paraboloidal block in the formula, even when several share the lead; the remaining blocks range over their exact rescaled sections.

## 2. Reciprocal slopes remove the spherical coupling

For a unit normal \(w=(v_i u_i)_i\), \(u_i\in S^{d_i-1}\), \(v_i\ge0\), \(\sum_i v_i^2=1\), the support value of the product is \(\sum_i v_i\), and the spherical integration has block factor \(\prod_i\omega_{d_i-1}\) and remaining density \(\prod_i v_i^{d_i-1}\,d\sigma(v)\) on the positive part of \(S^{m-1}\). Put \(h=\sum_i v_i-s>0\) for the inward depth of the section at signed height \(s\). Directions with some \(v_i=0\) are null for the full sphere, and the zero-depth case is null in \(s\).

The probability that a tuple spanning the section hyperplane forms a facet is the sum of the probabilities that all other samples lie on one side or the other. The affine Blaschke–Petkantschin formula ([original paper, Proposition 2.1](https://arxiv.org/pdf/2411.19163#page=8)) has prefactor \((d-1)!/2\) under integration over the full sphere and all signed heights. The two halfspace terms give equal integrated contributions by reversing both signs, leaving prefactor \((d-1)!\binom nd\) for the term \((1-p_{\mathrm{cap}})^{n-d}\). General position holds by absolute continuity. The same formula with no caps or facet tests normalizes the integral of the section simplex weight against \(d\sigma(w)\,ds\) to \(2/(d-1)!\).

Change variables by \(t_i=h/v_i\), so \(v_i=h/t_i\) and \(h=(\sum_i t_i^{-2})^{-1/2}\). The polar volume element of \((v_i/h)_i\) is \(h^{-(m+1)}dh\,d\sigma(v)\); coordinatewise reciprocal change then gives
\[
 \prod_i v_i^{d_i-1}\,dh\,d\sigma(v)
       =h^{d+1}\prod_i t_i^{-d_i-1}\,dt_i.                     \tag{2}
\]
This holds also for the single block, with counting measure on the positive point of \(S^0\).

In the original block, take \(u_i\) as axial coordinate and write the deficit and tangent as \(1-u_i\cdot x_i=b_i r_i,\ x_i^\perp=\sqrt{b_i}\,y_i\) (identifying the orthogonal space with \(\mathbb R^{d_i-1}\)). The volume Jacobian is \(B=\prod_i b_i^{(d_i+1)/2}\), and densities supply \(\prod b_i^{\beta_i}\) per point. For \(\min t_i\le1\), this changes the cap exactly into \(D_b\cap\{\sum a_i r_i\le1\}\) and its probability is \(\mathscr C(t)\prod b_i^{q_i}\). On the section, the new normal before normalization has length \(h|a|\), so the linear section Jacobian is \(B/(h|a|)\). It multiplies each of the \(d\) integration measures and the simplex volume itself. Consequently the factor \(h^{-d-1}\) cancels (2) exactly. With
\[
 W_i(t)=t^{-d_i-1}\min(t,1)^{\,d q_i+(d_i+1)/2},
\]
we obtain the exact facet integral on this region:
\[
 (d-1)!\binom nd\,\bigl(\prod_i\omega_{d_i-1}\bigr)
 \int_{\min t_i\le1}
 \mathscr F(t)\bigl(1-\mathscr C(t)\prod_i b_i^{q_i}\bigr)^{n-d}
 \prod_i W_i(t_i)\,dt_i .                                    \tag{3}
\]
On the discarded region where all \(t_i>1\), the cap contains the product of the original block strips with \(0\le1-u_i\cdot x_i\le 1/(2m)\). Each has a fixed positive mass by block rotation invariance. Thus the discarded term is exponentially small, using the unweighted section-integral normalization above.

The two functions in (3) are uniformly bounded, uniformly positive, and continuous in the compact parameter set of \((a,b)\) under consideration, including the \(t=0,\infty\) endpoints. For the cap, dominate on the fixed bounded ambient box and observe that the cutting and block-boundary polynomials are nontrivial. A fixed small block rectangle with positive slack gives a positive lower bound. For the section, locally solve one axial coordinate \(r_i=(1-\sum_{j\ne i}a_j r_j)/a_i\) with \(a_i\) bounded away from zero. The Jacobian \(|a|/a_i\) is bounded. Upon substitution the cutting boundaries and block-boundary polynomials remain nontrivial: in a one-dimensional eliminated block the axial coordinate is either nonconstant or equals \(1/a_i\); at a parameter for which we choose \(a_i=1\), the latter is 1 and has strictly positive block slack. For the other blocks the corresponding axial variable is free. Dominated convergence applies at each such parameter, including all parts of the simplex integral. Finally, the section point \(r_i=1/\sum_j a_j,\ y_i=0\) has all axial and block slacks bounded below by constants depending only on \(m\). A fixed relative ball about that point lies in the section domain, where the weight is uniformly bounded below. Putting the vertices of a nondegenerate simplex in small relative subballs gives a uniform positive lower bound for \(\mathscr F\). These arguments treat \(d=1\) by the zero-dimensional convention.

## 3. Product Laplace integral, including ties and saturated blocks

For \(0<t_i<1\) use \(x_i=t_i^{q_i}\). The weight becomes
\[
 W_i(t_i)\,dt_i=q_i^{-1}x_i^{\,d-\delta_i-1}\,dx_i.
\]
First take all \(i\in I\) in this range, and fix \(t_J\in(0,\infty)^J\). Put \(P=\prod_{j\in J}b_j^{q_j}\). For those \(\ell\) leading coordinates let \(y_i=-\log x_i\); the measure is \(\prod_{i\in I}q_i^{-1}\) times \(e^{-\lambda S}\,dy\) with \(S=\sum y_i\). At fixed \(S\) substitute \(y_i=S U_i\), where \(U\) is uniform on the coordinate simplex, using radial weight \(S^{\ell-1}/(\ell-1)!\). For \(\ell=1\) use \(U=1\). The variable \(z=nP e^{-S}\) then gives \(n^{-\lambda}P^{-\lambda} z^{\lambda-1}dz\) (absolute value) and \(S=\log(nP/z)\), \(0<z\le nP\).

At each fixed \(z>0\), each positive \(P\), and almost every simplex point \(U\), \(S\to\infty\) and all leading \(t_i\to0\). The binomial term tends to \(e^{-z\mathscr C(0_I,t_J)}\), and \(S/\log n\to1\). This is dominated by a constant times \(z^{\lambda-1}(1+\log_+(1/z))^{\ell-1}e^{-c z}\) after factoring out \(n^{-\lambda}(\log n)^{\ell-1}P^{-\lambda}\), because \(P\le1\) and \(\mathscr C\) is bounded below. Integral domination also holds in \(t_J\): \(P^{-\lambda}\prod_{j\in J}W_j(t_j)\) has at zero, in \(x_j=t_j^{q_j}\), only the integrable powers \(x_j^{\delta-\delta_j-1}\), and at infinity the factors \(t_j^{-d_j-1}\). Integrating the limiting \(z\) variable gives \(\Gamma(\lambda)\mathscr C(0_I,t_J)^{-\lambda}\). This proves the integral part of (1) on the main region.

For completeness, split the complement within (3) by the nonempty set \(A\) of indices with \(t_i<1\). The indices outside \(A\) carry finite univariate integrals and do not enter the cap product. The same product calculation with bounded coefficients and \(I\) replaced by the maximizers in \(A\) bounds this integral by \(O(n^{-(d-\delta_A)}(\log n)^{\ell_A-1})\), where \(\delta_A=\max_{i\in A}\delta_i\) and \(\ell_A\) is the number of maximizers in \(A\). Either \(\delta_A<\delta\), or \(\delta_A=\delta\) and \(\ell_A<\ell\). Each such contribution is negligible. The prefactor \((d-1)!\binom nd\sim n^d/d\) now proves exactly (1). The constant is positive and finite by the section and cap bounds and the same integrability. This treatment in particular does not estimate a one-coordinate Laplace integral by its large-argument form when its argument can be small.

## 4. Normalization check and Poissonization

For the uniform square, \(m=2,d_i=1,q_i=1,\ell=2,\delta=0\), the two-block limiting cap is the unit coordinate triangle of constant density \(1/4\), so \(\mathscr C=1/8\). The section is the segment joining \((0,1)\) to \((1,0)\), length \(\sqrt2\); two independent points on it have expected separation \(\sqrt2/3\). Thus \(\mathscr F=|\!(1,1)\!|^{-3}\,(\sqrt2)^2(\sqrt2/3)/16=1/48\), and (1) gives the classical \(8/3\) multiplying \(\log n\).

For an independent \(N\sim\operatorname{Pois}(n)\), \(|N-n|\le n^{3/4}\) has probability tending to one with exponentially small complement. The deterministic equivalent is uniform over the integers in that window, and \(N^\delta(\log N)^{\ell-1}\) is uniformly equivalent to its value at \(n\). The contribution of the complement is negligible by \(f_{d-1}(P_N)\le C_d(1+N)^d\), Poisson concentration, and Cauchy–Schwarz. This proves the same equivalent, with the same constant, after Poissonization.
