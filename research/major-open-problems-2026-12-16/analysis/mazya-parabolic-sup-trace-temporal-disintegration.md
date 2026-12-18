# The other Maz'ya parabolic trace inequality: an exact temporal disintegration criterion

Let \(\Omega\subset\mathbb R^n\) be any open set, \(0<T<\infty\), and \(\mu\) a nonnegative Radon measure on \(\Omega\times[0,T)\). Consider
\[
 \iint |u|^2\,d\mu\le C\left(\int_0^T\|\nabla_xu(t)\|_2^2\,dt+
                  \sup_{0\le t<T}\|u(t)\|_2^2\right).
 \tag{1}
\]
The tests are smooth and vanish near the lateral boundary. At first one may use compact spatial support and support bounded away from \(T\), allowing nonzero values at zero. For this energy a smooth cutoff near \(T\) has no time-derivative cost, and spatial cutoffs at infinity approximate the gradient energy for every finite-energy smooth test. Precisely, use cutoffs bounded by one, with spatial derivative \(O(R^{-1})\) for the cutoff at radius \(R\); the extra error is \(O(R^{-1}\sqrt T\sup_t\|u(t)\|_2)\). On each spatially and temporally truncated cylinder lateral vanishing gives compact interior spatial support. Fatou's lemma then passes (1) to the stated class without changing its constant.

Write
\[
 \mu(dx,dt)=\mu_t(dx)\,dt+\mu_{\mathrm s}(dx,dt)
\]
for its absolutely continuous and singular parts **in the time variable**; the measures \(\mu_t\) need not have spatial densities. This decomposition is well defined even if the unweighted time marginal is not \(\sigma\)-finite. Choose a positive measurable weight \(w(x,t)\) with \(w\mu\) finite and \(w\) bounded below on compact subsets (use successive layers of a compact exhaustion). Split the finite time marginal of \(w\mu\) into its Lebesgue-absolutely-continuous and singular parts, and take a Borel null set supporting the latter. Restriction to this time null set gives \(\mu_{\mathrm s}\); disintegrate the complementary part of \(w\mu\) over \(dt\) and divide the resulting kernels by \(w\) to obtain locally finite \(\mu_t\) almost everywhere. Equivalence of the weighted time marginals for different positive \(w\) makes the decomposition independent of this choice.

For \(c>0\) define the slice bound
\[
 k_c(t)=\sup_{\phi\in C_c^\infty(\Omega),\ \|\phi\|_2=1}
             \left(\int_\Omega|\phi|^2\,d\mu_t-c\|\nabla\phi\|_2^2\right)_+.
 \tag{2}
\]

**Theorem.** A number \(C>0\) is admissible in (1) if and only if there is a finite nonnegative temporal measure \(\nu_{\mathrm s}\perp dt\) on \([0,T)\) such that
\[
 \mu_{\mathrm s}\le dx\otimes\nu_{\mathrm s},\qquad
 \int_0^T k_C(t)\,dt+\nu_{\mathrm s}([0,T))\le C .
 \tag{3}
\]
In particular existence of a trace constant is exactly integrability of \(k_c\) for some finite \(c\), and finite integrated \(L^\infty(dx)\) density of the time-singular slices. Equivalently one may replace the first condition involving \(k_c\) by a family of purely spatial capacitary dominations with a common Dirichlet coefficient and an integrable \(L^2\) coefficient (§3).

This gives a characterization for the **first** trace inequality (7.3) of [Maz'ya's Problem 56, §7.2, p. 29 (2018)](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=29), in all dimensions and without an assumption on \(\partial\Omega\). The condition is not one-set testing with Pierre's heat capacity: [Zeraoulia (June 2026), Theorem 1.1 and §7](https://www.preprints.org/manuscript/202606.1540) disproves that sufficiency in \(n\ge3\), explicitly leaving \(n=1,2\); §4 below gives a same-model counterexample in every dimension. The elliptic slice characterization is classical Maz'ya; the reduction to one common temporal measure uses a finite-dimensional separation of squared tests. This is distinct from the [Hilbert derivative-energy one-set theorem](mazya-parabolic-hilbert-trace-one-set-capacity.md).

## 1. A single measure simultaneously dominates the supremum term

The key is that (1) with constant \(C\) implies, for every finite real test family \(u_1,\ldots,u_m\) and nonnegative coefficients \(b_i\),
\[
 \sum_i b_i\left(\iint |u_i|^2d\mu-C\int_0^T\|\nabla u_i(t)\|_2^2dt\right)
 \le C\,\max_{t\in[0,T]}\sum_i b_i\|u_i(t)\|_2^2.
 \tag{4}
\]
Indeed use the smooth admissible function \((\epsilon^2+\sum_i b_i u_i^2)^{1/2}-\epsilon\) in (1), with \(\epsilon>0\). Its squared gradient is at most \(\sum_i b_i|\nabla u_i|^2\) by Cauchy–Schwarz and its square is at most \(\sum_i b_i u_i^2\). Monotone convergence of its square as \(\epsilon\downarrow0\) gives (4). Real tests suffice throughout, since the corresponding integrated inequalities sum for real and imaginary parts.

For each test \(u_i\) denote the corresponding bracket in (4) by \(d_i\), and the continuous function \(t\mapsto\|u_i(t)\|_2^2\) by \(g_i\), extended by zero at \(T\). Let \(\mathcal M_C\) be the compact convex set of nonnegative Borel measures on the compact interval \([0,T]\) of total mass at most \(C\), with the weak topology. Given the finite family, the image \(\{(\int g_i\,d\nu)_i:\nu\in\mathcal M_C\}\) is compact convex. Its downward closure is a closed convex set. If it did not contain \(d=(d_i)_i\), strict finite-dimensional separation would give a separating vector \(b_i\ge0\) (otherwise its supremum on the downward closure is infinite), and would contradict (4) since the supremum over \(\mathcal M_C\) is \(C\max_t\sum b_i g_i(t)\). Thus one common \(\nu\) works for any finite subset. The closed inequalities have the finite intersection property in \(\mathcal M_C\), so one \(\nu\) works for **all** tests:
\[
 \iint |u|^2d\mu\le C\int_0^T\|\nabla u(t)\|_2^2dt
                         +\int\|u(t)\|_2^2\,d\nu(t).
 \tag{5}
\]
Mass at \(T\) can be dropped. Conversely (5) with \(\nu([0,T))\le C\) implies (1).

## 2. Exact disintegration and the constant

Test (5) on \(u(x,t)=\phi(x)\eta(t)\), with \(\phi\in C_c^\infty(\Omega)\) and \(\eta\) smooth supported away from \(T\), permitting \(\eta(0)\ne0\). Nonnegative smooth cutoff squares test positivity of locally finite measures on the half-closed interval. Therefore
\[
 \int_\Omega|\phi(x)|^2\,\mu(dx,dt)
 \le C\|\nabla\phi\|_2^2\,dt+\|\phi\|_2^2\,\nu(dt)
 \tag{6}
\]
as temporal measures. Write \(\nu=f(t)dt+\nu_{\mathrm s}\). The time-singular part of (6) says for every Borel time set \(B\) that \(\int_\Omega|\phi|^2\,\mu_{\mathrm s}(dx,B)\le\|\phi\|_2^2\nu_{\mathrm s}(B)\). Testing cutoff squares in space proves the product domination on rectangles; finite unions and the monotone-class theorem on a compact spatial exhaustion give domination on all product Borel sets. The absolutely continuous part of (6) bounds the numerator before the positive part in (2) by \(f(t)\) simultaneously for all normalized tests, almost everywhere. To remove exceptional-set dependence on the test, first use a countable collection dense in \(C^1\) among smooth functions with supports in the members of a fixed compact exhaustion of \(\Omega\), and then use local finiteness of \(\mu_t\) and uniform convergence. The same collection, after \(L^2\) normalization, gives the supremum in (2), so \(k_C\) is measurable. We have \(k_C\le f\) almost everywhere and (3) follows.

Conversely, (2) bounds the \(\mu_t\) integral of any smooth spatial test by \(C\|\nabla\phi\|_2^2+k_C(t)\|\phi\|_2^2\) on a common full-measure set. Integrate at \(\phi=u(\cdot,t)\), add the product domination of \(\mu_{\mathrm s}\), and use (3) to prove (1).

The singular condition can, if desired, use only the data of \(\mu_{\mathrm s}\). Disintegrate it as \(\sigma_t(dx)\rho(dt)\) with a finite singular \(\rho\) by the same weighting construction. Put \(b(t)=\sup_{\|\phi\|_2=1}\int|\phi|^2d\sigma_t\) over the same countable dense spatial tests. It equals the essential supremum of the density of \(\sigma_t\) when that measure has bounded density, and is infinite otherwise, because spatial cutoff squares characterize domination by Lebesgue measure. The least temporal measure dominating \(\mu_{\mathrm s}\) in (3) is \(b\rho\): testing rectangles and taking the countable supremum of densities proves necessity, and pointwise spatial domination proves sufficiency. Thus (3) is also a direct test of the exact constant \(C\) from the two disintegrations.

## 3. A spatial capacity-only version of the absolutely continuous test

For \(a>0\) and \(b\ge0\) define the elliptic capacity of a compact subset \(K\subset\Omega\) by
\[
 \operatorname{cap}_{a,b}(K)=\inf_{\phi\in C_c^\infty(\Omega),\ \phi\ge1\ {\rm near}\ K}
                 (a\|\nabla\phi\|_2^2+b\|\phi\|_2^2).
\]
Existence in (1) is equivalent to finite integrated temporal singular density as above and, for some \(a>0\) and measurable \(b\ge0\) with \(\int b(t)\,dt<\infty\),
\[
 \mu_t(K)\le \operatorname{cap}_{a,b(t)}(K)
 \quad\text{for every compact }K\subset\Omega,\text{ for a.e. }t.
 \tag{7}
\]
Necessity follows from (2), with \(a=C,\ b=k_C\). For the reverse use the classical elliptic capacitary inequality, including its zero-order term. Briefly, for a smooth spatial \(\phi\), the truncated ramps \(w_j=\min(2^j,(|\phi|-2^j)_+)\) are constant \(2^j\) in a neighborhood of every compact subset of \(\{|\phi|>2^{j+1}\}\). Interior mollification makes them smooth admissible ramps with the same neighborhood property. The gradient costs sum at most \(\|\nabla\phi\|_2^2\) since the active bands are disjoint, and \(\sum_j w_j^2\le (4/3)|\phi|^2\) pointwise. Applying (7), compact inner regularity and the dyadic layer bound gives \(\int|\phi|^2d\mu_t\le D(a\|\nabla\phi\|_2^2+b(t)\|\phi\|_2^2)\) with a universal constant \(D\). This is exactly the finite integrated condition from (2), with \(c=Da\). No unrestricted space–time one-set equivalence is used.

## 4. Pierre one-set domination still fails for (1), also in dimensions one and two

Take \(\Omega=B(0,1)\), \(T=1\), \(t_j=\frac12-2^{-j-2}\), \(r_j=2^{-2j-6}\), \(\ell_j=2^{-6j-20}\) for \(j\ge1\). Let \(B_j=B(0,r_j)\), let \(I_j\) be the interval of length \(\ell_j\) centered at \(t_j\), and put
\[
 d\mu=\sum_{j\ge1}\ell_j^{-1}\mathbf1_{B_j\times I_j}\,dx\,dt .
\]
This is finite, jointly absolutely continuous, and supported in a compact interior subcylinder. It fails (1): choose \(L^2\)-normalized smooth \(\phi_j\) supported in \(B_j\) by spatial scaling, and smooth time cutoffs \(\eta_j\in[0,1]\) equal to one on \(I_j\) and supported in concentric intervals of length \(3\ell_j\). These supports are disjoint. For \(u_N=\sum_{j\le N}\eta_j\phi_j\), the supremum term is at most one, the gradient cost at most \(C_n\sum_j\ell_j/r_j^2<\infty\), and the trace integral equals \(N\).

To prove the one-set domination, we show directly that this \(\mu\) satisfies the **second**, derivative-energy trace inequality. Even-reflect any test across \(t=0,1\) to the time circle of length 2; the periodic Hilbert energy doubles. Let \(A=-\Delta_D\) on \(\Omega\). The periodic Riesz kernel of that energy, as an \(L^2(\Omega)\) operator in the two time variables, is
\[
 G(t,s)=\tfrac12\sum_{k\in\mathbb Z}e^{-|t-s+2k|A}.
\]
This follows by taking the time Fourier coefficients of the periodized \(e^{-|t|\lambda}/2\), whose full-line transform is \(\lambda/(\lambda^2+\tau^2)\). On the middle half of the time cylinder, the \(k\ne0\) terms have uniformly bounded summed spatial kernels. Indeed the Dirichlet heat kernel is bounded by the free heat kernel, and for \(h\ge1\) its supremum decays exponentially using the factorization through \(e^{-(h-1)A}\) between two half-time kernels and the positive Dirichlet spectral gap. The \(k=0\) term is a contraction in \(L^2(\Omega)\), and its kernel off the equal-time slice has supremum at most \(C_n|t-s|^{-n/2}\).

For any finite number of blocks let \(J\) restrict the periodic Hilbert energy space into the direct sum of the block \(L^2\) spaces \(L^2(B_j\times I_j,dx\,dt/\ell_j)\). Each finite restriction is bounded since these densities are bounded. The \(ij\) block of \(JJ^*\) is the preceding Riesz kernel restricted to the two balls and time intervals, integrated against the normalized time measure in block \(j\). The diagonal block norm is \(O(1)\), by the \(L^2(\Omega)\) contraction bounds and Cauchy–Schwarz in the normalized time measures. For \(i<j\) the distance of the time intervals is at least \(2^{-i-4}\). Bounding the spatial Hilbert–Schmidt norm by the spatial kernel supremum times \(|B_i|^{1/2}|B_j|^{1/2}\), and again using normalized time integration, yields
\[
 \|(JJ^*)_{ij}\|\le C_n(r_i r_j)^{n/2}(1+2^{(i+4)n/2})
                    \le C'_n\,2^{-n(i/2+j)} .
\]
The transpose blocks satisfy the symmetric bound. The matrix of block norms has uniformly bounded row and column sums. The elementary Schur bound therefore gives a uniform bound on \(\|J\|^2=\|JJ^*\|\), and monotone convergence gives the derivative-energy trace inequality for the full measure. Testing a smooth obstacle now gives \(\mu(K)\lesssim c_I(K)\) for every compact subset of the half-closed cylinder. On compact interior sets this is Pierre heat-capacity domination by his 1983 theorem; for general compact subsets of the half-closed cylinder use the interior support or the explicit free-endpoint convention. This proves failure of first-energy one-set sufficiency with the same kinds of test and measure as in the \(n\ge3\) prior, but without a dimension restriction.
