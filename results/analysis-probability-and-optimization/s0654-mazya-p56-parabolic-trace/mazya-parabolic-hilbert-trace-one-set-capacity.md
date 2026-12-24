# A one-set capacitary criterion for Maz'ya's Hilbert parabolic trace inequality

**Theorem.** Let \(\Omega\subset\mathbb R^n\) be bounded open (no boundary regularity), \(0<T<\infty\), and let \(\mu\) be a nonnegative Radon measure on \(Q_*=\Omega\times[0,T)\). Write \(V=H_0^1(\Omega)\) with norm \(\|\nabla\cdot\|_2\), and \(V'\) for its dual. Set
\[
 \mathcal E_I(u)=\int_0^T\big(\|\nabla_x u(t)\|_2^2+\|u_t(t)\|_{V'}^2\big)\,dt.
\]
For compact \(K\subset Q_*\) let \(c_I(K)\) be the infimum of \(\mathcal E_I(v)\) over smooth \(v\) of compact spatial support and \(v\ge1\) on a relatively open neighborhood of \(K\) in \(Q_*\). No time endpoint condition is imposed. Then the following are equivalent:
\[
 \int_{Q_*}|u|^2\,d\mu\le C\,\mathcal E_I(u),\qquad
 \mu(K)\le B c_I(K)\quad\text{for every compact }K\subset Q_* .
 \tag{1}
\]
The continuous trace of the graph-energy completion is the unique extension of the smooth-core trace, not evaluation of an arbitrary a.e. representative. The trace bound holds for every smooth \(u\) vanishing near the lateral boundary, of finite energy, and one can take \(C=64B\). Necessity gives \(B\le C\). The proof works as stated on a possibly unbounded open set with the global Dirichlet Poincaré inequality for the spatial core (and for tests in the indicated \(V,V'\) energy space). It does not assume absolute continuity of \(\mu\) in space or in time.

**Source and scope.** This is the affirmative one-set characterization for the **second** trace inequality of [Maz'ya's Problem 56, §7.2, p. 29 (2018)](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=29), on every bounded spatial domain, including the initial slice in the printed half-closed cylinder. For compact sets in the open cylinder, our capacity agrees up to fixed multiplicative constants with Pierre's usual heat capacity, by his [1983 Theorem 1(ii)](https://epubs.siam.org/doi/10.1137/0514044) ([author's report, pp. 6–7](https://dtic.minsky.ai/index/ADA093570/pdf#page=10)): his Sobolev-space infimum uses domination almost everywhere on an open neighborhood and no terminal test condition. On the half-closed cylinder the definition above gives an explicit free-time normalization, including all initial-slice sets. [Moring–Scheven (2025), Appendix A](https://link.springer.com/article/10.1007/s11118-025-10193-5) also compare smooth and variational capacities in their settings. Neither comparison is a strong level-set inequality. [Zeraoulia (June 2026), Theorem 1.1 and §7](https://www.preprints.org/manuscript/202606.1540) gives a counterexample to one-set sufficiency for the **first** energy, with \(\sup_t\|u(t)\|_2^2\) in place of the derivative term, and explicitly leaves the second energy untreated. The two energies are not interchangeable here. In contrast to fractional heat-source capacities based on \(L^q_tL^p_x\) norms, this statement concerns exactly the negative spatial norm of the time derivative.

## 1. Free endpoints and compact-set obstacles

Let \(I=(0,T)\), \(H=L^2(\Omega)\), and \(\mathcal W_I=L^2(I;V)\cap H^1(I;V')\). Poincaré gives \(V\hookrightarrow H\hookrightarrow V'\). The norm squared on \(\mathcal W_I\) is \(\mathcal E_I\). Even reflection across \(0,T\) gives a \(2T\)-periodic element \(\widetilde v\) in \(\mathcal W_{\rm per}\), with energy \(2\mathcal E_I(v)\); there is no jump in \(V'\), since \(H^1(I;V')\) has continuous \(V'\)-valued representatives. Its restriction is the inverse on even elements. Smooth tests of compact spatial support are dense: reflect, apply finite Fourier summation in time (for example Fejér means in both Bochner norms), approximate the finitely many spatial coefficients in \(V\) by \(C_c^\infty(\Omega)\), and restrict. The latter approximation also holds in \(V'\) by Poincaré.

For a relatively open set \(U\subset Q_*\) put
\[
 c_I^{\rm ae}(U)=\inf\{\mathcal E_I(v):v\in\mathcal W_I,\ v\ge1\text{ a.e. on }U\cap(\Omega\times I)\}.
\]
For compact \(K\) we have exactly \(c_I(K)=\inf_{U\supset K} c_I^{\rm ae}(U)\). The direction \(\ge\) follows from using smooth obstacles in the variational infimum. For the reverse, fix a competitor \(v\) and a relatively open \(U\supset K\). On the reflected cylinder, the two reflected copies of \(K\) are compactly inside an open neighborhood on which \(\widetilde v\ge1\) almost everywhere. This remains true at time zero because \(U\) is relatively open; \(K\) has positive distance from time \(T\). Choose a smooth spacetime cutoff \(\eta\) supported there, equal to one near the two copies, and a second cutoff \(\zeta\) supported there and equal to one near \(\operatorname{supp}\eta\). Convolve \(\zeta\widetilde v\) in space and periodic time by a nonnegative smooth approximate identity, extending by zero in space outside the compact interior support. Call the result \(v_\epsilon\). For small \(\epsilon\), \(v_\epsilon\ge1\) on a neighborhood of the copies of \(K\). The replacement \(\widetilde v+\eta(v_\epsilon-\widetilde v)\) converges in \(\mathcal W_{\rm per}\) to \(\widetilde v\). Indeed smooth multiplication is bounded on \(V,V'\); for distributions supported in a fixed spatial compact interior set the \(V'\) and ambient \(H^{-1}\) norms are equivalent, by cutting off their test functions and using Poincaré. Thus the usual local mollification converges in both terms of the energy. Replacing the remaining term \((1-\eta)\widetilde v\) by \((1-\eta)\) times its smooth-core approximants, while keeping \(\eta v_\epsilon\) fixed, gives smooth admissible functions converging in energy. Restrict to \(I\) and let \(\epsilon\) tend to zero.

Let \(\widetilde U\) be the even reflection of \(U\) up to null time slices. Its periodic a.e. obstacle capacity is exactly \(2c_I^{\rm ae}(U)\): extension gives one direction and averaging any competitor with its time reversal then restricting gives the other. This argument does not assert that a measure on the initial slice disappears under reflection; it uses reflection only to compare energies of obstacles.

## 2. Uniformly bounded penalized capacitary potentials

Let \(A=-\Delta_D\) on \(H\), the self-adjoint Dirichlet generator associated with \(\|\nabla\cdot\|_2^2\). For a periodic \(L^2\) density \(F\), the Riesz solution \(G F\in\mathcal W_{\rm per}\), defined by \(\mathcal E_{\rm per}(GF,h)=\iint Fh\) (using the polarized energy), is
\[
 GF=\frac{w_++w_-}{2},\qquad (\pm\partial_t+A)w_\pm=F
 \quad\text{with periodic time}.
 \tag{2}
\]
Indeed on a time Fourier mode of frequency \(\tau\) and spectral variable \(\lambda>0\) of \(A\), the energy multiplier is \(\lambda+\tau^2/\lambda\), and its reciprocal is the average of \((\lambda+i\tau)^{-1}\) and \((\lambda-i\tau)^{-1}\). Poincaré gives \(\lambda\ge\lambda_0>0\) and justifies the formula in \(\mathcal W_{\rm per}\), as well as the usual weak equations for \(w_\pm\). If \(F\ge0\), both \(w_\pm\ge0\) by the positive Dirichlet heat semigroup formula \(\int_0^\infty e^{-sA}F(t\mp s)\,ds\); the integral converges in spacetime \(L^2\).

Let \(O\) be a measurable periodic obstacle of finite Lebesgue measure with finite a.e. obstacle capacity. For \(m>0\) minimize
\[
 \mathcal E_{\rm per}(v)+m\iint_O(1-v)_+^2
 \tag{3}
\]
over \(\mathcal W_{\rm per}\). Strict convexity, coercivity and weak lower semicontinuity give a unique minimizer \(v_m\). Its Euler equation is \(v_m=G F_m\), where \(F_m=m(1-v_m)_+\mathbf1_O\) is a nonnegative \(L^2\) density. By (2), \(w_\pm\ge0\) and on \(\{F_m>0\}\) both \(w_\pm\le 2v_m<2\). Test the two weak heat equations with \((w_\pm-2)_+\in L^2(V)\). The time derivative integral is zero, also in the backward equation: it is the integral over a period of the derivative of \(\frac12\|(w_\pm-2)_+\|_H^2\) by the standard Hilbert-triple truncation chain rule. This rule follows by smoothing in time, using continuity of positive-part truncation in \(L^2(V)\), and then passing in the \(L^2(V')\)–\(L^2(V)\) pairing. The source integral is zero since the test vanishes on \(\{F_m>0\}\). Therefore \(\iint|\nabla(w_\pm-2)_+|^2=0\), and
\[
 0\le v_m\le2\quad\text{a.e.}
 \tag{4}
\]
Only regular penalized densities have been used, not a pointwise heat kernel on a singular contact measure.

Write \(M_m=\iint F_m\). Testing the Euler equation by \(v_m\) and noting that \(F_m(1-v_m)=m(1-v_m)_+^2\mathbf1_O\) gives
\[
 M_m=\mathcal E_{\rm per}(v_m)+m\iint_O(1-v_m)_+^2.
 \tag{5}
\]
This minimum is nondecreasing in \(m\) and bounded above by the a.e. obstacle capacity of \(O\). The sequence \(v_m\) is bounded in \(\mathcal W_{\rm per}\); its obstacle violation tends to zero in \(L^2(O)\). Every weak cluster at \(m\to\infty\) is admissible, by weak lower semicontinuity of the violation norm, and has energy at most \(\lim M_m\). Thus \(M_m\) increases to the capacity, including the zero-capacity case.

## 3. The level sum and the trace criterion

For a real finite-energy smooth \(u\), take any finitely many integers \(j\) and the reflected sets \(O_j=\widetilde{\{u>2^j\}}\). They have finite measure and finite a.e. obstacle capacity, since \(2^{-j}\widetilde u\) is admissible. With the same finite penalty parameter \(m\), use \(v_j,F_j,M_j\) from (3)–(5) for these obstacles. The support of \(F_j\) lies in \(O_j\), and, by symmetry of the energy pairing and (4),
\[
 \mathcal E_{\rm per}(\widetilde u,v_j)\ge2^j M_j,\qquad
 0\le\mathcal E_{\rm per}(v_i,v_j)=\iint v_i F_j\le2\min(M_i,M_j).
\]
Set \(S=\sum_j4^j M_j\) and \(V_*=\sum_j2^j v_j\). Splitting the double sum into \(i\le j\) and its transpose, and using \(\sum_{i\le j}2^i\le 2^{j+1}\), gives \(\mathcal E_{\rm per}(V_*)\le8S\). Also \(\mathcal E_{\rm per}(\widetilde u,V_*)\ge S\). Cauchy–Schwarz therefore gives \(S\le8\mathcal E_{\rm per}(\widetilde u)\), with the zero case automatic. Let \(m\to\infty\), divide by two using the free-endpoint comparison, and exhaust the levels. This proves the strong capacitary inequality
\[
 \sum_{j\in\mathbb Z}4^j\,c_I^{\rm ae}(\{u>2^j\})
 \le8\,\mathcal E_I(u).
 \tag{6}
\]
In particular no assertion of norm contraction under truncation of the original \(\mathcal W_I\) function is needed.

If the second condition in (1) holds, compact inner regularity and §1 give \(\mu(U)\le Bc_I^{\rm ae}(U)\) for every relatively open \(U\). The dyadic pointwise estimate \(u_+^2\le 4\sum_j4^j\mathbf1_{\{u>2^j\}}\) and (6) give \(\int u_+^2\,d\mu\le32B\mathcal E_I(u)\). Apply the same estimate to \(-u\), which yields (1); real and imaginary parts give the same bound for complex tests. For necessity test the trace inequality with smooth functions at least one near \(K\) and take the energy infimum. This also explains why endpoint atoms, when present, are tested exactly by the same compact-set criterion.
