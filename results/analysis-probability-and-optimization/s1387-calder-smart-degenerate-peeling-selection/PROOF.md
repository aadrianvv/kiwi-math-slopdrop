# Degenerate convex peeling: nonuniqueness and a canonical shape selection

Calder and Smart, *The limit shape of convex hull peeling*, Duke Math. J. **169** (2020), 2079–2124, [2018 preprint Problem 1.6](https://arxiv.org/pdf/1805.08278#page=4), ask for uniqueness when the sampling density may vanish. For the viscosity equation actually defined in their §3, uniqueness among continuous solutions is false, even for smooth nonnegative solutions and a smooth nonzero probability density. However, positive approximation always selects a greatest continuous solution. If the set of its levels meeting zero density has Lebesgue measure zero, the random process selects that solution. This includes every continuous radially symmetric nonnegative density in a ball, with no restriction on the zero set. The separate comparison expectation in Remark 3.3 for a quasiconcave supersolution is not refuted, and no unrestricted quasiconcave uniqueness is claimed.

Let \(U\subset\mathbb R^d\), \(d\ge2\), be bounded open convex, \(f\in C(\overline U)\) nonnegative, and \(F\) be the clipped elliptic operator of [Calder–Smart Lemma 3.1](https://arxiv.org/pdf/1805.08278#page=21):
\[
 F(p,A)=
 \begin{cases}
 |p|^2\det(-A|_{p^\perp}) & p\ne0,\ A|_{p^\perp}\le0,\\
 0 & \text{otherwise}.
 \end{cases}
\]
The problem is \(F(Du,D^2u)=f^2\) in \(U\), \(u=0\) on \(\partial U\). As usual subsolution tests from above give \(F\le f^2\). Write \(\alpha_d\) for the universal constant in their Theorem 1.2.

**Theorem.** There is a greatest continuous subsolution \(u_*\) with boundary values at most zero. It solves the equation, is nonnegative, is quasiconcave, and is the uniform decreasing limit of the Dirichlet solutions for \(f+1/j\). Set
\[
             \mathcal Z=\{u_*(x): x\in\overline U,\ f(x)=0\}.
\]
If \(\mathcal Z\) has Lebesgue measure zero, then for Poisson input \(X_n\) of intensity \(n f\) the rescaled convex height satisfies \(n^{-2/(d+1)}h_{X_n}\to\alpha_d u_*\) uniformly almost surely. The same holds for \(n\) independent samples when \(\int_U f=1\). On a ball of radius \(R\), for \(f(x)=q(|x|)\), the null-level hypothesis always holds and
\[
                      u_*(x)=\int_{|x|}^R q(r)^{2/(d+1)} r^{(d-1)/(d+1)}\,dr.
\]

## 1. Smooth nonuniqueness for a nonzero density

Take \(U=B^d\) and \(0<r_0<1\). Choose smooth radial \(\psi(r)\) identically zero for \(r\le r_0\) and positive for \(r>r_0\), flat at \(r_0\) (e.g. a constant times \(e^{-1/(r-r_0)^2}\) there). Define
\[
 u_0(x)=\int_{|x|}^1\psi(r)^2\,dr,\qquad
 f(x)=\psi(|x|)^{d+1}|x|^{(1-d)/2}\quad(|x|>r_0),
 \qquad f=0\quad(|x|\le r_0).
\]
Choose the constant in \(\psi\) so \(\int_U f=1\). Both functions are smooth on the closed ball, and \(u_0\) is nonnegative, zero on the boundary and constant with a positive value on the central ball. On \(|x|>r_0\), the radial derivative is \(-\psi^2\) and tangential Hessian eigenvalues are \(-\psi^2/|x|\), so \(F(Du_0,D^2u_0)=f^2\). On the central ball it is zero.

Set \(\chi(x)=e^{-1/(r_0^2-|x|^2)}\) for \(|x|<r_0\) and zero otherwise. For any sufficiently small \(\epsilon>0\), \(u_\epsilon=u_0-\epsilon\chi\) is smooth and nonnegative. It has strictly positive radial derivative for \(0<|x|<r_0\), so the restriction of its Hessian to the gradient perpendicular space there is strictly positive and the **clipped** \(F\) is again zero. At the center and at \(r=r_0\), the gradient vanishes and \(F=0\). Outside it is unchanged. Therefore these are distinct classical, hence viscosity, solutions to the exact §3 equation. Only the baseline is quasiconcave: the other solutions have annular strict superlevels. This is not a counterexample to a class chosen to be quasiconcave, nor to the different *unclipped* cofactor equation on nonquasiconcave functions.

## 2. Greatest solution and restarting on a level set

For \(f_j=f+1/j\) use the positive-density comparison, existence, quasiconcavity and uniform Hölder estimate of [Calder–Smart §3.1](https://arxiv.org/pdf/1805.08278#page=22). The solutions \(u_j\) decrease and stay nonnegative by comparison. The Hölder estimate is uniform since it depends only on the diameter and an upper bound on \(f_j\), and gives uniform convergence on \(\overline U\). Viscosity stability and quasiconcavity under uniform limits give a solution \(u_*\) as stated. Every continuous subsolution of the target problem with boundary at most zero is a subsolution of each positive-\(f_j\) problem. Comparison to \(u_j\) and then passage to the limit proves greatestness.

For any \(a>0\) below the maximum, \(V_a=\{u_*>a\}\) is nonempty bounded open convex with closure inside \(U\), and \(u_*=a\) on its boundary. The restriction \(u_*-a\) is the corresponding greatest solution there. Indeed any continuous subsolution \(v\) with boundary at most zero on \(V_a\) can be pasted by taking \(\max(u_*,a+v)\) inside \(V_a\), \(u_*\) outside. The result is a continuous subsolution by max stability in the interior, and at a gluing-boundary contact an upper test also touches \(u_*\) from above. Greatestness on \(U\) then gives \(v\le u_*-a\). In the peeling argument it suffices to use the weaker fact that \(u_*-a\) is a subsolution on \(V_a\) with zero boundary value.

## 3. Iteration of good level bands

Use the height convention in Calder–Smart (1.1): \(K_1(X)=[X]\), \(K_{i+1}(X)=[X\cap\operatorname{int}K_i(X)]\), and \(h_X=\sum_{i\ge1}\mathbf1_{\operatorname{int}K_i(X)}\). These hulls and heights are monotone under sample inclusion by induction.

For the upper bound couple \(X_n\) to \(X_n\) plus an independent Poisson process of intensity \(n/j\) on \(U\). Calder–Smart's positive-density estimate (1.2) is summable in \(n\) at each fixed tolerance, so for every fixed \(j\) the augmented heights converge uniformly almost surely to \(\alpha_d u_j\) after rescaling. Countably many \(j\) and monotonicity give the desired uniform upper bound by \(u_*\).

For the lower bound fix a closed interval \([a,b]\subset(0,\max u_*)\) disjoint from \(\mathcal Z\). All zeros of \(f\) in the closure of \(V_a\) lie in \(V_b\), and are compact there. Choose a smooth nonnegative \(\phi\) of compact support in \(V_b\), positive on these zeros; if there are no zeros, take \(\phi=0\). The restriction of \(X_n\) to \(V_a\), augmented by an independent Poisson process of intensity \(n\phi\), now has positive continuous density \(f+\phi\) throughout \(\overline V_a\). Its positive Dirichlet solution \(w\) satisfies \(w\ge u_*-a\) by comparison in \(V_a\). In particular \(w\ge b-a\) on \(\overline V_b\).

By the original positive-density shape theorem on \(V_a\), almost surely all augmented peels up to index
\(\lfloor n^{2/(d+1)}(\alpha_d(b-a)-\eta)\rfloor\) (for any fixed small \(\eta>0\)) contain \(\overline V_b\) in their interiors for all large \(n\). All added points are in these interiors and are never vertices of these peels. The augmented and unaugmented peels in \(V_a\) are therefore exactly equal through this index: at the first hull, and then inductively at each next hull, all extreme points of the augmented hull are original remaining points. After these peels the remaining original sample includes \(X_n\cap V_b\).

Take finitely many disjoint closed intervals \([a_j,b_j]\subset(0,t)\setminus\mathcal Z\) in increasing order for any \(0<t<\max u_*\). Since \(a_{j+1}>b_j\), after the \(j\)-th band the remaining points include the next restricted sample \(X_n\cap V_{a_{j+1}}\). Induction, using monotonicity and the restart identity for peeling the remaining set, therefore gives
\[
 \liminf_{n\to\infty}\ \inf_{\{u_*\ge t\}} n^{-2/(d+1)}h_{X_n}
                        \ \ge\ \alpha_d\sum_j (b_j-a_j)
\]
almost surely, letting the fixed tolerance per band decrease. Because \(\mathcal Z\) is compact and null, finitely many such intervals can capture arbitrarily close to all of the length \(t\). Countably many choices for rational \(t\) and tolerances make these inequalities simultaneous. A finite mesh of \(t\)-values, using the lower bound 0 below the lowest mesh level, upgrades the statement to a uniform lower bound by \(\alpha_d u_*\); the uniform upper bound was already proved.

The argument applies almost surely to integer Poisson intensities under the usual nested coupling (the estimates at all individual stages are summable). To transfer to the independent sample model, realize the intensity-\(n f\) process using independent rate-one arrival times and independent spatial marks with density \(f\); then the \(n\)-th arrival time divided by \(n\) tends to one almost surely. The uniform Poisson result extends between consecutive integer intensities by monotonicity, giving the independent-sample statement.

## 4. Every continuous radial density qualifies

For positive radial \(q\), rotational invariance and uniqueness, or direct computation, give
\[
                       u(r)=\int_r^R q(s)^{2/(d+1)}s^{(d-1)/(d+1)}\,ds.
\]
For smooth positive \(q\) the radial formula is classical away from zero: the factor in the cofactor operator is \(|u'|^{d+1}r^{1-d}\). At the origin, \(u(0)-u(r)\sim c r^{2d/(d+1)}\) with exponent strictly between one and two, so all smooth upper tests have gradient zero, and there is no smooth lower test. This verifies viscosity there. Uniform approximation of a continuous positive radial \(q\) by smooth positive ones and stability give the formula in that case, and \(q+1/j\downarrow q\) gives the displayed \(u_*\) for general radial \(q\). The resulting radial profile is Lipschitz and absolutely continuous, with derivative zero on the set \(\{r:q(r)=0\}\). By the one-dimensional area formula, the image of that derivative-zero set is null. Hence \(\mathcal Z\) is null regardless of how many dry shells there are, and §3 applies in full. No value of the universal \(\alpha_d\) is obtained.
