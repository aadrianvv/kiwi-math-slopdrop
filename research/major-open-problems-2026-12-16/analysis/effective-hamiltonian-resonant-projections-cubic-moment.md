# Resonant projections and the cubic moment of a periodic potential

Research draft, 17 December 2026. Independent proof check passed; external review and priority confirmation pending.

On a flat Euclidean torus \(\mathbb T_\Gamma=\mathbb R^d/\Gamma\), let \(\alpha_V\) be the effective Hamiltonian for \(H(p,x)=|p|^2/2+V(x)\), with \(V\) real and \(\Gamma\)-periodic. All Haar measures below have mass one. A rational frequency subspace \(E\) is spanned over \(\mathbb R\) by elements of \(\Gamma^*=\{k:k\cdot\Gamma\subset\mathbb Z\}\). Write \(P_E V\) for the average over the connected subtorus tangent to \(E^\perp\), as a function on the quotient \(\mathbb T_E=E/\pi_E\Gamma\) with its induced Euclidean metric. Its dual is \(\Gamma^*\cap E\). For \(E=0\) interpret its effective Hamiltonian as the scalar mean.

**Theorem.** For \(V\in C(\mathbb T_\Gamma)\), \(\alpha_V\) determines every projected effective Hamiltonian \(\alpha^E_{P_E V}\), every one-dimensional averaged potential's value distribution, and \(\int V^2\). For \(V\in C^\infty(\mathbb T_\Gamma)\), it also determines \(\int V^3\). The last statement applies to all dimensions and frequencies, not only to separated or finitely supported potentials.

## 1. The fast drift projection

We use the cell characterization
\[
 \alpha_V(p)=\inf_{\phi\in C^1(\mathbb T_\Gamma)}
       \max_x \big(\tfrac12|p+D\phi(x)|^2+V(x)\big).
 \tag{1}
\]
In particular \(\alpha_V\) changes by no more than \(\|V-\widetilde V\|_\infty\) under a change in potential. Also any \(\phi\in C^1\) gives
\[
 \min_x H(p+D\phi,x)\leq\alpha_V(p)\leq \max_x H(p+D\phi,x).
 \tag{2}
\]
Indeed, the periodic viscosity corrector tested at a maximum and a minimum of the corrector minus \(\phi\) gives the two bounds. For (1), the opposite inequality to the upper bound in (2) follows by mollifying a Lipschitz periodic corrector: its subsolution inequality holds almost everywhere, and convolution with Jensen's inequality gives a smooth subsolution up to the modulus of continuity of \(V\).

For a proper rational \(E\), choose \(\xi\in E^\perp\) with \(\xi\cdot k\ne0\) for every \(k\in\Gamma^*\setminus E\). The excluded sets are countably many proper hyperplanes in \(E^\perp\). For each \(q\in E\) we claim
\[
 \lim_{R\to+\infty}\big(\alpha_V(R\xi+q)-R^2|\xi|^2/2\big)
     =\alpha^E_{P_E V}(q).
 \tag{3}
\]
Fiber averaging in (1) gives the lower bound for each \(R\): the average of \(D\phi\) is \(D(P_E\phi)\in E\), so by Jensen the fiber average of the kinetic term is at least \(R^2|\xi|^2/2+\tfrac12|q+D(P_E\phi)|^2\). For the upper bound first take a trigonometric polynomial \(V\). There is a trigonometric polynomial \(\chi\) with \(\xi\cdot D\chi=-(V-P_E V)\), since every Fourier denominator outside \(E\) is nonzero. Lift a fixed near-minimizer \(\psi\) in the right-hand version of (1) and test with \(\psi+\chi/R\). The \(R\)-linear terms against \(q+D\psi\) vanish; those against \(D\chi/R\) cancel \(V-P_E V\). The remaining error from \(\chi\) is bounded uniformly in \(x\) by \(O(R^{-1})\) with the test fixed. Take the infimum limit over the near-minimizers and extend by uniform approximation of \(V\), using the Lipschitz bound for both full and projected effective Hamiltonians. The case \(E=\mathbb R^d\) is tautological.

For a rational line \(\ell=\mathbb R k\) choose \(k\in\Gamma^*\) primitive and write \(s=k\cdot x\bmod 1\), \(\widehat k=k/|k|\), and \(U(s)=P_\ell V\). If \(c>\max U\), then the exact slow momentum with effective energy \(c\) on the increasing high-energy branch is
\[
 \beta(c)=\int_0^1 \sqrt{2(c-U(s))}\,ds .
 \tag{4}
\]
A periodic \(C^1\) corrector with \(\beta+|k|\psi'(s)=\sqrt{2(c-U(s))}\) proves the formula, and \(\beta(c)\) is strictly increasing and unbounded. Expansion of \(\beta(c)/\sqrt{2c}\) at \(c=\infty\) recovers all power moments of \(U\): the binomial coefficient of each power of \(U/c\) is nonzero. Compact support makes the moment sequence determinate. The mean \(b=\int V\) already follows from \(E=0\) in (3). Parseval and the partition of \(\Gamma^*\setminus\{0\}\) into unoriented primitive lines give the absolutely convergent nonnegative sum
\[
 \int (V-b)^2=\sum_{\ell}\int (P_\ell V-b)^2 .
 \tag{5}
\]
Thus no Fourier decay assumption is needed for the variance.

A separate corollary is complete distribution recovery in the class of continuous potentials whose nonzero frequencies lie in a collection of linearly independent rational lines. The nonconstant lines are identified by their positive projected variance. On these finitely many lines \(V-b=\sum_i(P_{\ell_i}V-b)\) by uniqueness of Fourier series. The parameters \(s_i=k_i\cdot x\bmod1\) are jointly independent uniform coordinates under Haar, as their full-rank torus homomorphism is surjective. The laws in (4) and convolution therefore determine the law of the sum. In fact, if an arbitrary continuous \(\widetilde V\) has the same \(\alpha\) as a potential of this class, (5) line by line confines \(\widetilde V\) to those same lines, so the conclusion still applies.

## 2. A two-speed coefficient on a two-dimensional torus

Work in dimension two for the moment. Subtract the known mean from \(V\), which simply subtracts the same constant from \(\alpha_V\), and keep the notation \(V\). Fix a rational line \(\ell=\mathbb R k\) with \(k\) primitive and a unit fast vector \(\xi\perp k\). Its flow on the quotient fibers is periodic with some fixed period \(T>0\). Put \(U=P_\ell V\) and \(B(s)=\sqrt{2(c-U(s))}\) at fixed \(c>\max U\). Choose the high-energy momentum \(\beta=\int B\) from (4) and \(\psi(s)\) as in that equation.

Every smooth function \(f\) with \(P_\ell f=0\) is \(\xi\cdot Dh\) for a smooth \(h\) with \(P_\ell h=0\). Explicitly one may take \(h(x)=T^{-1}\int_0^T t f(x+t\xi)\,dt\), by differentiation and integration by parts along the period. Let
\[
 \begin{aligned}
 \xi\cdot Dh_1&=-(V-U),\\
 \xi\cdot Dh_2&=-B\,\widehat k\cdot Dh_1,\\
 W(s)&=\tfrac12 P_\ell |Dh_1|^2,\qquad
 J(c)=\frac{\int_0^1 W/B}{\int_0^1 1/B},\\
 B|k|\psi_2'(s)&=J(c)-W(s),\\
 \xi\cdot Dh_3&=-B\,\widehat k\cdot Dh_2-\tfrac12|Dh_1|^2+W(s).
 \end{aligned}
 \tag{6}
\]
All \(h_i\) are chosen with zero fast average. The right sides of their equations average to zero: in particular \(P_\ell Dh_i=D P_\ell h_i=0\) and \(B\) is constant on each fiber. The definition of \(J(c)\) guarantees periodicity of \(\psi_2\).

Use the smooth test function
\[
 \phi_R=\psi+R^{-1}h_1+R^{-2}(\psi_2+h_2)+R^{-3}h_3
\]
at \(p=R\xi+\beta\widehat k\). The constant-order term in the cell operator after \(R^2/2\) is \(B^2/2+V+\xi\cdot Dh_1=c\). The order \(R^{-1}\) term is \(B\widehat k\cdot Dh_1+\xi\cdot Dh_2=0\). The order \(R^{-2}\) term is \(B\widehat k\cdot D(\psi_2+h_2)+\tfrac12|Dh_1|^2+\xi\cdot Dh_3=J(c)\). All remaining products of fixed bounded derivatives are \(O_{V,\ell,c}(R^{-3})\) uniformly on the torus. Applying both sides of (2),
\[
 \alpha_V(R\xi+\beta\widehat k)
  =R^2/2+c+R^{-2}J(c)+O_{V,\ell,c}(R^{-3}).
 \tag{7}
\]
The law of \(U\), hence \(\beta(c)\), is already known. Equation (7) therefore determines \(J(c)\) at every fixed admissible \(c\). By the uniform expansion of \((1-U/c)^{-1/2}\) for large \(c\), and \(\int U=0\),
\[
 J(c)=\int_0^1 W+\frac{1}{2c}\int_0^1 U W+O_{V,\ell}(c^{-2}).
 \tag{8}
\]
Consequently \(\alpha_V\) determines the scalar \(I_\ell=\int_0^1 U W\). The limits are iterated: first \(R\to\infty\) at each fixed \(\ell,c\), then \(c\to\infty\). Nothing here requires a uniform expansion simultaneously in infinitely many directions.

## 3. Triangle cancellation and all dimensions

Write \(V(x)=\sum_{n\in\Gamma^*}v_ne^{2\pi i n\cdot x}\), now with \(v_0=0\). In the non-\(\ell\) frequencies the coefficient of \(Dh_1\) at \(l\) is \(-l v_l/(\xi\cdot l)\). Using the bilinear dot product for Fourier multiplication and reality of \(Dh_1\), (6) gives
\[
 I_\ell=-\frac12\!
 \sum_{\substack{n+l+m=0\\
           0\ne n\in\ell,\ l,m\notin \ell}}
    \frac{|n|^2(l\cdot m)}{\det(n,l)^2}v_nv_lv_m .
 \tag{9}
\]
Indeed \(\xi\cdot m=-\xi\cdot l\) and \(\det(n,l)^2=|n|^2(\xi\cdot l)^2\). The Fourier sum is absolute, even when also summed over lines: a nonzero determinant of two dual lattice elements has absolute value at least the area of a dual lattice fundamental parallelogram, and the numerator grows at most polynomially while \(v_n\) decays rapidly.

For \(n+l+m=0\) noncollinear, the three cyclic determinants agree and
\[
 -\big(|n|^2(l\cdot m)+|l|^2(m\cdot n)+|m|^2(n\cdot l)\big)
       =2\det(n,l)^2.
 \tag{10}
\]
For example, substituting \(n=-l-m\) makes the expression before the outer minus \(2(l\cdot m)^2-2|l|^2|m|^2\). Thus in the sum of (9) over all unoriented lines, each orbit of ordered noncollinear triples under cyclic permutation contributes \(v_n v_l v_m\), whereas the same orbit contributes \(3v_n v_l v_m\) to the cubic integral. Such an orbit has exactly three elements. Collinear triples are partitioned by their unique line, with no zero frequencies. We have proved in dimension two that
\[
 \int_{\mathbb T_\Gamma}V^3
   =\sum_{\ell}\int_{\mathbb T_\ell}(P_\ell V)^3
       +3\sum_{\ell}I_\ell .
 \tag{11}
\]

For general \(d\), first retain the centered potential. The collinear part of \(\int V^3\) is the same line sum. Each noncollinear triple \(n+l+m=0\) spans a unique rational plane \(E\). From (3) we know \(\alpha^E_{P_E V}\), and dimension two gives its cubic integral. Subtract from that integral the sum of the collinear cubics for just the lines in \(E\). The result is *exactly* the subseries of triples spanning \(E\), not all triples lying in \(E\). These subseries can be summed over rational planes without overcount, since the full ordered Fourier triple sum is absolute. This proves recovery of the centered cubic, and (3) and (5) then recover the raw cubic as well. In dimension one formula (4) alone suffices.

## Scope and primary comparison

- Songting Luo, Hung V. Tran and Yifeng Yu, [Some inverse problems in periodic homogenization of Hamilton–Jacobi equations](https://doi.org/10.1007/s00205-016-0993-z), Arch. Ration. Mech. Anal. (2016); [primary preprint](https://arxiv.org/pdf/1505.05943#page=3). Theorem 1.2(2) and Remark 1.1 already give the mean limit, and Theorem 1.2(3) gives \(L^2\) recovery subject to the very fast Fourier decay in (1.8), with a possible Carleman relaxation noted. Theorem 1.3 gives one-dimensional law recovery, for much more general kinetic Hamiltonians. Remark 1.1 proposes recovery of the value distribution under suitable assumptions in higher dimensions.
- Hung V. Tran and Yifeng Yu, [A rigidity result for effective Hamiltonians with 3-mode periodic potentials](https://doi.org/10.1016/j.aim.2018.06.017), Adv. Math. 334 (2018), 300–321; [primary text](https://arxiv.org/pdf/1707.01804#page=5). Their three-mode rigidity has stronger conclusions on its own domain. Their Proposition 2.1 develops rigorous *nonresonant* high-momentum expansions through cubic and quartic Fourier interactions for the finite-mode ansatz; this is a direct predecessor to the expansion method. Here the slow cell is kept nonlinear on an exact resonance, which makes the scalar coefficient (8) recoverable and permits the universal geometric cancellation (10). In contrast to nonresonant Fourier expansions, the rank-two fast cohomological equations in (6) have no small divisors.
- Neither unrestricted equality of the value distribution nor higher moments follow from (11). For merely continuous \(V\) the projection, rank-one law, and \(L^2\) statements above apply, but the proof of the cubic uses smoothness.