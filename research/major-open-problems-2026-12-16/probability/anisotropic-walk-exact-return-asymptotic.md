# Exact on-diagonal local limit for anisotropic walks with finite half-line means

17 December 2026. Research draft, independently proof-checked.

Research manuscript, 17 December 2026; independent cold review requested. Companion to the exact recurrence theorem (same research package). This answers Questions 8 and 9 in [Csáki and Földes, *Some Open Questions About the Anisotropic Random Walks*, Entropy 26 (2024), 1082, p. 10](https://pmc.ncbi.nlm.nih.gov/articles/PMC11675976/pdf/#page=10), and gives a mechanism for the factor of two in their Question 7.

## 1. Statement and scope

On \(\mathbb Z^2\) let the walk have probability \(p_j\) to each vertical neighbor at height \(j\), and \(1/2-p_j\) to each horizontal neighbor, where \(0<p_j\le1/2\). Assume just the two finite Cesàro limits
\[
 \gamma_\pm=\lim_{r\to\infty}\frac{1}{2r}\sum_{j=1}^r p_{\pm j}^{-1}
 \quad\text{exist and }\max(\gamma_+,\gamma_-)>1 .
 \tag{1}
\]
These means are automatically at least one. Then, with \(X_0=(0,0)\),
\[
 \boxed{\displaystyle
 \mathbb P_0(X_{2n}=0)\ \sim\
 \frac{1}{2\pi p_0\big(\sqrt{\gamma_+-1}+\sqrt{\gamma_--1}\big)n}.}
 \tag{2}
\]
No periodicity, convergence rate, positive uniform lower bound on \(p_j\), lower bound on horizontal probabilities, or extra return hypothesis occurs. For example, one can add to a constant positive horizontal conductance a spike of height \(\sqrt{j}\) at \(j=2^{2^m}\); the Cesàro limit is unchanged while the vertical probabilities are not uniformly positive. Adding \(1/\log(e+|j|)\) instead allows convergence slower than any polynomial. Rows with \(p_j=1/2\) are allowed; one entire half-line can consist of them. The distinct doubly degenerate case \(\gamma_+=\gamma_-=1\), which includes the two-sided comb, is not covered.

When the two means equal \(\gamma>1\), (2) is the coefficient of the periodic case and of the additional-hypothesis “periodic-like” theorem in [Csáki–Földes, *On the local time of anisotropic random walk on \(\mathbb Z^2\)*](https://arxiv.org/abs/2302.10041). Their 2024 overview lists their three conditions separately in Theorem 15, including a polynomial Cesàro error, uniformly positive vertical probabilities, and a separate parity-sensitive summability condition. No implication of those conditions from (1) is used; the first two in general do not follow, as above. The [known half-plane half-comb coefficient \(2/\pi\)](https://arxiv.org/abs/2009.11767) is not claimed new: at \(p_0=1/4\), the two square-root contributions are \(1,0\), versus \(1,1\) for the ordinary square walk, because the half-line capacities add. This accounts for its exact factor two. Targeted recent searches found the periodic-like and half-comb results, not the arbitrary-Cesàro theorem (2).

## 2. Resolvent identities and uniform tail domination

Write \(\pi_j=p_j^{-1}\), \(a_j=(2p_j)^{-1}-1\), and \(\lambda(\theta)=2(1-\cos\theta)\). The walk is reversible with measure \(\pi_j\) and the counting-measure conductance operator has vertical unit edges and horizontal edges of weight \(a_j\). For \(\varepsilon>0\) use the inverse of the finite-height Dirichlet vertical fiber
\[
 M_{H,\varepsilon,\theta}=-\Delta_{[-H,H]}+\lambda(\theta)\operatorname{diag}(a_j)
                                                   +\varepsilon\operatorname{diag}(\pi_j).
\]
Let \(u_{H,j}=(M_{H,\varepsilon,\theta}^{-1}\delta_0)_j\), \(g_H=u_{H,0}\), and \(v_{H,j}=u_{H,j}/g_H\), all extended by zero after height \(H\). The inverse is nonnegative by the finite interval maximum principle. \(v_H\) is the energy minimizer with \(v_{H,0}=1\), with minimum \(1/g_H\). Moreover \(u_H\) is nondecreasing in \(H\) at each coordinate: compare the two columns on the smaller interval, whose new boundary data are nonnegative. Write \(u_j,g,v_j\) for the limits \(u_{H,j},g_H,u_j/g\), respectively. The exact derivative identity in a finite fiber is
\[
 -\partial_\varepsilon g_H=\sum_j\pi_j u_{H,j}^2
                          =g_H^2\sum_j\pi_j v_{H,j}^2=J_H(\varepsilon,\theta).
 \tag{3}
\]
So \(J_H\uparrow J=g^2\sum_j\pi_j v_j^2\) by monotone convergence.

Put \(h=\sqrt\varepsilon\), \(0<h\le1\). From (1), \(\sum_{|j|\le r}\pi_j\le C(r+1)\), and \(\sum_{|j|\le r}a_j\ge c r\) for all sufficiently large \(r\). The elementary capacity lower bound from the recurrence theorem (or the following two-line argument) yields
\[
 g_H\le \frac{C}{\sqrt{\lambda+\varepsilon}}.
 \tag{4}
\]
Indeed, choose \(r\asymp(\lambda+\varepsilon)^{-1/2}\), large enough that \(r\sum_{|j|\le r}(\lambda a_j+\varepsilon\pi_j)\ge1\) (include a fixed finite minimum radius, harmless since \(\lambda+\varepsilon\le5\)). If a trial function's gradient energy is below \(1/(4r)\), all its values within distance \(r\) of zero are within \(1/2\) of the central value one by Cauchy–Schwarz. Its potential energy is at least \(1/(4r)\); otherwise the gradient already costs this much. This applies to every height by extending trial functions by zero.

The normalized minimizing \(v_H\) satisfies the homogeneous fiber equation off zero. Since the potential is at least \(2\varepsilon\), comparison on each half-interval with \(\exp(-\kappa|j|)\), \(\cosh\kappa=1+\varepsilon\), gives
\[
 0\le v_{H,j}\le \exp(-c h|j|).
 \tag{5}
\]
In detail, the comparator solves \((-\Delta+2\varepsilon)w=0\) there, hence is a supersolution for the actual potential; it is one at zero and nonnegative at the Dirichlet boundary. The constants in (4)–(5) need not be universal over profiles but are uniform in \(H,h,\theta\).

A shell \(k\le h|j|<k+1\) has total \(\pi_j\) at most \(C(k+1)/h\). Thus \(\sum_j\pi_j v_{H,j}^2\le C/h\), and the same weighted rescaled sum on \(h|j|>L\) tends to zero uniformly as \(L\to\infty\). In particular
\[
 J_H\le \frac{C}{h(\lambda+h^2)},\qquad
 h^3 J(h^2,h\xi)\mathbf1_{\{|\xi|\le\pi/h\}}\le\frac{C'}{1+\xi^2}.
 \tag{6}
\]
The last inequality uses \(\lambda(\theta)\ge c'\theta^2\) on \([-\pi,\pi]\).

To connect to discrete time set \(\mathcal G(s)=\sum_{n\ge0}e^{-sn}\mathbb P_0(X_n=0)\) and \(\varepsilon=e^s-1\). If \(P_H\) is the killed transition matrix on the horizontal strip, then
\[
 \operatorname{diag}(\pi)(I-e^{-s}P_H)
 =e^{-s}(L_H+\varepsilon\operatorname{diag}(\pi)),
\]
where \(L_H\) is the conductance operator killed in the same way, retaining the two exterior-boundary Dirichlet edge energies. Partial Fourier transform as in the recurrence proof (the strip fiber is a bounded positive matrix uniformly in \(\theta\) at fixed \(H,\varepsilon\)) gives
\[
 \mathcal G_H(s)=\pi_0 e^sR_H(\varepsilon),\qquad
 R_H(\varepsilon)=\frac1{2\pi}\int_{-\pi}^{\pi}g_H(\varepsilon,\theta)d\theta .
\]
The killed path series and their negative \(s\)-derivatives increase termwise to the full series and derivatives for every fixed \(s>0\) (each finite path stays inside some height, and the differentiated series is absolutely convergent). Thus take limits in the finite-height differentiation formula, using (3) and monotone convergence for its two terms:
\[
 -\mathcal G'(s)=\pi_0\left[
 e^{2s}\frac1{2\pi}\int_{-\pi}^\pi J(\varepsilon,\theta)d\theta-e^sR(\varepsilon)\right],
 \quad R(\varepsilon)=\tfrac1{2\pi}\int g(\varepsilon,\theta)d\theta .
 \tag{7}
\]
There is no differentiation of an unbounded-coefficient infinite-fiber expression. From (4) \(R(\varepsilon)=O(1+\log(1/\varepsilon))\) as \(\varepsilon\downarrow0\).

## 3. The fixed rescaled fiber and its derivative

Fix \(\xi\in\mathbb R\), and let \(\varepsilon=h^2,\theta=h\xi\). Write
\[
 a_\pm=\gamma_\pm-1,\quad b_\pm=2\gamma_\pm,\quad
 V_\pm=a_\pm\xi^2+b_\pm .
\]
On the positive or negative half-line, the measures \(h\sum_j a_j\delta_{hj}\) and \(h\sum_j\pi_j\delta_{hj}\) converge weakly on compactly supported continuous tests to \(a_\pm\,dx,b_\pm\,dx\), respectively. This follows from (1) by taking differences of the partial sums on each compact interval with endpoints on one side of zero, then approximating continuous tests by steps using the locally bounded masses. The atom at zero tends to zero. Thus the scaled potential measure
\[
 d\mu_h=h\sum_j[(\lambda(h\xi)/h^2)a_j+\pi_j]\delta_{hj}
\]
converges to \(V(x)\,dx\), \(V(x)=V_\pm\) on the two open halves.

For fixed \(h,\xi\), the infinite \(v\) realizes the compact-test capacity \(1/g\). To see this, the finite normalized minimizers converge pointwise to \(v\); componentwise Fatou bounds its energy above by the limit of minima. Conversely (5) and the at-most-linear cumulative potential imply finite energy and allow truncating to compact support with arbitrarily small energy error (including the two new jumps at the cut). So its energy equals the infimum over compact tests. Let \(v_h(x)\) be the piecewise linear interpolation on the grid \(h\mathbb Z\). Its energy divided by \(h\) is exactly
\[
 \int_\mathbb R |v_h'(x)|^2\,dx+\int_\mathbb R |v_h(x)|^2\,d\mu_h(x).
 \tag{8}
\]
The minima converge to the minimum of \(\int (|v'|^2+V(x)|v|^2)dx\) with \(v(0)=1\). For the upper bound sample a compact smooth admissible function on \(h\mathbb Z\), using its derivative Riemann sum and the potential measure convergence. Such test functions approximate the continuum minimizer in energy; one may smooth and truncate and correct the value at zero by subtracting the vanishing scalar times a fixed compact bump, using continuity of one-dimensional \(H^1\) point evaluation. For the lower bound the upper comparison bounds \(\int|v_h'|^2\), giving local \(1/2\)-Hölder equicontinuity by Cauchy–Schwarz, and \(v_h(0)=1\). A subsequence is uniformly convergent on compact sets, with weak gradient lower semicontinuity. On fixed compacts use nonnegative continuous cutoffs to pass the potential term by local uniform convergence and weak measure convergence. Exhausting the compacts gives the continuum lower bound. The minimizer is unique and equals \(e^{-\sqrt{V_\pm}|x|}\) on the two halves: complete the square with derivative \(\pm\sqrt{V_\pm}\) and the shared value one at zero. The minimum is \(\sqrt{V_+}+\sqrt{V_-}\). Hence the whole sequence has this local uniform limit, and \(h g(h^2,h\xi)\to(\sqrt{V_+}+\sqrt{V_-})^{-1}\).

Also
\[
 h\sum_j\pi_j v_j^2\ \longrightarrow\
 \frac12\left(\frac{b_+}{\sqrt{V_+}}+\frac{b_-}{\sqrt{V_-}}\right).
\]
On compacts use the same uniform and measure convergence; outside use the uniform exponential shell bound following (5). Thus the limit of \(h^3J(h^2,h\xi)\) is the last display times \((\sqrt{V_+}+\sqrt{V_-})^{-2}\). If \(U(\xi)=(\sqrt{V_+}+\sqrt{V_-})^{-1}\), this expression is exactly \((\xi U(\xi))'/2\). Dominated convergence in (6) therefore gives
\[
 \lim_{\varepsilon\downarrow0}\frac{\varepsilon}{2\pi}
             \int_{-\pi}^\pi J(\varepsilon,\theta)\,d\theta
 =\frac{1}{4\pi}[\xi U(\xi)]_{-\infty}^{+\infty}
 =\frac{1}{2\pi(\sqrt{a_+}+\sqrt{a_-})}.
 \tag{9}
\]
The calculation is valid with one \(a_\pm=0\); the strict positive sum is the only requirement at infinity.

## 4. From the derivative to the local discrete probability

Let \(K=\pi_0/[2\pi(\sqrt{a_+}+\sqrt{a_-})]\). Equations (7)–(9) and \(s/\varepsilon\to1\) give \(s(-\mathcal G'(s))\to K\). The walk is bipartite, so writing \(q_n=\mathbb P_0(X_{2n}=0)\) and \(t=2s\) gives \(t\sum_{n\ge1}nq_n e^{-tn}\to K\).

For completeness this implies \(N^{-1}\sum_{n\le N}n q_n\to K\) by a short positive-measure Tauberian argument. Let \(\nu_N=N^{-1}\sum_{n\ge1}n q_n\delta_{n/N}\), tilt by \(e^{-x}\), and push forward by \(z=e^{-x}\) onto \([0,1]\). The \(k\)-th moment of the resulting finite measure tends to \(K/(k+1)\) for every integer \(k\ge0\), by the Laplace limit at \(t=(k+1)/N\). Polynomial density and bounded total mass give weak convergence to the measure \(K\,dz\). Pulling back on \(0\le x\le1\) and removing the tilt gives \(\nu_N([0,1])\to K\), since the limiting measure charges neither endpoint. This is the desired Cesàro statement.

Reversibility implies \(q_n=\|P^n\delta_0\|_{\ell^2(\pi)}^2/\pi_0\) is nonincreasing since \(P\) is a self-adjoint contraction. Comparing the just-proved weighted sums on the intervals \([(1-\delta)N,N]\) and \([N,(1+\delta)N]\) against \(q_N\) times the sum of the integers in each interval yields
\[
 \frac{K}{1+\delta/2}\le\liminf_N N q_N
 \le\limsup_N N q_N\le\frac{K}{1-\delta/2}.
\]
Let \(\delta\downarrow0\), obtaining (2). In particular the proof does not infer the local coefficient simply from an un-differentiated logarithmic Green asymptotic.