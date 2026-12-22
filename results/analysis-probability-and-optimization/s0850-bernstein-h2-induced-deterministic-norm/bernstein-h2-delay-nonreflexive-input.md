# In the delay-isometric \(H_2\) problem, a Hilbert output requires a nonreflexive input

**Theorem.** Let \(\mathcal D\) be a Banach space of deterministic causal signals, \(\mathcal E\) a Hilbert space of such signals, and suppose a common positive delay \(a\) acts on each as an isometry. If convolution by \(b(t)=e^{-t}\mathbf 1_{t\ge0}\) is a nonzero bounded operator, then a uniform estimate
\[
 \|h*w:\mathcal D\to\mathcal E\|\le C\|h\|_{L^2(\mathbb R_+)}
\]
for scalar causal kernels is impossible when \(\mathcal D\) is reflexive. It is enough to require the estimate for finite linear combinations of the delayed \(b\)'s. It is also enough to require it for real stable strictly proper rational kernels when \(\mathcal D\subset L^1_{\rm loc}\) and \(\mathcal E\) embeds continuously into local distributions, as in the [delay-isometric companion, §2](bernstein-h2-delay-isometric-banach-hilbert.md). This strengthens the two-Hilbert obstruction there; its exact positive realization uses a nonreflexive Banach input. It is a same-package refinement of [Bernstein's 1992 \(H_2\) question, §4](https://websites.umich.edu/~dsbaero/library/BernsteinOpenProblems.pdf#page=9), not a restriction asserted in the original question. No exact preceding reflexivity restriction in this formulation was located.

Work first over complex scalars, write \(S\) and \(V\) for the input and output delays, and \(A=T_b\). Convolution gives \(AS=VA\). The \(L^2\) Gram matrix of \(b_j(t)=b(t-ja)\) is \(\frac12e^{-a|j-k|}\), with bounded row sums. Consequently the assumed uniform estimate gives, for every analytic polynomial \(F(z)=\sum_j f_jz^j\),
\[
 \|F(V)A\|\le K\Big(\sum_j|f_j|^2\Big)^{1/2}
 \tag{1}
\]
for some fixed \(K<\infty\). Only this abstract polynomial estimate is needed.

Extend \(V\) to a unitary \(U\) on a larger Hilbert space by the usual isometric direct limit; the original output space is invariant and \(U|_{\mathcal E}=V\). Write \(m\) for normalized Haar measure on the circle and \(\mu_x\) for the spectral measure of \(Ax\) under \(U\), \(x\in\mathcal D\). For every \(\theta\) and \(N\), use \(F=N^{-1/2}\sum_{j=0}^{N-1}e^{-ij\theta}z^j\) in (1). Its squared modulus is the translated Fejér kernel, of Haar integral one. Therefore the convolution of \(\mu_x\) with each Fejér kernel is bounded everywhere by \(K^2\|x\|^2\). Testing against continuous nonnegative functions and passing to the approximate-identity limit proves
\[
 \mu_x=g_x\,dm,\qquad \|g_x\|_\infty\le K^2\|x\|^2 .
 \tag{2}
\]

Choose \(x\) with \(Ax\ne0\) and a Lebesgue point \(e^{i\theta}\) of \(g_x\) where \(g_x(e^{i\theta})>0\). If \(\mathcal D\) is reflexive, the Cesàro averages
\[
 x_N=\frac1N\sum_{j=0}^{N-1}e^{-ij\theta}S^j x
\]
converge in norm to a fixed vector \(x_*\) of \(e^{-i\theta}S\). Indeed a weak cluster vector of the bounded Cesàro averages is fixed, since \((I-e^{-i\theta}S)x_N\to0\). Its difference from \(x\) belongs to the closure of the range of \(I-e^{-i\theta}S\), which is weakly closed, as is seen first for every \(x_N-x\) by telescoping. On that range closure the averages tend strongly to zero by the uniform bound and telescoping on the range; this proves full norm convergence. Intertwining gives \(U A x_*=e^{i\theta}A x_*\), so (2), ruling out atoms, forces \(A x_*=0\).

However \(\mu_{x_N-x_*}\) has density
\[
 g_x(z)\left|\frac1N\sum_{j=0}^{N-1}e^{-ij\theta}z^j\right|^2 .
\]
The multiplier has modulus at least \(1/2\) on the arc \(|\arg z-\theta|\le1/(10N)\). By the chosen Lebesgue point, the essential supremum of \(g_x\) on these arcs is bounded below by a fixed positive number for all large \(N\). Thus (2) forces \(\|x_N-x_*\|\) to be bounded below away from zero. This contradiction proves the theorem.

For real spaces complexify the Banach input with norm \(\|x+iy\|=\sup_\phi\|x\cos\phi-y\sin\phi\|\), and the Hilbert output by its usual complex Hilbert norm. Reflexivity and delay isometries are preserved. A real operator gains at most a factor \(\sqrt2\) with these norms, and splitting a complex kernel into its real and imaginary parts gives a total bound with at most factor two in (1). This has no effect on the obstruction. For the rational-only formulation, approximate each delayed \(b\) by its convolution with Erlang densities concentrating at that delay, as in the companion. The assumed uniform bound makes the operators converge in norm, and Young's inequality locally plus the continuous distribution embedding identifies the limits as the intended delayed convolutions.
