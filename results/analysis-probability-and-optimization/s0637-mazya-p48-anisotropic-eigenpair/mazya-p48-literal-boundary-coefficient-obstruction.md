# A smooth-interior obstruction to the literal hypotheses of Maz'ya Problem 48

December 18, 2026. Independent companion to the positive smooth up-to-boundary anisotropic theorem.

[Maz'ya (2018), Problem 48, §6.2](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=26) assumes \(Q(x,\xi)>0\) for \(x\in\Omega\), \(\xi\ne0\), and positive homogeneity of degree \(p\), without stating an upper bound or a boundary extension for \(Q\). Under those literal hypotheses there need not be a positive eigenvalue, even with \(p=2\) and \(Q\) smooth on all of its specified domain.

Take \(\Omega=B_1\subset\mathbb R^n\), \(n\ge2\), and
\[
 Q(x,\xi)=\frac{|\xi|^2}{1-|x|^2}.
\]
In fact there is no locally bounded weak solution of the interior equation for **any** \(\lambda>0\), even before imposing the singular boundary condition. To see this, write \(v=-u\), so
\[
 \Delta v=\frac{|Dv|^2}{1-|x|^2}+\lambda.
\]
On each compact subset the coefficient is smooth and bounded. Standard local regularity for these scalar natural-growth equations makes a locally bounded weak solution \(C^{1,\alpha}_{\rm loc}\), then \(C^2_{\rm loc}\) by the Poisson equation; alternatively the following spherical identities hold directly using radial weak tests. Let \(b(r)\) be the normalized spherical average of \(v(r\omega)\), and let \(f(r)=r^{n-1}b'(r)\), with \(f(0)=0\). Averaging the equation, using the radial component of the gradient and Jensen's inequality, gives for \(0<r<1\)
\[
 f'(r)\ \ge\ \frac{r^{1-n}}{1-r^2}\,f(r)^2+\lambda r^{n-1}.
\]
In particular \(f(r)>0\). Fix \(0<r_0<1\). Then
\[
 \frac{1}{f(r)}\le \frac{1}{f(r_0)}-\int_{r_0}^r \frac{s^{1-n}}{1-s^2}\,ds .
\]
The integral diverges at radius 1, contradicting positivity of the left side before that radius.

This shows why the displayed hypotheses need some boundary control; it does not refute the natural uniformly bounded, uniformly positive smooth-up-to-boundary version. The [all-exponent companion](PROOF.md) establishes existence and uniqueness under that natural strengthened hypothesis for every \(p>1\), with genuinely anisotropic \(H\).
