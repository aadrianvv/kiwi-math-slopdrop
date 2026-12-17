# Sharp logarithmic loss at the finite Kadec endpoint, and a multivariate obstruction

Research draft, 17 December 2026. The proof passed an independent adversarial audit. Literature priority is provisional, especially the multivariate directional obstruction. Lebesgue and grid measures are normalized to probability throughout.

**Theorem 1 (critical finite matrices).** Let \(N=2m+1\ge3\), \(\lambda_k=k-\tfrac14\operatorname{sgn} k\) for \(-m\le k\le m\), and
\[
  W_N=\big[N^{-1/2}\exp(2\pi i j\lambda_k/N)\big]_{0\le j<N,\ -m\le k\le m}.
\]
Then \(\kappa_2(W_N)\asymp\log N\). In fact the supremum of \(\kappa_2\) over all square normalized \(N\)-point Fourier matrices with arbitrary shifts of magnitude at most \(1/4\) is of order \(\log N\). The lower bound also holds for even \(N\), by specifying the same shifts on the centered indices \(\pm1,\ldots,\pm\lfloor(N-1)/2\rfloor\) and leaving the other indices unshifted. This answers the explicit critical-sign-example question of [Asipchuk–De Carli–Li, §5](https://arxiv.org/html/2404.05469v3#S5) and gives the sharp order at the endpoint numerically anticipated in [Austin–Trefethen, §4, p. 2119](https://people.maths.ox.ac.uk/~trefethen/perturbed.pdf#page=7). The logarithmic upper bound is from [Chen–Lin–Zhang, Theorem 1.4](https://arxiv.org/html/2608.21960v4#Thmtheorem1.4); the matching lower bound below is the new part.

**Theorem 2 (all dimensions, directional sharpness).** For \(d\ge1\) and any \(v\in\mathbb R^d\), \(v\ne0\), every family with frequencies \(n+\tau_n v\), \(n\in\mathbb Z^d\), is a Riesz basis of \(L^2([-\pi,\pi]^d)\) whenever \(\sup_n|\tau_n|\|v\|_1<1/4\). At equality there is an explicit two-sided half-space sign perturbation for which the lower Riesz inequality fails. In particular the universal radius for arbitrary real coordinatewise perturbations of the \(\mathbb Z^d\) exponentials is at most \(1/(4d)\), not \(1/4\) when \(d\ge2\). More generally, if nonnegative coordinate budgets \(b_i\) satisfy \(\sum_i b_i\ge1/4\), there is a failing perturbation with \(|\delta_i(n)|\le b_i\) for all \(i,n\). We do not prove the unrestricted sufficient bound \(1/(4d)\).

For the normalized \(N^d\)-point Fourier grid of the cube, the corresponding coherent critical example also has condition number at least \(c\log N\), for each odd \(N\). A singular matrix is assigned condition number infinity. This last assertion is not a two-sided multivariate finite conditioning theorem.

## 1. The finite critical example

Shift row coordinates to \(x_j=2\pi(j-(N-1)/2)/N\) by multiplying columns by unit phases. For an exponent difference \(\beta\) the resulting normalized Gram coefficient is
\[
 g_N(\beta)=\frac{\sin(\pi\beta)}{N\sin(\pi\beta/N)}
\]
with value \(1\) at zero. The columns \(\lambda_a=a-1/4\) and \(\lambda_{-b}=-b+1/4\), \(1\le a,b\le m\), form two orthonormal groups: nonzero within-group differences are integers of absolute value less than \(N\). Their cross Gram entry is
\[
 \frac{(-1)^{a+b+1}}{N\sin(\pi(a+b-1/2)/N)}.
\]
Unit rephasings of the two groups give the positive cross block \(K_{ab}=1/[N\sin(\pi(a+b-1/2)/N)]\). Since \(0<a+b-1/2<N\) and \(\sin z\le z\) for \(z\ge0\), this satisfies
\[
                  K_{ab}\ge \frac1{\pi(a+b-1/2)} .
\]
Thus any nonnegative unit vector \(h\) with \(h^{\mathsf T}K h\ge1-\eta\) yields a unit test vector \(2^{-1/2}(h,-h)\), extended by zero at column \(0\), with squared image norm at most \(\eta\). The largest singular value is at least \(1\) since all columns have norm \(1\).

Here is a self-contained positive trial for the requisite Hilbert kernel estimate. For \(H=\log(m+1)\), take a nonnegative function \(g(s)=(2/H)^{1/2}\sin(\pi s/H)\) on \(0<s<H\), zero elsewhere. Its \(L^2(\mathbb R)\) norm is \(1\), and \(\|g'\|_2^2=\pi^2/H^2\), with weak derivative across the endpoints. Write \(f(x)=x^{-1/2}g(\log x)\) for \(x>0\). Then \(f\) is supported on \([1,m+1]\), has norm \(1\), and
\[
 \begin{split}
 \int\!\!\int_{(0,\infty)^2}\frac{f(x)f(y)}{x+y}\,dx\,dy
 &= \int\!\!\int_{\mathbb R^2}g(s)g(t)k(s-t)\,ds\,dt\\
 &=\pi-\frac12\int_{\mathbb R} k(u)\|g(\mathord\cdot-u)-g\|_2^2\,du
 \ \ge\ \pi-C/H^2,
 \end{split}
\]
where \(k(u)=1/[2\cosh(u/2)]\), \(\int k=\pi\), and \(\int u^2 k(u)\,du<\infty\). The last inequality uses \(\|g(\cdot-u)-g\|_2\le |u|\,\|g'\|_2\), obtained by the fundamental theorem of calculus and Minkowski. Set \(h_a=(\int_a^{a+1}f(x)^2\,dx)^{1/2}\), \(a=1,\ldots,m\). It is nonnegative with \(\|h\|_2=1\). On each rectangle \([a,a+1]\times[b,b+1]\), \(1/(x+y)\le1/(a+b-1/2)\) and \(\int_a^{a+1}f\le h_a\), so positivity gives \(h^{\mathsf T}K h\ge1-C' H^{-2}\). Consequently \(\sigma_{\min}(W_N)\lesssim(\log N)^{-1}\). The proof also covers even \(N\) with the two groups in the theorem.

For the uniform upper bound, Chen–Lin–Zhang 1.4 gives \(\|(A_{\sigma,L})^{-1}\|_2\lesssim N^{4L-3/2}\log N/(1-2L)\) in their unnormalized convention. Take \(L\downarrow1/4\) for fixed \(N\) if their strict input inequality \(\operatorname{dist}_N(\lambda_k,k)<L\) is used; constants in 1.4 are absolute. Normalization thus yields \(\|W^{-1}\|_2\lesssim\log N\). The largest singular value is uniformly bounded for all such perturbations: center the sample coordinates as above, and expand \(W=\sum_{\ell\ge0} i^\ell D_x^\ell U D_\delta^\ell/\ell!\), where \(U\) is the normalized DFT, \(D_x\) is the row coordinate diagonal, and \(D_\delta\) is the shift diagonal. Taking norms gives \(\|W\|_2\le\exp(\pi/4)\). The stated orders follow. Each such \(W\) is invertible: differences of adjacent indexed frequencies including the wraparound exceed or equal \(1/2\), so the nodes are distinct and the Vandermonde determinant is nonzero.

The issue's periodic sign convention gives exactly the matrix in the theorem, up to column order: replacing a representative \(k\in[-m,m]\) by \(k+N\) leaves each sampled exponential unchanged. For comparison, the same trial also proves failure of the continuous \(1/4\) sequence without any cited sharpness theorem: its cross Gram on the two groups is \((-1)^{a+b+1}/[\pi(a+b-1/2)]\), by direct integration. The nonnegative Hilbert trial applies verbatim; take arbitrarily large \(m\).

## 2. Bounded scalar phases and the directional sufficient bound

If \(e_n\) is any orthonormal basis of an \(L^2\) space and \(s\) is a real measurable function with \(|s|\le \pi\), then \(\{e_n e^{i\eta_n s}\}\) is a Riesz basis whenever \(\sup_n|\eta_n|\le L<1/4\). This is the standard Kadec trigonometric-series proof, but its argument only needs that multiplication by a bounded scalar function is bounded.

Explicitly, for \(|\eta|\le L\), expand \(\cos(\eta s)\) on the integer cosines, with constant \(\mathrm{sinc}(\pi\eta)\) and coefficients
\[
 \frac{2\eta\sin(\pi\eta)}{\pi}\frac{(-1)^j}{\eta^2-j^2},\qquad j\ge1 .
\]
Expand \(\sin(\eta s)\) on the half-odd sines \(\sin((j-1/2)s)\), with coefficients
\[
 \frac{2\eta\cos(\pi\eta)}{\pi}\frac{(-1)^j}{\eta^2-(j-1/2)^2},\qquad j\ge1 .
\]
The expansions come from integrating against the corresponding orthogonal systems on \([-\pi,\pi]\) and extend to the endpoints by absolute uniform convergence. The absolute values of each coefficient are increasing in \(|\eta|\le1/4\) (for the second numerator use \(1-\pi|\eta|\tan(\pi|\eta|)>0\)). The absolute sum for the nonconstant cosines is \(\mathrm{sinc}(\pi L)-\cos(\pi L)\), and for the sines it is \(\sin(\pi L)\), by evaluating each at \(s=\pi\). Finally \(|1-\mathrm{sinc}(\pi\eta)|\le1-\mathrm{sinc}(\pi L)\). Apply the triangle inequality to the operator expansion: multiplication by each cosine or sine has norm at most \(1\), and a bounded coefficient sequence in the orthonormal basis gives a diagonal operator of norm at most its supremum. The perturbing operator has distance at most \(1-\cos(\pi L)+\sin(\pi L)<1\) from the identity. Neumann inversion proves the claim. Use \(s(x)=v\cdot x/\|v\|_1\) and \(\eta_n=\tau_n\|v\|_1\) for Theorem 2.

## 3. Diagonal fibre obstruction and finite lift

Reflect cube axes first so that \(v_i\ge0\). Put \(\tau_n=-\operatorname{sgn}(n_1+\cdots+n_d)/(4\|v\|_1)\). Identify the cube modulo its boundary with the torus via representatives in \([-\pi,\pi)\), and use measure-preserving torus coordinates \(\theta=x_1\), \(y_i=x_i-x_1\pmod{2\pi}\) for \(i=2,\ldots,d\). Write \(s=n_1+\cdots+n_d\), so \(n\mapsto(s,n_2,\ldots,n_d)\) is unimodular and the original character is \(e^{is\theta}\prod_{i=2}^d e^{in_i y_i}\). The added factor \(\exp(i\tau_n v\cdot x)\) depends on \(n\) only through \(s\), so at fixed \(y\) the synthesis line is
\[
 \sum_s F_s(y)e^{is\theta}\exp\left[-\frac{i\,\operatorname{sgn}(s)}{4\|v\|_1}
     \left(v_1\theta+\sum_{i=2}^d v_i[\theta+y_i]_{[-\pi,\pi)}\right)\right].
\]
For \(y=0\) the fibre is the exact critical continuous \(1/4\) sequence in §1. Given any unit finite coefficient vector \(a_s\) with squared output norm at \(y=0\) arbitrarily small, the same finite sum evaluated in nearby fibres with \(F_s(y)=a_s\) has norm continuous at \(0\), by bounded convergence in \(\theta\) off the representative cut. Take \(F_s(y)=a_s f(y)\) where \(f\) is an \(L^2\) unit vector supported on a sufficiently small neighborhood. Approximate \(f\) by trigonometric polynomials, giving finitely supported array coefficients. This approximation preserves the upper estimate: for each \(y\) the sum from a given sign of \(s\) is a unit-modulus multiplier times an orthogonal Fourier sum, and there are at most three sign groups. In particular full synthesis is bounded by \(\sqrt3\) times the input norm. By construction the input norm is \(1\) before approximation and the synthesized norm tends arbitrarily close to \(0\), proving failure of the lower inequality. Reflections restore arbitrary \(v\). Take \(v=(1,\ldots,1)\) for \(1/(4d)\), or \(v=(b_1,\ldots,b_d)\) for the box-budget assertion.

For the finite lift use the centered odd \(N\)-grid in each coordinate, and \(s=[n_1+\cdots+n_d]_N\in[-m,m]\). Set the frequency displacement to \(-\operatorname{sgn}(s)(1,\ldots,1)/(4d)\) and repeat the same change of variables, now on \(\mathbb Z_N^d\). There is no approximation: perform the partial discrete Fourier transforms in \(n_2,\ldots,n_d\) first, use Lebesgue representatives for the grid phases (the integer characters are unchanged), and restrict the resulting input to the \(y=0\) block. The block is unitarily equivalent to \(W_N\), since \(v\cdot x=d\theta\) there. Thus the smallest singular value is at most the smallest singular value in Theorem 1, while normalized column norms are \(1\).

## 4. Priority and scope

Kadec's one-dimensional radius and Levinson's sign obstruction are classical. Sun–Zhou [JMAA 235 (1999), 159–167](https://doi.org/10.1006/jmaa.1999.6386), as precisely restated with proof attribution in [Asipchuk–De Carli–Li, Theorem 2.2](https://arxiv.org/html/2404.05469v3#S2.SS5), give a sufficient multivariate radius \(D(L)<1\), where \(D(L)=(1-\cos\pi L+\sin\pi L+\mathrm{sinc}\pi L)^d-(\mathrm{sinc}\pi L)^d\), and the classical radius for coordinate-separable perturbations. Their sufficient radius is asymptotic to \(\log 2/(\pi d)\). Theorem 2 yields a necessary \(1/(4d)\) bound by coupling the indices, not a purported improvement of that sufficient theorem. It does not duplicate their coordinate-separable case, which differs from all perturbation vectors lying on a fixed line.

Austin–Trefethen specifically distinguish the unboundedness at \(1/4\), observed numerically, from their no-log upper-bound conjecture for \(1/4<\alpha<1/2\). [Stepaniants, IE-26](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/linear-systems-and-elimination/IE-26) treats the latter strict interval and explicitly disclaims the endpoint. Chen–Lin–Zhang's Theorem 1.5 lower bound is only constant order after normalization at \(L=1/4\); their upper bound is the one used here. [Yu–Townsend, arXiv:2202.04722](https://arxiv.org/abs/2202.04722) give uniform subcritical conditioning, not the critical lower bound. [Alemany–Asipchuk, arXiv:2611.33606](https://arxiv.org/abs/2611.33606) study sharpness for different physical domains, finite unions of intervals with integer orthogonal spectrum, not these explicit square matrices or arbitrary-dimensional cube perturbation. Targeted searches of late preprints, the two public research repositories, and this explicit finite sign family found no earlier proof of the critical logarithmic lower bound or the diagonal obstruction. The full primary Sun–Zhou source was not retrievable from its open archive through the current search interface, so priority of the continuous obstruction should remain provisional.
