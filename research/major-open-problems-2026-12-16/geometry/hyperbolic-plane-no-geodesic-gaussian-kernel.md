# No Gaussian distance kernel on the hyperbolic plane at any scale

Independently checked alternative proof. **The global theorem is prior and is not a new ranked result.** Z. He's 3 December 2026 preprint, [*The geodesic Gaussian is never positive definite on the hyperbolic plane*](https://doi.org/10.5281/zenodo.24802470), already gives the all-scale hyperbolic-plane result and its symmetric-space extension, as documented in [Qianghao Wu, *Geodesic Gaussian kernels on geodesic metric spaces*, §4, p. 8 and reference [10]](https://aixiv.online/pdf/2612.02324). We retain the averaging and strip-convexity proof below without claiming priority for the theorem.

**Theorem.** For every \(\lambda>0\), the kernel
\[
 (p,q)\longmapsto \exp(-\lambda d_{\mathbb H^2}(p,q)^2)
\]
is not positive definite on the hyperbolic plane of curvature \(-1\). Here positive definiteness means positive semidefiniteness of every finite Gram matrix. The same holds at every negative curvature scale and on every metric space containing an isometric copy of such a plane.

This gives an alternative proof of the analytic hyperbolic-plane case originally left open by Da Costa, Mostajeran, Ortega and Said in §6.3 of *Invariant Kernels on Riemannian Symmetric Spaces: A Harmonic-Analytic Approach*, [arXiv:2310.19270](https://arxiv.org/pdf/2310.19270#page=11), [SIAM Journal on Mathematics of Data Science, DOI 10.1137/23M1613566](https://doi.org/10.1137/23M1613566). Their §6.1 uses a numerical sign test for this case, their Proposition 6.3 handles \(\mathbb H^3\) analytically, and their Lemma 6.5 transfers the two-dimensional result to their entire noncompact-type class. The proof below uses neither spherical transform estimates nor numerics.

## 1. Horocycle averaging forces an ordinary positive definite function

Use upper half-plane coordinates \(p=(x,e^s)\), \(q=(y,e^t)\). The standard distance identity is
\[
 \cosh d(p,q)=\cosh(s-t)+\frac{(x-y)^2}{2e^{s+t}}.
\]
For \(z\ge1\), put \(g(z)=e^{-\lambda(\operatorname{arcosh}z)^2}\). It decays faster than any fixed inverse power of \(z\), since \(\operatorname{arcosh}z\ge\log z\). Suppose the kernel in the theorem is positive definite. For finitely many heights \(s_1,\ldots,s_m\), integrate both sides of its Gram form against the segment measures \((2L)^{-1/2}\mathbf{1}_{[-L,L]}(x)\,dx\) at each height, using a different coefficient only for each height. The result is positive semidefinite, by approximation by finite Riemann sums on the compact product of horizontal segments. Its entries are
\[
 \frac{1}{2L}\int_{-L}^L\int_{-L}^L
 g\!\left(\cosh(s_i-s_j)+\frac{(x-y)^2}{2e^{s_i+s_j}}\right) dx\,dy
 =\int_{\mathbb R}\left(1-\frac{|v|}{2L}\right)_+
 g\!\left(\cosh(s_i-s_j)+\frac{v^2}{2e^{s_i+s_j}}\right)dv .
\]
Let \(L\to\infty\). The integral converges by domination by an integrable multiple of \((1+v^2)^{-1}\) for each pair. By evenness and \(w=v^2/(2e^{s_i+s_j})\), the limiting entry is
\[
 \sqrt2\, e^{(s_i+s_j)/2} F(s_i-s_j),\qquad
 F(s)=\int_0^\infty g(w+\cosh s)\frac{dw}{\sqrt w}.
\]
The cone of positive semidefinite matrices is closed, and a diagonal congruence cancels the displayed factors. Thus \(F\) is even and positive definite on the additive real line.

## 2. The imaginary-axis values of F cannot be convex

The function \(z\mapsto(\operatorname{arcosh}z)^2\) is holomorphic on \(\Omega=\mathbb C\setminus(-\infty,-1]\). To see this, use the usual branch of \(\operatorname{arcosh}\), positive on \((1,\infty)\), on \(\mathbb C\setminus(-\infty,1]\). Across each point \(z\in(-1,1)\), its upper and lower limiting values \(+i\arccos z\) and \(-i\arccos z\) have identical squares; the continuous joined square is holomorphic by Morera's theorem, applied locally on disks crossing the interval. At \(z=1\), the inverse of the holomorphic power series \(\cosh\sqrt u=1+u/2+u^2/24+\cdots\) gives the analytic extension of the square; it agrees first on \((1,1+\varepsilon)\), then by uniqueness. Therefore \(g\) extends to \(\Omega\) as well. In particular \(g(z)=e^{\lambda(\arccos z)^2}\) for \(-1<z<1\). Its derivative for real \(z>-1\) is strictly negative: below 1 it is
\[
 -\frac{2\lambda\arccos z}{\sqrt{1-z^2}}e^{\lambda(\arccos z)^2},
\]
above 1 it is \(-2\lambda \operatorname{arcosh} z\,g(z)/\sqrt{z^2-1}\), and the common limiting value at 1 is \(-2\lambda\). In particular \(|g'(z)|=O_\lambda((1+z)^{-1/2})\) near \(-1\) from above, and \(g'\) decays at infinity.

The defining integral of \(F\) is holomorphic for complex \(s\) with \(|\operatorname{Im}s|<\pi\). Indeed, write \(s=u+iv\). The imaginary part of \(\cosh s\) is \(\sinh u\sin v\); if it vanishes in the strip, then either \(u=0\) and \(\cosh s=\cos v>-1\), or \(v=0\) and \(\cosh s\ge1\). Thus \(w+\cosh s\in\Omega\) for every \(w\ge0\). On any compact part of the strip and for bounded \(w\), the arguments stay in a compact subset of \(\Omega\), so the \(w^{-1/2}\) factor is integrable at zero. For large \(w\), uniformly in the compact set, \(\operatorname{arcosh}(w+\cosh s)=\log(2w)+O(1/w)\), by the formula \(\log(z+\sqrt{z^2-1})\) near the positive ray. This provides an integrable locally uniform bound for the tails of the holomorphic integrals.

For \(0<\theta<\pi\), define \(H(\theta)=F(i\theta)\). Differentiation under the integral is justified on compact subintervals by the same bounds for \(g'\) (or Cauchy's estimates), and gives
\[
 H'(\theta)=-\sin\theta\int_0^\infty g'(w+\cos\theta)\frac{dw}{\sqrt w}>0.
\]
On the other hand, for \(\theta\) tending to \(\pi\), set \(\delta=1+\cos\theta\). On \(0<w<1\), the integral of \(|g'|/\sqrt w\) is bounded by a constant times
\[
 1+\int_0^1\frac{dw}{\sqrt{w(w+\delta)}}=
 1+2\operatorname{arsinh}(\delta^{-1/2})
 =O(1+\log(1/\delta)).
\]
The integral over \(w\ge1\) is bounded, uniformly for these \(\theta\), by regularity on the bounded arguments and derivative decay for large arguments. Since \(\sin\theta=O(\pi-\theta)\) and \(\delta\asymp(\pi-\theta)^2\), we obtain \(H'(\theta)\to0\) as \(\theta\uparrow\pi\). Therefore \(H\) is not convex.

## 3. Positive definiteness forces exactly that convexity

By Bochner's theorem, a continuous positive definite \(F\) on \(\mathbb R\) has a representation \(F(s)=\int_{\mathbb R}e^{its}\,d\mu(t)\) for a finite positive measure. Fourier uniqueness makes \(\mu\) symmetric here because \(F\) is even. For each \(m\ge1\), the quantities
\[
 h^{-2m}\int |e^{iht}-1|^{2m}\,d\mu(t)
\]
are bounded as \(h\to0\). To see this, expand \((2-e^{iht}-e^{-iht})^m=\sum_{j=-m}^m a_j e^{ijht}\). The exponential polynomial has a zero of order \(2m\) at zero in its argument \(ht\), so \(\sum_j a_j(ij)^k=0\) for \(0\le k<2m\). Hence the Taylor expansion of \(\sum_j a_j F(jh)\) gives \(O(h^{2m})\). Fatou's lemma gives \(\int t^{2m}\,d\mu(t)<\infty\). Legitimate differentiation under the Fourier integral then shows \(F^{(2m)}(0)=(-1)^m\int t^{2m}\,d\mu(t)\).

Since \(F\) is even and holomorphic on a strip containing the disk of radius \(\pi\), its Taylor series for \(s=i\theta\), \(0<\theta<\pi\), and monotone convergence for nonnegative terms give
\[
 H(\theta)=\sum_{m=0}^{\infty}\frac{\theta^{2m}}{(2m)!}
                 \int t^{2m}\,d\mu(t)
          =\int_{\mathbb R}\cosh(t\theta)\,d\mu(t).
\]
The last expression is finite at every such \(\theta\) and is convex as a nonnegative integral of convex functions. This contradicts §2 and proves the theorem.

## 4. Exact corollaries and priority

The \(-a^2\) model, \(a>0\), has distances \(1/a\) times the \(-1\) model, so \(\lambda\) is merely replaced by \(\lambda/a^2\). Restricting Gram matrices to an isometrically embedded plane transfers the theorem. In particular, it completes the analytic classification for the noncompact-type spaces of [Da Costa et al., §3 and Lemma 6.5](https://arxiv.org/pdf/2310.19270#page=11), and in conjunction with their Proposition 5.1 likewise classifies the nontrivial compact symmetric spaces in their setup. It also gives the following straightforward product version: a finite Riemannian product of a Euclidean factor and factors in either of those two classes has a positive definite geodesic Gaussian for some \(\lambda>0\) if and only if every noneuclidean factor is trivial. Indeed each factor embeds isometrically by holding the other coordinates fixed, and the classical Gaussian on Euclidean space is positive definite for all \(\lambda>0\). The standard simply connected symmetric-space decomposition into these types gives the stated Euclidean criterion in that category. No claim for arbitrary complete Riemannian or Hadamard manifolds, or for arbitrary nonsimply connected locally symmetric quotients, is needed.

Earlier, [Feragen, Lauze and Hauberg, CVPR 2015](https://arxiv.org/abs/1411.0296), established the universal-scale flatness obstruction; a failure at some \(\lambda\) does not settle a failure at every \(\lambda\). [Feragen and Hauberg, COLT 2016](https://proceedings.mlr.press/v49/feragen16.html), is a related broader open-problem article about when sampled geodesic exponential Gram matrices are positive definite with high probability, not claimed solved here. Da Costa et al. explicitly state the precise analytic gap at the end of §6.3. As noted above, He subsequently closed that gap before this draft. This kernel is not the hyperbolic heat kernel, the geodesic Laplacian kernel, or a Gaussian of a transformed hyperbolic distance.
