# Neumann parabolicity of the infinite Wiener sausage

Research draft. This proves the Euclidean Brownian reflected-boundary conjecture posed in [Benjamini–Gurel-Gurevich, *Almost sure recurrence of the simple random walk path* (2005), arXiv v1 p. 2](https://arxiv.org/pdf/math/0508270v1#page=2) and repeated in [Benjamini–Gurel-Gurevich–Lyons, *Recurrence of random walk traces* (2007), printed p. 732](https://rdlyons.pages.iu.edu/pdf/AOP0204.pdf#page=1). Their question concerns almost-sure parabolicity of the infinite Wiener sausage with reflected boundary conditions, not the Brownian process killed at its boundary. The argument works simultaneously in every fixed dimension for all positive sausage radii. The deterministic capacity/volume tests behind the elementary cutoff method are classical (compare [Grigor’yan, *Analytic and geometric background of recurrence and non-explosion of the Brownian motion on Riemannian manifolds* (1999), Theorems 7.3 and 7.5](https://www.math.uni-bielefeld.de/~grigor/recor.pdf#page=43)). Targeted searches for this exact rough Euclidean Neumann sausage conclusion did not locate an earlier proof. The broader arbitrary-manifold formulation in Lyons–Peres is not asserted here.

## Statement and boundary convention

Let \(B_t\) be standard Brownian motion in \(\mathbb R^d\), \(B_0=0\), and \(\displaystyle U_a=\bigcup_{t\ge0}B(B_t,a)\) for \(a>0\). For almost every Brownian path and simultaneously for all \(a>0\), the Neumann Dirichlet form
\[
 {\cal E}_{U_a}(g,g)=\tfrac12\int_{U_a}|\nabla g|^2\,dx,\qquad
 {\cal F}=W^{1,2}(U_a)
\]
on \(L^2(U_a,dx)\) is recurrent. The identical conclusion holds for the reflected form whose domain is the \(W^{1,2}(U_a)\)-closure of restrictions of \(C_c^\infty(\mathbb R^d)\). This latter form is regular on \(\overline U_a\) with reference measure \(\mathbf 1_{U_a}dx\): ambient smooth restrictions form a core and are uniformly dense in \(C_c(\overline U_a)\) by extending and approximating compactly supported continuous functions on the closed set. The result is a statement about recurrent Neumann forms, and about the associated reflected diffusion in its usual Dirichlet-form sense. It does not assert that every boundary point admits a specified Brownian starting law, nor does it require that these two domains coincide on this potentially irregular open set. The sausage is connected by continuity of the generating path.

## Proof

Choose \(\psi\in C^\infty(\mathbb R)\) with \(0\le\psi\le1\), \(\psi(u)=1\) for \(u\le0\), \(\psi(u)=0\) for \(u\ge1\). For \(R>e\) take the ambient cutoff \(g_R(x)=\psi(\log|x|/\log R)\), with value 1 at zero. It is smooth, compactly supported, and
\[
  |\nabla g_R(x)|^2\le
  \frac{\|\psi'\|_\infty^2}{|x|^2(\log R)^2}\,\mathbf1_{\{1<|x|<R\}}.
\tag{1}
\]
For \(d\ge3\), hitting a radius-a ball by Brownian motion gives
\[
  \mathbb P(x\in U_a)
     = \mathbb P_0(\text{Brownian motion enters }B(x,a))
     = 1\wedge (a/|x|)^{d-2}.
\tag{2}
\]
For example, (2) follows by solving the annular hitting probability with the radial harmonic function \(r^{2-d}\) and sending the outer radius to infinity. Open balls give the same answer by increasing smaller closed radii up to a. With \(a\) fixed, Tonelli and (1)–(2) yield
\[
 \mathbb E {\cal E}_{U_a}(g_R,g_R)
 \le \frac{C_\psi}{(\log R)^2}
       \int_{1<|x|<R}|x|^{-2}\bigl[1\wedge (a/|x|)^{d-2}\bigr]\,dx
 \le \frac{C_{d,a,\psi}}{\log R},
\]
because the radial integral outside \(\max(1,a)\) is a constant times \(\int dr/r\). In dimensions d≤2 simply bound the probability by 1; the same energy bound holds by integrating over ambient Euclidean space.

Let \(R_j=e^{j^2}\) (start at \(j=2\)). For each integer \(a\ge1\), the sum of these nonnegative random energies has finite expectation and hence is finite almost surely. Intersect the events over integer radii. On that same event any radius a has energy no larger than one of the larger integer radii for each j, so the energy tends to zero simultaneously for all \(a>0\). The functions \(g_{R_j}|_{U_a}\) are in both indicated form domains, bounded between 0 and 1, and converge pointwise to 1 because \(\psi(0)=1\). The standard recurrence criterion for symmetric Dirichlet forms (Fukushima–Oshima–Takeda, Theorem 1.6.3) now gives the claim.

The quantitative input is just the one-point hitting probability, not cut-times of Brownian motion or geometric regularity of the sausage boundary. The same proof applies to any random open domain \(U\subset\mathbb R^d\) with \(\mathbb P(x\in U)\le C(1+|x|)^{2-d}\) for \(d\ge3\); the positive bounded radii statement above needs no assumption of independence between membership events.