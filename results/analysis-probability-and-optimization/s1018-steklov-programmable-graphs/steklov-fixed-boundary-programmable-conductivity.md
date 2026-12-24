# Programming smooth Steklov conductivities with vanishing-height graphs

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending. General form of the same high-conductivity fixed-boundary graph construction, not a separate claim to resolve fixed-boundary existence. The [companion variational proof](steklov-fixed-boundary-high-conductivity-graphs.md) contains the detailed spectral transfer. Prior unboundedness by relative Nash–Kuiper is [Jin, October 2026, Theorem 1.1](https://github.com/MColbrook/AIM/blob/24edaadc6bb272737d8da0745c662c992db07b22/research/solutions/112-fixed-embedded-boundary-steklov/paper/manuscript.tex), following Girouard–Polymerakis. That prior does not assert spectral realization by graphs, control the volume cost, or identify an effective conductivity.

Related prior includes [Duncan–Elliott–Pavliotis–Stuart, Proposition 2 and §5](https://arxiv.org/abs/1311.1007), whose mean-area-normalized effective diffusion uses the same periodic graph metric cell energy for given rough surfaces, and [Braides–Cancedda–Chiadò Piat](https://arxiv.org/abs/1511.04250), who homogenize curve energies in oscillating manifolds. Neither is the inverse construction of a prescribed variable quadratic bulk conductivity with a fixed Steklov boundary and the volume limit in (1). The volume limit is the cost of this construction, not a claimed optimal constant across all effective graph media.

**Theorem.** Let \(n\ge3\), let \(\Omega\subset\mathbb R^n\) be a bounded connected smooth domain, and let \(B(x)\) be any smooth uniformly positive definite real symmetric matrix field on \(\overline\Omega\). There is a sequence \(G_H\) of smooth codimension-one graphs over \(\overline\Omega\), identically flat near the boundary and converging uniformly to the flat graph, such that
\[
 \frac{\sigma_k(G_H)}H\longrightarrow\sigma_k(B,\Omega)\quad(k\ge0),
 \qquad \frac{\operatorname{Vol}_n(G_H)}H\longrightarrow
                              \int_\Omega\operatorname{tr}B(x)\,dx.   \tag{1}
\]
The limiting problems retain exact Euclidean boundary measure and have quadratic energy \(\int_\Omega\nabla u\cdot B(x)\nabla u\). In particular by taking \(B=I\) the graph spectra normalized by interior volume converge to \(\sigma_k(\Omega)/(n|\Omega|)\).

## 1. Positive rational rank-one representations

There are finitely many unit vectors \(e_i\) in rational directions and smooth nonnegative scalar functions \(w_i\) on \(\overline\Omega\) with
\[
                         B(x)=\sum_i w_i(x)e_i\otimes e_i .             \tag{2}
\]
To see this, the identity is a positive combination of the rank-one matrices of the vectors \(e_j^{\rm std}\) and \(e_j^{\rm std}\pm e_k^{\rm std}\) (\(j<k\)): their unweighted sum is \((2n-1)I\), and the matrices span the symmetric matrices. Conjugate by \(B_0^{1/2}\) for any positive definite \(B_0\). After normalizing vectors this gives a strictly positive spanning combination for \(B_0\). Approximate each direction by a rational one; the rank-one matrices of a chosen independent subcollection remain a basis, and changing their coefficients slightly corrects the small error at \(B_0\), preserving positivity. Small further affine coefficient changes on the same basis yield positive representations on an open neighborhood of \(B_0\). Cover the compact range of \(B\) by finitely many such neighborhoods, and use a smooth partition of unity subordinate to them in the finite-dimensional matrix space. This combines their local weights into smooth nonnegative weights for one finite list of rational directions. Repeated directions cause no problem.

## 2. Disjoint rational tubes and exact cell tensors

For each \(i\), take a straight closed geodesic on \(\mathbb T^n\) in direction \(e_i\) (use a primitive integer vector with that direction). Translations can be chosen so the geodesics are pairwise disjoint: when placing one, the forbidden translations for each previous one lie in a translate of the image of the sum of two circles, a subtorus of dimension at most 2. Since \(n\ge3\) a finite union of these has zero Haar measure. Choose disjoint small tubular neighborhoods. Each tube has product coordinates given by the longitudinal circle and a small ball in the Euclidean perpendicular space; its normal displacement \(z_i\) is globally defined because the closed straight loop has trivial normal holonomy and the tube is sufficiently narrow.

Choose a nonzero smooth bump \(\psi_i(y)\) supported in each tube, depending only on its transverse coordinate. Normalize \(\int_{\mathbb T^n}|\nabla_y\psi_i|=1\). Define \(\phi(x,y)=\sum_i w_i(x)\psi_i(y)\); this is smooth in \(x\) and periodic in \(y\). On the \(i\)-th tube it is independent of longitudinal position, and \(\int_{\mathbb T^n}|\nabla_y\phi(x,y)|=\sum_i w_i(x)=\operatorname{tr}B(x)\) by disjointness.

Use \(A\) from the companion and set
\[
 b_H(x,y)=A(H\nabla_y\phi(x,y))/H,\quad
 b_\infty(x,y)=|\nabla_y\phi(x,y)|(I-\widehat{\nabla_y\phi}\otimes
                                     \widehat{\nabla_y\phi}),
\]
where \(b_\infty=0\) at zero gradient. Pointwise \(0\le b_H-b_\infty\le H^{-1}I\), by the two eigenvalue formulas. The effective periodic tensor of \(b_H(x,\cdot)\), denoted \(B_H(x)\), satisfies
\[
                           B(x)\le B_H(x)\le B(x)+C_\phi H^{-1}I.       \tag{3}
\]
For the lower bound use longitudinal energy on each tube: for each transverse displacement its full circle has zero average longitudinal derivative for every periodic corrector, so Cauchy–Schwarz controls the squared averaged longitudinal component \((\xi\cdot e_i)^2\) with factor \(|\nabla_y\phi|\). Integrate transversely and use (2). For the upper bound one **fixed**, \(x\)-independent corrector suffices for each \(\xi\): on the support of \(\nabla\psi_i\) use \(-\xi\cdot z_i\), cutting off smoothly inside the tube while equal to this affine expression on a neighborhood of that support. On its support \(\xi+\nabla_y\chi=(\xi\cdot e_i)e_i\); elsewhere \(b_\infty=0\). The exact energy for \(b_\infty\) is therefore \(\xi\cdot B(x)\xi\), while the difference for \(b_H\) is at most \(H^{-1}\int|\xi+\nabla_y\chi|^2\le C_\phi H^{-1}|\xi|^2\). This proves (3) uniformly. In particular the constant-tube construction in the companion has exactly \(B=\operatorname{diag}(\int|\nabla\phi_i|)\).

## 3. Spectral transfer with slow \(x\)-dependence

Use the companion's graph formula with the new height function, \(f_{H,\varepsilon}(x)=H\varepsilon\rho_H(x)\phi(x,x/\varepsilon)\), with collar thickness \(\delta_H=cH^{-3}\) and \(\rho_H\) as there. For fixed \(H\), differentiation contributes the same fast derivative \(H\rho_H\nabla_y\phi\) plus an \(O_H(\varepsilon)\) uniform remainder from the slow derivative and cutoff. Thus on the core the normalized graph conductivity differs uniformly by \(o_{\varepsilon\to0}(1)\) from \(b_H(x,x/\varepsilon)\), and the global bounds \(cH^{-2}I\le A(\nabla f_{H,\varepsilon})/H\le CI\) persist for small \(\varepsilon\). For fixed \(H\) these differences do not affect energy limits of \(H^1\)-bounded sequences.

The companion's liminf proof works for the locally periodic coefficient with one modification worth making explicit. For fixed \(H\), the periodic correctors \(\chi_j(x,y)\) and fluxes \(q_j(x,y)=b_H(x,y)(e_j+\nabla_y\chi_j(x,y))\) depend smoothly on the slow variable (differentiate the smooth uniformly elliptic periodic cell equation with its mean-zero normalization). Thus \(q_j(x,x/\varepsilon)\) has divergence \((\operatorname{div}_x q_j)(x,x/\varepsilon)\), with no fast term since \(\operatorname{div}_y q_j=0\). Integration by parts of compactly supported dual test fields and locally periodic averaging give exactly the mixed limit with mean flux \(B_H(x)e_j\), including its slow derivative. The quadratic term averages to the \(B_H(x)\) cell energy as before. Locally periodic averaging for smooth functions on \(\overline\Omega\times\mathbb T^n\) follows by freezing the first variable on the \(\varepsilon\)-cells and Riemann summing; with a fixed \(L^1\) multiplier follow by uniform boundedness and approximation. This yields the core liminf energy \(\int_{\Omega_{2\delta}} \nabla u\cdot B_H(x)\nabla u\).

In the upper construction use \(\varepsilon\zeta(x)\sum_j\chi_j(x,x/\varepsilon)\partial_j u(x)\) as the corrector; derivatives in the slow variable are again \(O_H(\varepsilon)\). Convexity averaging in the thin core-side transition bounds the energy there uniformly by \(O_W(\delta_H)\), using (3) exactly as in the companion. In the lower construction the collar trace mismatch is unchanged, at most \(C\delta_H H^2\) times normalized energy in squared trace distance. Its collar compression \(\Psi_\delta\) modifies \(B\) by \(B(\Psi_\delta(x))-B(x)=O(\delta)\) uniformly, so the same energy comparison applies. Replace the constant tensor convergence there by (3); this proves the exact iterated rescaled spectral limit for \(B(x)\). The same diagonal selection in \(\varepsilon_H\) gives all \(k\) simultaneously.

Finally on the core the normalized volume density averages to \(\int_{\mathbb T^n}\sqrt{H^{-2}+|\nabla_y\phi(x,y)|^2}\,dy\), differing from \(\operatorname{tr}B(x)\) by at most \(1/H\). The omitted graph collar contributes \(O(\delta_H)\) after dividing by \(H\). This proves the exact volume cost in (1).