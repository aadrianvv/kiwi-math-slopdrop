# Strict Neumann–Dirichlet index shift on concentric shells

**Theorem.** Let \(d\ge2\) and let \(A=\{a<d(o,x)<b\}\) be a concentric spherical shell in a complete simply connected \(d\)-dimensional space form of curvature \(K\), \(0<a<b\). For \(K>0\) assume the radii both lie in the same closed hemisphere relative to the center, meaning either \(b\le\pi/(2\sqrt K)\) or \(\pi/(2\sqrt K)\le a<b<\pi/\sqrt K\). Use Neumann indexing \(\mu_1=0\) and Dirichlet indexing \(\lambda_1>0\). Then \(\mu_{k+d}<\lambda_k\) for all \(k\ge1\). In particular all Euclidean annuli and higher-dimensional round shells satisfy the full Payne–Levine–Weinberger index shift, despite not being convex. No claim is made for arbitrary multiply connected planar domains or arbitrary nonconvex domains.

More precisely let \(D_l(\lambda)\) count the radial Dirichlet eigenvalues in spherical harmonic degree \(l\) at most \(\lambda\), counting each radial eigenvalue just once. Let \(N(\lambda^-)\) be the total number of Neumann eigenvalues strictly below \(\lambda\), including zero. If \(m_l\) is the multiplicity of degree \(l\) harmonics on \(S^{d-1}\), then for every \(\lambda>0\),
\[
 N(\lambda^-)\ \ge\ 1+\sum_{l\ge0}m_{l+1}D_l(\lambda).
\]
In every covered dimension and curvature one can further add the number of degree-one Dirichlet radial eigenvalues strictly below \(\lambda\).

**Proof.** Write the metric as \(dr^2+f(r)^2\,d\omega^2\), with \(f=r\), \(\sinh(\sqrt{-K}r)/\sqrt{-K}\) or \(\sin(\sqrt K r)/\sqrt K\). In all cases \(f>0,\ (f')^2=1-Kf^2,\ f''=-Kf\) over the compact interval. Write \(h=f'/f\), \(w=f^{d-1}\), and apply the spherical harmonic decomposition. The radial differential operator
\[
 L_l=-\partial_r^2-(d-1)h\,\partial_r +l(l+d-2)/f^2
\]
acts in \(L^2((a,b),w\,dr)\); its Dirichlet and Neumann forms have domain \(H_0^1\) and \(H^1\). On domain \(H_0^1\) let \(A_l u=u'-lh u\). Its adjoint \(A_l^*v=-v'-(l+d-1)h v\) has domain \(H^1\), by exactly the weighted integration-by-parts identity. As identities of differential expressions,
\[
 A_l^*A_l=L_l-c_l,\quad A_l A_l^*=L_{l+1}-c_l,\qquad c_l=K\,l(l+d-1).
\]
The first has the Dirichlet realization; the second has the regular Robin conditions \(v'+(l+d-1)h v=0\) at both endpoints. These statements follow either from the operator domains for the products or directly from the quadratic forms. The positive spectra of \(A_l^*A_l\) and \(A_lA_l^*\) agree, by \(u\mapsto A_lu\) and \(v\mapsto A_l^*v\) with the eigenvalue factor on composing. The first operator has zero kernel, since \(A_lu=0\) gives \(u\) proportional to \(f^l\) and the Dirichlet traces force zero. The second has one-dimensional kernel spanned by \(f^{-(l+d-1)}\). Thus the degree-\((l+1)\) Robin spectrum consists of the value \(c_l\) and all the radial Dirichlet eigenvalues of degree \(l\), strictly greater than \(c_l\). Every Robin eigenvalue is simple by uniqueness of the regular scalar ODE from initial data and the Robin condition at one endpoint.

More explicitly its form \(R_{l+1}\) and the usual degree-\((l+1)\) Neumann form \(Q_{l+1}\) satisfy
\[
 R_{l+1}(v)=\|A_l^*v\|^2+c_l\|v\|^2
 =Q_{l+1}(v)+(l+d-1)[h(r)w(r)|v(r)|^2]_{a}^{b}.
\]
Indeed the cross term integrates to \((l+d-1)[h w |v|^2]_a^b\), and the interior potential after integration is the one in \(A_lA_l^*+c_l\). On the same-hemisphere intervals \(h\) has a common weak sign, as it does for \(K\le0\). If \(h\ge0\), impose \(v(a)=0\) to ensure \(Q\le R\); for \(h\le0\), impose \(v(b)=0\).

Fix \(\lambda>0\). If \(D_l(\lambda)>0\), the Robin spectral subspace up to \(\lambda\) has dimension \(D_l(\lambda)+1\). Impose this one trace condition, leaving dimension at least \(D_l(\lambda)\). On the resulting subspace the Rayleigh quotient of \(R\) is **strictly** below \(\lambda\) on every nonzero vector: equality would require that vector to be a Robin eigenfunction at \(\lambda\), but such an eigenfunction cannot vanish at the chosen endpoint (Robin would also make its derivative vanish). Since the subspace is finite dimensional, its maximal Rayleigh quotient of \(Q\) is strictly below \(\lambda\) as well. This proves that the degree-\((l+1)\) Neumann block has at least \(D_l(\lambda)\) eigenvalues strictly below \(\lambda\). If \(D_l(\lambda)=0\) that count is trivial.

Sum with the angular multiplicities and include the Neumann constant. For \(\lambda=\lambda_k\) the total Dirichlet count \(\sum m_lD_l(\lambda)\) is at least \(k\). Harmonic multiplicities are nondecreasing for \(d\ge2\) and \(m_1-m_0=d-1\); the radial ground state determines the first Dirichlet eigenvalue, since the nonradial blocks add a positive centrifugal potential. Hence \(D_0(\lambda_k)\ge1\), and the displayed inequality gives \(N(\lambda_k^-)\ge k+d\). For the strict radial count refinement, \(A_0u=u'\) starting on the larger domain \(H^1\) maps the positive radial Neumann spectrum to the positive degree-one Dirichlet radial spectrum (the domain of its adjoint is now \(H_0^1\)), so the radial Neumann block contributes exactly one plus that strict radial Dirichlet count, instead of just one. \(\square\)

**Literature checkpoint.** [Rohleder (2025)](https://doi.org/10.1007/s00208-025-03216-4) and [the strict refinement (2026)](https://arxiv.org/abs/2611.31134) give the planar simply connected case, which excludes annuli. Separation of variables and the radial first-order ladder are classical; initial searches located work comparing particular low annular eigenvalues and Pólya’s different volume bound, not this strict all-index result or the displayed count. Priority remains provisional. The theorem is not the unrestricted Payne/Levine–Weinberger conjecture.


## Why the spherical hemisphere restriction matters

For \(K>0\), take shells that omit only a small geodesic cap of radius \(\varepsilon\) at each pole. Every nonradial Neumann mode has Rayleigh quotient at least \(K(d-1)\) since \(f^{-2}\ge K\) everywhere. The same holds for all positive radial Neumann modes: the \(A_0\) intertwining from the proof identifies them with degree-one Dirichlet radial modes, also bounded below by \(K(d-1)\). Hence \(\mu_2\ge K(d-1)\) uniformly on these shells. In contrast \(\lambda_1\to0\) as \(\varepsilon\to0\): take a function equal to one except in fixed small neighborhoods of the poles and interpolate radially from zero at each cap edge to one with derivative proportional to \(f(r)^{-(d-1)}\) in each transition. Its energy per cap is a constant times \((\int_\varepsilon^\delta f(r)^{-(d-1)}dr)^{-1}\to0\) for \(d\ge2\), and its squared norm has a positive uniform lower bound. In particular unrestricted spherical shells need not even satisfy \(\mu_2\le\lambda_1\). This is not a counterexample for Euclidean domains.
