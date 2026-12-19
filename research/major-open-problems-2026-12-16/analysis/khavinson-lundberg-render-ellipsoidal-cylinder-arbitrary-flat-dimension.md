# Arbitrary flat dimension for ellipsoidal cylinders

Companion to [the arbitrary-entire-data theorem](khavinson-lundberg-render-ellipsoidal-cylinder-arbitrary-entire-data.md).

## Arbitrary flat dimension, same ellipsoidal-cylinder theorem

Let \(E\subset\mathbb R^p\) be any ellipsoid with \(p\ge2\), and let \(\ell\ge1\). On \(E\times\mathbb R^\ell\), every ambient holomorphic entire boundary datum has an entire harmonic lifting, linear and continuous in the compact-open topology and depending only on the trace. Every classical solution on the whole cylinder is the restriction of an entire harmonic function. This is a direct companion to the one-axis result, using exactly its transverse Helmholtz estimates and contours. It does not address quadratic graphs whose linear term is nonzero on the nullspace of the quadratic part.

**Existence.** Expand \(F(x,z)=\sum_{\alpha\in\mathbb N^\ell}P_\alpha(x)z^\alpha\). For every \(\rho>0\), scalar Cauchy in each flat coordinate gives \(\|P_\alpha\|_{L}\le \rho^{-|\alpha|}\sup_{\|x\|\le L,\ |z_i|\le\rho}|F(x,z)|\). For \(k=|\alpha|\ge1\), write \(z^\alpha=\prod_{j=1}^k z_{i_j}\). The elementary polarization identity
\[
 \prod_{j=1}^k z_{i_j}
  =\frac{1}{2^k k!}\sum_{\epsilon\in\{\pm1\}^k}
       \Bigl(\prod_j\epsilon_j\Bigr)
       \Bigl(\sum_j\epsilon_j z_{i_j}\Bigr)^k
\]
expresses it as a linear combination of \((v\cdot z)^k\) for real unit \(v\), with total absolute coefficients at most \(k^k/k!\le e^k\): discard any zero vector, and normalize each sum of coordinate vectors, whose norm is at most \(k\). For \(k=0\) use the constant mode. Replace \(e^{\zeta z}\) in the one-axis contour by \(e^{\zeta v\cdot z}\); its flat Laplacian is still \(\zeta^2\) times itself. The harmonic extension of \(P_\alpha(x)(v\cdot z)^k\) has the same bound \(C_A e^{C_A(k+1)}\|P_\alpha\|_{L_A}\) on real compacts, uniformly in \(v\). The extra coefficient factor \(e^k\) and the polynomial number \(\binom{k+\ell-1}{\ell-1}\) of \(\alpha\)'s are absorbed by the arbitrary Cauchy radius \(\rho\). This gives local uniform convergence, harmonicity, boundary equality, and compact-open continuity after entire holomorphic complexification. Trace dependence follows for each coefficient by taking the flat Taylor expansion of the trace.

**Every solution.** For homogeneous wall data take transverse Dirichlet coefficients \(a_j(z)\) with frequency \(\gamma_j\). As in the one-axis proof they solve \(\Delta_z a_j=\gamma_j^2 a_j\). The spherical average about \(z\) at radius \(s\) solves \(f''+(\ell-1)f'/s=\gamma_j^2 f\) with \(f(0)=a_j(z),f'(0)=0\), so it equals
\[
  a_j(z)\int_{S^{\ell-1}} e^{s\gamma_j\omega_1}\,d\sigma(\omega)
\]
for sphere probability measure: this regular solution is unique by the integrated radial equation, and \(e^{\gamma_j z_1}\) identifies the factor. The formula includes \(\ell=1\) (the two-point average). The cap \(\omega_1\ge1/2\) gives a lower bound \(c_\ell e^{s\gamma_j/2}\) for the factor. Since \(s\) can be arbitrarily large, the coefficients decay faster than every fixed \(e^{-C\gamma_j}\) uniformly on each flat compact. The transverse extension estimate and eigenfrequency count therefore give the same entire harmonic series as before. Subtract the constructed lifting for nonzero data. The \(p=1\) slab case was proved for arbitrary flat dimension by [Khavinson–Lundberg–Render](https://doi.org/10.4153/CMB-2016-018-x).