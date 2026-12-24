# Sharp norm gaps for convex approximation by Koopman operators

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

Let \((X,\mu)\) be a nonatomic standard probability space, \(\mathcal M\) its bistochastic Markov operators, \(\Phi\) its Koopman operators \(U_\phi f=f\circ\phi\) for arbitrary measure-preserving maps \(\phi\), and \(\Phi_{\mathrm{inv}}\) the subset for invertible maps modulo null sets. Write \(\mathcal C_2\) for the \(L^2\) operator-norm closed convex hull of \(\Phi_{\mathrm{inv}}\). Write \(\mathcal C_{\mathrm{inv},u}\) and \(\mathcal C_u\) for the closed convex hulls of \(\Phi_{\mathrm{inv}}\) and \(\Phi\), respectively, in \(u=\|\cdot\|_{L^\infty\to L^1}\). The mixed norm may be taken on real or complex functions.

**Theorem.** Disintegrate \(\mu=\int\mu_y\,d\mu(y)\) over \(\phi\), and put \(D=\{y:\mu_y\text{ is Dirac}\}\) and \(\beta=\mu(X\setminus D)\). Then
\[
\begin{split}
 \operatorname{dist}_{2\to2}(U_\phi,\mathcal C_2)
   =\operatorname{dist}_{2\to2}(U_\phi^*,\mathcal C_2)
   &=\mathbf1_{\{\beta>0\}},\\
 \operatorname{dist}_{u}(U_\phi,\mathcal C_{\mathrm{inv},u})
   =\operatorname{dist}_{u}(U_\phi^*,\mathcal C_u)&=\beta .
\end{split}
\]
Here \(\beta=0\) exactly when \(\phi\) is invertible modulo null sets. In particular the \(L^2\) norm convex closure in [Brown 1966, §5, printed p. 22](https://msp.org/pjm/1966/16-1/pjm-v16-n1-p03-p.pdf#page=11) is proper, despite Brown’s strong-operator convex density, and both inclusions \(\mathcal C_{\mathrm{inv},u}\subseteq\mathcal C_u\subseteq\mathcal M\) asked about in [Kim 1968, printed pp. 526–527](https://msp.org/pjm/1968/26-3/pjm-v26-n3-p11-p.pdf#page=13) are strict. Kim writes the last space as the strong-operator closed convex hull, shown equal to \(\mathcal M\) in his Theorem 2.2. The displayed sharp distances do not characterize the entire norm closures.

## 1. Agreement above nondeterministic fibres

Choose Borel versions of the maps and disintegration on a standard Borel model. The condition on \(\mu_y\) is measurable: the map \(x\mapsto\delta_x\) has Borel image in the standard Borel space of probability measures. Remove a null set of target points on which fibre support may fail. Then on \(D\) the Dirac point defines a measurable inverse for \(\phi\) from \(D\) to \(E=\phi^{-1}(D)\), modulo null sets. Indeed \(x\) equals that point for \(\mu_y\)-almost all \(x\) whenever \(y\in D\); integrating gives the assertion, and the restriction preserves the restricted measures. The converse that an invertible map has Dirac fibres is immediate.

First let \(\psi\) be invertible modulo null sets, restricted to a conull Borel domain on which it is injective and has a measurable measure-preserving inverse. Let \(A=\{x:\phi(x)=\psi(x)\}\) on that domain, and \(B=\psi(A)\); \(B\) is Borel by Lusin–Souslin. For any Borel target set \(U\),
\[
 \int_U\mu_y(A)\,d\mu(y)=\mu(A\cap\phi^{-1}(U))
   =\mu(A\cap\psi^{-1}(U))=\mu(B\cap U).
\]
Thus \(\mu_y(A)=1\) for a.e. \(y\in B\). As \(A\cap\phi^{-1}(y)\) has at most one element, \(B\subseteq D\) modulo null sets, and therefore
\[
 \mu\{x:\phi(x)=\psi(x),\ \phi(x)\notin D\}=0.
\tag{1}
\]

For the reverse graph let \(\psi\) be any measure-preserving map, not necessarily invertible. Put \(A'=\{y:y\notin D,\ \phi(\psi(y))=y\}\) and \(B'=\psi(A')\). The restriction \(\psi|_{A'}\) is injective and \(B'\) is Borel by Lusin–Souslin. Its fibre over \(y\in A'\) consists of \(\psi(y)\), and it has no fibres outside \(A'\). Measure preservation gives \(\mu(B')=\mu(\psi^{-1}(B'))\ge\mu(A')\). But if \(\mu(A')>0\), disintegration gives
\[
  \mu(B')=\int_{A'}\mu_y(\{\psi(y)\})\,d\mu(y)<\mu(A'),
\]
since the integrand is pointwise strictly less than one on the retained good version of \(D^c\). This proves
\[
 \mu\{y:y\notin D,\ \phi(\psi(y))=y\}=0.
\tag{2}
\]
No uniform bound away from one on the atom sizes is needed.

## 2. The lower bounds

Let \(\mathcal P_j\) be nested finite Borel partitions of \(D^c\) separating every pair of its points (restrict a countable separating generator of \(X\)). For a finite convex combination \(V=\sum_i a_i U_{\psi_i}\) of invertible Koopman operators, (1) and dominated convergence give
\[
 \sum_{C\in\mathcal P_j}\langle U_\phi 1_C,V1_C\rangle\longrightarrow 0.
\]
Indeed on each component the sum is the integral that both target values \(\phi(x),\psi_i(x)\) lie in one cell, decreasing to their agreement on \(D^c\). Since \(\|U_\phi1_C\|_2^2=\mu(C)\) and the error for each term against \(U_\phi\) is at most \(\|U_\phi-V\|_{2\to2}\mu(C)\), summing gives \(\|U_\phi-V\|_{2\to2}\ge1\) when \(\beta>0\). This passes to the norm closure. The set \(\mathcal C_2\) is adjoint invariant, so the same bound holds for \(U_\phi^*\).

For the mixed norm, put independent fair signs \(\xi_C\) on the cells of \(\mathcal P_j\), and let \(f=\sum_C\xi_C1_C\), zero off \(D^c\). For every choice of signs,
\[
 |\langle U_\phi f,(U_\phi-V)f\rangle|\le\|U_\phi-V\|_{u},
\]
since each test function is bounded in modulus by one. The expectation of the contribution with \(U_\phi\) twice is \(\beta\), and the expectation of the other contribution is the same partition sum tending to zero. Hence \(\|U_\phi-V\|_{u}\ge\beta\). For any finite convex combination \(V\) of **arbitrary** measure-preserving Koopman operators, apply instead
\[
 |\langle f,(U_\phi^*-V)U_\phi f\rangle|\le\|U_\phi^*-V\|_{u}.
\]
Here \(U_\phi^*U_\phi=I\) and the expectation of the other contribution is the probability, in the mixture, that \(y,\phi(\psi_i(y))\) lie in the same cell of \(D^c\). It tends to zero by (2). This proves the other mixed lower bound and its persistence under closure.

## 3. The matching approximations

The projection \(\Theta f=\int f\,d\mu\) is an \(L^2\)-norm limit of finite convex combinations of invertible Koopman operators. To see this without any approximation assumption, use the fair binary Bernoulli action of the free group \(F_2\) on the atomless model \(\{\pm1\}^{F_2}\). The nonconstant Walsh characters indexed by nonempty finite subsets of \(F_2\) form an orthonormal basis; each translation orbit has trivial stabilizer (a stabilizer embeds in the permutations of that finite subset and \(F_2\) is torsion-free). Thus the mean-zero Koopman representation is an orthogonal sum of copies of the regular representation. The simple four-generator averaging operator has norm at most \(\sqrt3/2\) there: on the four-regular tree the positive Schur weight \(w(z)=3^{-|z|/2}\) has \(\sum_{z'\sim z}w(z')/w(z)=2\sqrt3\) off the root and \(4/\sqrt3\le2\sqrt3\) at the root. Therefore the averaging powers, each a finite convex combination of invertible Koopmans, converge to \(\Theta\) in \(L^2\) operator norm. This is the elementary upper bound of the free-group random-walk spectral calculation, cf. [Kesten 1959, *Symmetric random walks on groups*](https://doi.org/10.1090/S0002-9947-1959-0109367-6).

Since \(U_\phi\) fixes constants and is an isometry on the mean-zero space, \(\|U_\phi-\Theta\|_{2\to2}=1\). If \(\beta=0\), \(U_\phi\in\Phi_{\mathrm{inv}}\) already. Together with §2 this proves the \(L^2\) assertions.

For the mixed upper bounds assume \(\beta>0\). The map \(\phi\) is invertible modulo null sets between the restricted spaces \(E=\phi^{-1}(D)\) and \(D\). Choose any mod-null measure-preserving bijection between \(E^c\) and \(D^c\); these are atomless spaces of the same mass \(\beta\). Join it to \(\phi|_E\), giving an automorphism \(\psi_0\) of \(X\). On \(D^c\) with the normalized measure use the same binary free-group construction, with each automorphism extended identically on \(D\). Averaging the resulting maps composed on the left of \(\psi_0\) converges in \(L^2\) operator norm, and hence in \(u\)-norm, to
\[
 (Vf)(x)=
 \begin{cases}
   f(\phi(x)),&x\in E,\\
   \beta^{-1}\int_{D^c}f\,d\mu,&x\notin E.
 \end{cases}
\]
Thus \(V\) and \(V^*\) belong to the \(u\)-closure of the convex hull of invertible Koopmans. If \(|f|\le1\), on the normalized space \(D^c\) its mean absolute deviation from its mean is at most one, by Cauchy–Schwarz and \(\mathbb E|f-\mathbb Ef|^2=\mathbb E|f|^2-|\mathbb Ef|^2\). Consequently \(\|U_\phi-V\|_u\le\beta\). The \(u\)-norm is adjoint-symmetric by its bilinear definition on bounded tests, so \(\|U_\phi^*-V^*\|_u\le\beta\). Applying §2 gives both sharp values. For explicit strictness examples one may take the one-sided binary Bernoulli shift, which has two equal-weight atoms in each conditional fibre and hence \(\beta=1\). This also shows why nonatomicity of individual conditional fibres is not an assumption of the theorem.

**Priority and norms.** Brown’s \(L^2\) strong result and Kim’s different mixed \(L^\infty\to L^1\) result for absolutely continuous kernels are credited separately. Kim’s [1972 continuation, Theorem 3](https://link.springer.com/content/pdf/10.1007/BF00538394.pdf) treats absolutely continuous kernels (including an \(L^2\)-norm statement for Hilbert–Schmidt type), not the composition graphs and adjoint graphs here. [Duru–İlter–Bilgin, arXiv:2610.35575](https://arxiv.org/abs/2610.35575) study a different supremum-to-supremum problem for continuous maps and graph coverings, with no requirement of measurable measure-preserving bijections. Targeted searches around Brown's §5, Kim's two inclusions, noninvertible Koopmans, and the cited approximation literature did not identify the displayed sharp formulas. Some neighboring older approximation references, including Iwanik 1980 and Grząślewicz 1990, were not available in full in this search; this is not an exhaustive priority claim.
