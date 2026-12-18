# An all-real counterexample to Behrndt's nonreal accumulation conjecture

**Theorem.** There exists an even real potential \(q\in L^2(\mathbb R)\) such that for
\[
 T=-\frac{d^2}{dx^2}+q(x),\qquad A=\operatorname{sgn}(x)T,\qquad
 \operatorname{dom}T=\operatorname{dom}A=H^2(\mathbb R),
\]
the negative spectrum of the definite operator \(T\) is discrete and infinite, accumulating at zero, but \(\sigma(A)=\mathbb R\). The two definite Dirichlet half-line operators both have essential spectrum \([0,\infty)\), both have negative discrete eigenvalues converging to zero, and zero fails property (P) in the 2024 shared-edge formulation described below. In the construction, \(A\) in fact has real embedded eigenvalues on both sides of zero, with Krein-neutral eigenvectors.

This disproves [Behrndt, *An Open Problem: Accumulation of Nonreal Eigenvalues of Indefinite Sturm–Liouville Operators* (posed in 2006, published 2013), conditions (I)–(II)](https://www.numerik.math.tugraz.at/~behrndt/openproblem.pdf#page=2) ([journal DOI](https://doi.org/10.1007/s00020-013-2065-1)), not merely a version with separated half-line essential spectra. It also answers negatively the shared-edge formulation in [Behrndt–Schmitz–Teschl–Trunk, *Perturbation and spectral theory for singular indefinite Sturm–Liouville operators*, §3, Example 3.2](https://arxiv.org/pdf/2308.00464#page=10) ([JDE publication](https://doi.org/10.1016/j.jde.2024.05.043)). No claim is made here for a pointwise decay rate, for potentials with a prescribed eventual sign, or for the subclass with no positive embedded eigenvalues of the definite half-line operators.

## 1. Insert an even atomic measure into the free Dirichlet spectral measure

Take \(a_j=2^{-j}\), \(w_j=2^{-j}\), \(j\ge1\), and put
\[
 d\rho(E)=d\rho_{\mathrm{free}}(E)+d\eta(E),\qquad
 d\rho_{\mathrm{free}}(E)=\frac{\sqrt E}{\pi}\mathbf 1_{\{E\ge0\}}dE,\qquad
 \eta=\sum_{j=1}^\infty w_j(\delta_{a_j}+\delta_{-a_j}).
 \tag{1}
\]
This is the exact spectral measure of some real \(V\in L^2(0,\infty)\) for the Dirichlet half-line Schrödinger operator \(H_D=-d^2/dx^2+V\). Indeed, in [Killip–Simon, *Sum rules and spectral measures of Schrödinger operators with \(L^2\) potentials*, Ann. Math. 170 (2009), Theorem 1.2, equations (1.12)–(1.22)](https://arxiv.org/pdf/math/0608767#page=3), the four conditions are as follows in this example:
1. The support is \([0,\infty)\cup\{-a_j:j\ge1\}\), with the negatives increasing to zero. The positive atoms lie inside the existing continuum.
2. The high-energy difference measure \(\nu\) in their (1.13), on momentum \(k>1\), is identically zero, since the added atoms have \(|E|<1\). Its short-range maximal function in (1.20) is therefore zero.
3. The negative-point cost is \(\sum_j a_j^{3/2}<\infty\).
4. The a.c. part on \((0,\infty)\) is exactly free. Both derivatives appearing in (1.22) are one Lebesgue-a.e. on this interval; the positive atoms do not affect them. The integral is zero.

Here and below the usual Dirichlet spectral measure uses the fundamental solution with value zero and derivative one at the origin. This is the normalization in (1), as fixed by the free measure. The Dirichlet operator is self-adjoint on \(H^2(0,\infty)\cap H_0^1(0,\infty)\). In fact multiplication by \(V\in L^2\) is infinitesimally operator-bounded with respect to the free Laplacian there, using
\(\|Vu\|_2\le \|V\|_2\|u\|_\infty\le C\|V\|_2\|u''\|_2^{1/4}\|u\|_2^{3/4}\).
The same holds on the full line for \(q(x)=V(|x|)\), and the corresponding operator is bounded from below, also directly from the infinitesimal \(H^1\) form bound on \(\int V|u|^2\). The endpoints at infinity are limit point. For example, for any \(L^2\) solution at fixed nonreal energy, the cutoff energy identity with compact cutoffs equal to one on \([1,R]\), together with this infinitesimal form bound, gives a uniform bound on the derivative in \(L^2(1,R)\). Thus such a solution is in \(H^1\) at infinity, so \(Vu\in L^2\) there and the equation gives \(u''\in L^2\). At the regular finite endpoint it is locally \(H^2\). Two independent \(L^2\) solutions would then give a nonzero Dirichlet solution at nonreal energy, contrary to self-adjointness.

## 2. Exact oddness of the added Weyl term

Let \(m(z)\) be the derivative in the increasing half-line coordinate at zero of the unique half-line \(L^2\) solution \(u_z\) of \((-d^2/dx^2+V-z)u_z=0\) with \(u_z(0)=1\), analytic for \(z\notin\mathbb R\). The free function in this convention is \(m_0(z)=-\sqrt{-z}\), using the square root with positive real part off its cut. The Herglotz representation in Killip–Simon (1.4) and (1) give the difference between these two functions as the unregularized Cauchy transform of \(\eta\) plus a real constant. The constant is zero: \(m(-\kappa^2)+\kappa\to0\) and the Cauchy transform goes to zero there as \(\kappa\to\infty\).

For completeness, the normalization limit can be checked without choosing a complex-ray convention. For large \(\kappa\), construct
\[
 u_{-\kappa^2}=e^{-\kappa x}-(H_D+\kappa^2)^{-1}(Ve^{-\kappa x}).
\]
The resolvent term has \(L^2\) norm \(O(\kappa^{-2})\) and second derivative bounded in \(L^2\), by the preceding graph-norm bound and \(\|Ve^{-\kappa x}\|_2\le\|V\|_2\). Its \(L^\infty\) norm is \(O(\kappa^{-3/2})\) by the same one-dimensional interpolation. In particular \(\|u_{-\kappa^2}\|_\infty\) is bounded. Subtract the free exponential in the equation and use the free Dirichlet Green function for \(-d^2/dx^2+\kappa^2\), whose derivative in the increasing \(x\) direction at \(x=0\) is \(e^{-\kappa y}\). This gives
\[
 m(-\kappa^2)+\kappa=-\int_0^\infty e^{-\kappa y}V(y)u_{-\kappa^2}(y)\,dy=o(1)
\]
by Cauchy–Schwarz.

Thus, for every nonreal \(z\),
\[
 m(z)=m_0(z)+\int_\mathbb R\frac{d\eta(E)}{E-z},
 \qquad
 m(z)+m(-z)=-\sqrt{-z}-\sqrt z\ne 0.
 \tag{2}
\]
The second equality uses exact evenness of \(\eta\), so the added Cauchy transform is odd. Both principal square roots have positive real part for nonreal \(z\), proving nonvanishing.

## 3. Gluing and the spectra

Reflect the negative half-line to \(x>0\). The left restriction of \(A\) then has the sign minus, and the right restriction has sign plus. For any \(z\notin\mathbb R\), first solve the two inhomogeneous equations with zero trace using \((H_D-z)^{-1}\) on the right and \((-H_D-z)^{-1}\) on the reflected left; denote the solutions by \(v_+\) and \(v_-\). The two halves of a full solution must have a common value \(b\) at the origin, so they have the form \(v_++b u_z\) and \(v_-+b u_{-z}\). Each \(u_{\pm z}\) is in \(H^2\): it can be constructed by correcting a smooth compactly supported function equal to one at zero with the corresponding Dirichlet resolvent, as in the preceding paragraph. Matching the first derivatives across the original origin now says
\[
 v_+'(0)+v_-'(0)+b[m(z)+m(-z)]=0 .
\]
The left derivative changes sign under reflection; thus the displayed sum, not a difference, is the matching denominator. By (2) there is a unique bounded linear choice of \(b\) in the right-hand data, since both Dirichlet resolvents are bounded into the graph norm \(H^2\) and the derivative trace is continuous there. This constructs the bounded full resolvent at every nonreal \(z\), not just the absence of point spectrum. Every real value belongs to \(\sigma(A)\): use increasingly long normalized plane-wave packets supported far in the positive half-line for \(\lambda\ge0\), or far in the negative half-line for \(\lambda<0\), with free energy \(|\lambda|\). For packets of length \(L\) the free differential error goes to zero and the potential term is bounded by \(C L^{-1/2}\|q\|_2\).

The definite full-line operator \(T\) has essential spectrum \([0,\infty)\) by relative compactness of an \(L^2\) potential in one dimension. Indeed approximate multiplication by compactly supported \(L^2\) functions in the norm from \(H^2\) to \(L^2\), and use local compactness into the sup norm on the support. The negative Dirichlet eigenvalues \(-a_j\) of \(H_D\) belong to the odd reducing subspace of \(T\), by odd extension of Dirichlet eigenfunctions. Hence their infinite accumulation satisfies the original condition (II), and condition (I) holds with \(p=1\), \(r=\operatorname{sgn}(x)\). Both definite half-lines have essential spectrum \([0,\infty)\) by the same compactness argument. Under reflection, \(H_{0,+}=H_D\) and \(-H_{0,-}=-H_D\) in the notation of the 2024 paper. Their essential intersection is \(\{0\}\). The negative Dirichlet atoms of \(H_D\) and its positive essential interval give no left or right interval of resolvent at zero for \(H_{0,+}\); equivalently all the relevant sides for property (P) in Theorem 3.1(ii) fail (on the left \(-H_{0,-}\) has essential spectrum, on its right positive Dirichlet eigenvalues accumulate). The 2024 Remark 3.5 permits semiboundedness of both half-line operators instead of the pointwise boundedness hypothesis. Thus this example addresses exactly the non-(P) common-edge case asked about after Example 3.2.

Finally, each \(a_j\) is itself an embedded eigenvalue of \(A\), not off-real. On the right take the Dirichlet eigenfunction at \(a_j\) normalized to derivative one (it exists even though this energy is embedded), and on the reflected left take minus the analogous eigenfunction at \(-a_j\). Dirichlet values and physical first derivatives match. The two squared half-line norms are both \(1/w_j\), as given by the Dirichlet spectral atoms, so the eigenvector is Krein-neutral. Reflection gives the eigenvalue \(-a_j\) with the same conclusion.

**Prior scope.** Killip–Simon furnish the exact realizing half-line potential, and the Weyl matching criterion itself is standard. [Behrndt–Katatbeh–Trunk (2008), Theorem 2](https://www.applied.math.tugraz.at/~behrndt/BehrndtKatatbehTrunk08.pdf#page=3) explicitly allows sequences of embedded real eigenvalues as an alternative to nonreal accumulation under their more specialized long-range hypotheses; it does not realize the present all-real cancellation. [Karabash–Trunk (2009)](https://arxiv.org/abs/0707.0865) construct nonreal accumulation, a distinct direction. The decisive feature here is the matched positive embedded and negative discrete atoms in an exact even perturbation of the spectral measure: they disappear from the nonreal interface equation while enforcing the negative definite accumulation and the shared essential edge.
