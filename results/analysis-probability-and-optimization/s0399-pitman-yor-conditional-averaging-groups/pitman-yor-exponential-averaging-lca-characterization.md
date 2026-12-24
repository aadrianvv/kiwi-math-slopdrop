# Universal conditional averaging kernels on locally compact abelian groups

**Theorem.** Let \(G\) be a second-countable locally compact abelian group, and \(\mu\) a Borel probability on \(G\). For a jointly measurable real stationary field \(Y=(Y_x)_{x\in G}\) with \({\mathbb E}|Y_0|<\infty\), let \(M_\mu(Y)=\int_GY_x\,\mu(dx)\). Then
\[
 {\mathbb E}[Y_0\mid M_\mu(Y)]=M_\mu(Y)
 \quad\text{for every such stationary field}
 \tag{1}
\]
if and only if the following describes \(\mu\): there is a compact subgroup \(K\le G\) and a continuous homomorphism \(b:\mathbb R\to G/K\) such that \(\mu\) is the \(K\)-Haar-invariant lift of the law of \(b(E)\) for \(E\sim\operatorname{Exp}(1)\). The zero homomorphism is allowed, giving Haar probability on \(K\). In particular on \(\mathbb R^d\) the possibilities are \(\operatorname{law}(vE)\) for a single fixed \(v\in\mathbb R^d\), including \(v=0\); on \([0,\infty)\subset\mathbb R\) they are exponential laws and \(\delta_0\), without any regularity hypothesis on the input probability.

Only a quadratic and a cubic mixed-moment condition for bounded trigonometric functions on rotating one- and two-dimensional tori are needed for necessity. No assumption of Gaussianity or Markov structure on the tested stationary fields enters sufficiency.

**Exact prior and scope.** [Pemantle–Peres–Pitman–Yor, *Where Did the Brownian Particle Go?*, EJP 6 (2001), Proposition 3.8, pp. 11–12](https://arxiv.org/pdf/math/0404097#page=11) give the positive-real-line classification when \(F\) has a density or is a lattice law. They derive a second-moment consequence and use Puri–Rubin's characterization of the exponential law in their absolutely continuous case. Their Corollary 3.7 credits the exponential averaging identity itself to Pitman and Yor. Here the extra stationary cubic tests give an additive reciprocal phase, remove all density/lattice assumptions, and yield the general LCA classification. We do **not** claim a classification from the weaker Puri–Rubin distributional equation \(|U-V|\overset d=U\) alone. This is a distinct scope from the paper's terminal sampling property and Brownian reconstruction conjectures. Targeted searches for the exact unrestricted conditional-averaging classification found no match. This is a proposed proof, not externally refereed.


**Further prior-art comparison.** [Lau–Radhakrishna Rao, *Integrated Cauchy Functional Equation and Characterizations of the Exponential Law*, §4.4, p. 88](https://www.math.cuhk.edu.hk/~kslau/publication/Integrated%20Cauchy%20Functional%20Equation%20and%20Characterizations%20.pdf#page=17) already treats the exact weaker Puri–Rubin equation in both lattice and nonlattice cases without the original regularity assumptions. Combining their classification with the second-moment reduction and exclusion of nondegenerate discrete candidates in Pemantle–Peres–Pitman–Yor yields the unconditional positive-real-line special case. We do not count that scalar specialization as a new theorem. The distinct result here is the classification on groups, with an independent proof.

## 1. Quadratic and cubic torus tests

Use additive notation for \(G\), and denote the dual group multiplicatively. Write
\[
 \phi(\chi)=\int_G\chi(x)\,\mu(dx),\qquad \chi\in\widehat G .
\]
This is continuous, equals one at the identity character, and \(\phi(\chi^{-1})=\overline{\phi(\chi)}\). Given characters \(\chi_1,\ldots,\chi_d\) for \(d=1,2\), let \(U\) be Haar-uniform on the \(d\)-torus and take the bounded stationary test field \(Y_x=F(U(\chi_1(x),\ldots,\chi_d(x)))\) for a real trigonometric polynomial \(F\). Its averaging is \(TF(U)\), where \(T\) is the corresponding convolution operator on the torus. On the monomial with multi-index \(k\) its multiplier is \(\phi(\chi_1^{k_1}\cdots\chi_d^{k_d})\).

If (1) holds, integrate against the first and the second power of \(TF\) to obtain
\[
 \int(F-TF)(TF)=0,\qquad \int(F-TF)(TF)^2=0 .
\]
The identities can be polarized over real polynomials and then complexified by multilinearity. In the quadratic identity use the two opposite unit modes at \(d=1\). This gives
\[
 \operatorname{Re}\phi(\chi)=|\phi(\chi)|^2 .
 \tag{2}
\]
For arbitrary \(\chi,\eta\), use the three multi-indices \((1,0),(0,1),(-1,-1)\) at \(d=2\) with characters \(\chi,\eta\), respectively. The integral of the product of these three modes is one. The polarized cubic identity is
\[
 \sum_{i=1}^3 (1-z_i)\prod_{j\ne i}z_j=0,\qquad
 (z_1,z_2,z_3)=\big(\phi(\chi),\phi(\eta),\phi((\chi\eta)^{-1})\big).
 \tag{3}
\]
This argument uses real stationary fields; complex modes are used only after polarization.

Set \(H=\{\chi:\phi(\chi)\ne0\}\). It is open and closed under inversion, and (3) shows closure under products: if \(z_1z_2\ne0\) but \(z_3=0\), the only remaining term is \(z_1z_2\), impossible. Thus \(H\) is an open subgroup (and hence also closed). For \(\chi\in H\), (2) says \(\operatorname{Re}(1/\phi(\chi))=1\). Write
\[
 \phi(\chi)=(1+i\psi(\chi))^{-1}\qquad(\chi\in H),
\]
where \(\psi:H\to\mathbb R\) is continuous and satisfies \(\psi(\chi^{-1})=-\psi(\chi)\). Divide (3) by \(z_1z_2z_3\) for \(\chi,\eta\in H\). The result is exactly \(\psi(\chi\eta)=\psi(\chi)+\psi(\eta)\). This proves the asserted spectral structure without moment assumptions on \(\mu\).

## 2. The kernel determined by the spectrum

Use the standard LCA Pontryagin duality, annihilator and Fourier uniqueness theorems (e.g. [Rudin, *Fourier Analysis on Groups*](https://onlinelibrary.wiley.com/doi/book/10.1002/9781118165621)). Set \(K=H^\perp\). Since \(\widehat G/H\) is discrete, \(K\) is compact; \(K^\perp=H\) and the dual of \(H\) is \(G/K\). The characters \(\chi\mapsto e^{-is\psi(\chi)}\) of \(H\) therefore specify \(b(s)\in G/K\). They form a homomorphism in \(s\), continuous in the compact-open topology since \(\psi\) is bounded on each compact set of \(H\). Equivalently
\[
 \chi(b(s))=e^{-is\psi(\chi)}\quad(\chi\in H).
\]
A \(K\)-Haar-invariant lift of the quotient law exists: select a Borel representative in each coset and add an independent Haar \(K\)-point; the resulting law is independent of representative choices. Such a section can, for example, be constructed using a countable basis in a compatible complete metric on \(G\). For a given coset choose recursively the first basis ball of diameter tending to zero with closure inside the previous ball and that meets the coset. The choices are Borel because the quotient map is open; the centers converge to a point of the closed coset. Choose the representative of \(0\) to be \(0\).

For this lift of \(b(E)\), every character outside \(H=K^\perp\) integrates to zero by Haar averaging, and a character in \(H\) integrates to
\[
 \int_0^\infty e^{-s}e^{-is\psi(\chi)}ds=(1+i\psi(\chi))^{-1}.
\]
Fourier uniqueness for finite measures shows that the lift is precisely \(\mu\). On \(\mathbb R^d\) the dual is connected, hence the open subgroup is the whole dual; \(K\) is trivial and every continuous \(b\) is \(b(s)=sv\). This also identifies the claimed one-sided real special case.

## 3. Sufficiency for arbitrary integrable stationary data

Let \(s(\cdot)\) be the quotient section from §2 and \(m_K\) Haar probability. Define the real process
\[
 Z_t=\int_K Y_{s(b(t))+k}\,m_K(dk),\qquad t\in\mathbb R.
\]
It is jointly measurable (set zero when the integral is not finite, a null event for each deterministic \(t\)), integrable, and stationary. Indeed \(s(b(t+h))-s(b(t))-s(b(h))\in K\); the discrepancy is absorbed by Haar integration and a joint shift by \(s(b(h))\) preserves the law. Here and below, invariance of the distributions of these stochastic integrals follows from ordinary finite-dimensional stationarity even without path regularity: approximate each integral by empirical means of independent sample points from its deterministic averaging measure, using the conditional law of large numbers and integrability. In particular
\[
 M_\mu(Y)=\int_0^\infty e^{-t} Z_t\,dt
 \qquad\text{almost surely}.
\]
For each \(k\in K\), shifting \(Y\) by \(k\) leaves \(M_\mu(Y)\) unchanged by \(K\)-invariance of \(\mu\). Thus for bounded Borel \(f\),
\[
 {\mathbb E}[Y_0 f(M_\mu)]={\mathbb E}[Z_0 f(M_\mu)]
\]
by stationarity and averaging over \(k\). It remains to check the scalar exponential averaging identity for \(Z\). For completeness, set \(A_t=e^t\int_t^\infty e^{-u}Z_u\,du\), which has locally absolutely continuous paths and satisfies \(A_t'=A_t-Z_t\) a.e. These assertions follow by integrability and Fubini, ensuring a finite weighted future integral and local integrability on every finite interval. For a smooth bounded-derivative \(F\), stationarity of \((A_t,Z_t)\) and the fundamental theorem of calculus give
\[
 0={\mathbb E}[F(A_1)-F(A_0)]
   ={\mathbb E}[F'(A_0)(A_0-Z_0)] .
\]
Take derivatives \(F'\) that are continuous compactly supported tests, which determine the corresponding finite signed measure of \(A_0\); hence \({\mathbb E}[Z_0\mid A_0]=A_0\). Since \(A_0=M_\mu(Y)\) this proves (1). If the ray is trivial this reduces to Haar averaging alone. This completes both directions.
