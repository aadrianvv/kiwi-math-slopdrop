# Arithmetic separation and failure of the maximum principle for Maz’ya’s Fourier potentials

Research draft, 18 December 2026. Use the Fourier convention \(\widehat f(\xi)=\int e^{-2\pi i x\cdot \xi}f(x)\,dx\). For \(1<p<\infty\) write \(q=p/(p-1)\) and
\[
 C_p(K)=\inf\{\|\widehat u\|_p:u\in C_c^\infty(\mathbb R^d),\ u\text{ real},\ u|_K\ge1\}.
\]
This is [Maz’ya’s 2018 Problem 21, §4.8, p. 13](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=13). The problem asks for geometric estimates and a theory of Fourier potentials, taking classical nonlinear potentials as a guide. The printed Fourier multiplier is \(|\widehat\mu|^{1/(p-1)}\widehat\mu\), of degree \(q\) in \(\widehat\mu\). This is distinct from the degree-\((q-1)\) variational multiplier \(|\widehat\mu|^{q-2}\widehat\mu\) obtained by differentiating the dual \(q\)-energy. We treat both, without assuming a typo.

**Theorems.** Fix \(d\ge1\).
1. For a union of \(s\) congruent closed balls of radius \(R>0\) with pairwise disjoint interiors,
   \[
   R^{d/q}s^{\min(1/q,1/2)}
   \ \lesssim_{p,d}\ C_p(K)\ \lesssim_{p,d}\
   R^{d/q}s^{\max(1/q,1/2)} .
   \tag{1}
   \]
   Both orders are sharp, even with arbitrarily large distances between balls. For every \(p\ne2\), there are pairs of such unions with the same number and size of balls and the **same convex hull**, whose capacities differ by arbitrarily large factors. The phenomenon persists when all centers are collinear. An exact infinite-separation formula in terms of torus Fourier energy is given below.
2. Let \(\mu\) be the (probability) equilibrium for \(C_p(K)\), minimizing \(\int|\widehat\mu|^q\). For \(\beta>0\) set
   \[
       V_\beta^\mu=\mathcal F^{-1}(|\widehat\mu|^{\beta-1}\widehat\mu),
       \qquad D_\beta(\mu)=\int|\widehat\mu|^{\beta+1}
   \tag{2}
   \]
   in the two cases \(\beta=q,q-1\). For every \(1<p<\infty\), every \(M>0\), and \(K\) a suitable finite union of congruent balls, the printed potential \(V_q^\mu\) has a value \(>M D_q(\mu)\) outside \(K\). This potential is continuous, and \(D_q(\mu)=\int V_q^\mu\,d\mu\). If \(1<p<2\), the variational potential \(V_{q-1}^\mu\) has essential supremum \(> M D_{q-1}(\mu)\) outside \(K\). If \(2<p<\infty\), it instead takes an arbitrarily negative normalized value on a nonnegative smooth probability test supported outside \(K\); no positivity even in the distribution sense is automatic. In these statements \(D_{q-1}\) is the equilibrium pairing, defined on measures by Fourier duality. The quantitative examples give order \(\sqrt{s}\) normalized violations for the relevant sign. The variational \(p=2\) potential is the equilibrium measure density and has neither phenomenon.
3. For every \(1<p<2\) there are disjoint compacts \(K,E\) at positive distance, with \(|E|>0\), such that the unique equilibrium remains unchanged upon adding \(E\): \(C_p(K\cup E)=C_p(K)\). One can require \(V_{q-1}^{\mu}>M D_{q-1}(\mu)\) on \(E\) in a specified representative. In particular \(C_p(E)>0\), and the failure of strict monotonicity is not a zero-capacity exception.

This is a partial on the broad Problem 21, not a classification of capacities for arbitrary compacts. [León–Vergara, arXiv:2610.20800, §§2–5](https://arxiv.org/html/2610.20800) already study the same capacity, including weights, Frostman/decay geometric inequalities and the elementary dual testing bound; they do not state a separated-component formula or an equilibrium maximum-principle obstruction. Maz’ya’s list cites [Havin–Maz’ya’s nonlinear potential theory](https://www.mathnet.ru/links/1391f59ae91785df6118983317d2a3ad/rm5140_eng.pdf) for the classical analogy, not a theorem about the Fourier-side operator here. Targeted checks of Fourier capacity/maximum principle, separated supports, and the Davis catalogue found no exact overlap. We claim neither novelty of the general duality argument nor priority certification.

## 1. Duality and normalization

For any compact \(K\) that admits a positive probability measure of finite Fourier \(q\)-energy,
\[
 C_p(K)=\left(\min_{\mu\in\mathcal P(K)}\int|\widehat\mu|^q\right)^{-1/q}.
 \tag{3}
\]
The minimizer exists and is unique. All finite unions of balls below admit a smooth probability density and satisfy the hypothesis. The direct inequality \(C_p(K)\ge\|\widehat\mu\|_q^{-1}\) follows by Hölder. For completeness, fix \(0<c<C_p(K)\) and consider the closure in real \(C(K)\) of
\[
 \{u|_K-v:\ \|\widehat u\|_p\le c,\ u\in C_c^\infty\text{ real},\ v\in C(K),\ v\ge0\}.
\]
The constant 1 is outside this closed convex set: a sup-norm \(\epsilon\)-approximation would yield \(u/(1-\epsilon)\) admissible with norm \(<C_p(K)\) for sufficiently small \(\epsilon\). Strict separation gives a positive functional (the negative cone is in the set); normalize its representing measure to a probability \(\mu\). Separation gives
\[
 \left|\int u\,d\mu\right|\le D\|\widehat u\|_p,\qquad D<1/c.
\]
The same bound holds for complex tests by multiplying by a phase and taking the real part, which does not increase the Fourier norm. Fourier transforms of compactly supported smooth tests are dense in \(L^p\): approximate first by Schwartz functions and then cut off the inverse transforms in the Schwartz topology. The \(L^p\) dual representative must agree with \(\overline{\widehat\mu}\) in the integrated pairing, by Fourier inversion on tests and the same Schwartz cutoff. Thus \(\|\widehat\mu\|_q<1/c\), and \(c\uparrow C_p(K)\) gives (3). Weak compactness and Fatou give existence; strict convexity of the \(q\)-energy and Fourier injectivity give uniqueness. The minimum is positive, also from the finite norm of one admissible test.

By \(|\widehat\mu|\le1\), both denominators in (2) are finite and positive, and \(V_q^\mu\) is continuous and bounded, being the inverse of an \(L^1\) multiplier. Fubini gives its asserted average. For \(V_{q-1}^\mu\), its multiplier is in \(L^p\), and for \(q\ge2\) Hausdorff–Young also represents \(V_{q-1}^\mu\) by a real \(L^q\) function. Either \(D_\beta\) is the limit of \(\int(V_\beta^\mu*\rho_\epsilon)\,d\mu\) for an even nonnegative smooth compactly supported approximate identity \(\rho_\epsilon\), by the integrable Fourier pairing. For any other probability \(\eta\) of finite \(q\)-energy on \(K\), first variation of (3) gives
\[
 \mathcal B(\mu,\eta):=\operatorname{Re}\int |\widehat\mu|^{q-2}\widehat\mu\,
             \overline{\widehat\eta}\ \ge\ \mathcal B(\mu,\mu)=D_{q-1}(\mu).
 \tag{4}
\]
The same pairing is the limit of \(\int (V_{q-1}^\mu*\rho_\epsilon)\,d\eta\). Conversely (4) for all such probabilities suffices for minimality by convexity, on any specified compact containing \(\operatorname{supp}\mu\).

## 2. A two-scale separation formula

Write \(B=\overline{B(0,1)}\) and \(e\) for the first coordinate unit vector in \(\mathbb R^d\). Let \(A\subset\mathbb Z^r\) be finite, with distinct elements, and \(b\in\mathbb R^r\) have rationally independent coordinates. Set \(K_L=\bigcup_{a\in A}(L(b\cdot a)e+B)\), \(L\to\infty\); the balls are disjoint for large \(L\). Any probability on \(K_L\) comes from an array \(\eta=(\eta_a)\) of nonnegative measures on \(B\) summing in total mass to one. Define
\[
 F_\eta(\xi,z)=\sum_{a\in A}\widehat{\eta_a}(\xi)z^a,\qquad
 z_L(\xi)=(e^{-2\pi i L b_j\xi_1})_{j=1}^r,\qquad
 \overline{\mathcal E}_q(\eta)=\int_{\mathbb R^d}\int_{\mathbb T^r}|F_\eta(\xi,z)|^q\,dz\,d\xi .
\]
Here and below, torus measure is Haar probability. The actual Fourier transform is \(F_\eta(\xi,z_L(\xi))\). Then
\[
 \lim_{L\to\infty} C_p(K_L)
     =\left(\min_\eta \overline{\mathcal E}_q(\eta)\right)^{-1/q},
 \tag{5}
\]
and the equilibrium arrays converge weakly to the unique minimizing array \(\eta_*\). If \(A\) has a transitive group of permutations induced by lattice automorphisms, \(\eta_{*,a}=\nu/|A|\) for every \(a\), where \(\nu\) is the equilibrium probability on \(B\). In particular,
\[
     \lim_{L\to\infty} C_p(K_L)
       =\frac{|A|}{\|\sum_{a\in A}z^a\|_{L^q(\mathbb T^r)}}\,C_p(B)
       \qquad\text{under this symmetry}.
 \tag{6}
\]

Here are the details, including control on moving equilibria. For any continuous function \(\Psi(\xi,z)\) compactly supported in \(\xi\), integration of \(\Psi(\xi,z_L(\xi))\) tends to integration over \(d\xi\,dz\). Approximate by finite torus trigonometric sums with continuous compactly supported coefficients. Each nonconstant frequency \(h\in\mathbb Z^r\) contributes a Fourier integral at \(L(b\cdot h)e\); it tends to zero by the Riemann–Lebesgue lemma because \(b\cdot h\ne0\). If arrays \(\eta_L\) converge weakly component by component on \(B\), their transforms converge locally uniformly in \(\xi\) (pointwise convergence and a uniform Lipschitz bound from bounded supports). The same averaging therefore applies locally to continuous expressions in \(F_{\eta_L}\) and their limiting versions with \(F_\eta\).

The mixed energy is weakly lower semicontinuous by Fatou; some arrays have finite energy (use smooth densities); it is strictly convex on finite-energy arrays, since equality would give coincident \(F\)'s almost everywhere, hence coincident Fourier coefficients \(\widehat\eta_a\) and coincident measures. Minimization over compact arrays gives \(\eta_*\). Its energy is positive also quantitatively, since some component has mass \(\ge1/|A|\) and its transform, an individual torus Fourier coefficient, has a uniform local lower bound near \(\xi=0\). For a fixed finite-energy array, each \(\widehat{\eta_a}\in L^q\), by Jensen on its torus Fourier coefficient. The bound \(|F_\eta|\le\sum_a|\widehat{\eta_a}|\) therefore gives an integrable majorant for its \(q\)th power independent of \(L,z\). The fixed array \(\eta_*\) gives the limit superior bound for the minimal actual energy. For any weak subsequential limit of actual minimizing arrays, local convergence and nonnegative increasing frequency cutoffs give the mixed energy of that limit as a lower bound on the limit inferior. This proves convergence of minimal energies, and uniqueness proves convergence of all minimizing arrays. In addition it proves uniform Fourier-tail tightness for equilibria \(\mu_L\):
\[
  \lim_{R\to\infty}\limsup_{L\to\infty}
      \int_{|\xi|>R}|\widehat\mu_L(\xi)|^q\,d\xi=0 .
 \tag{7}
\]
Indeed subtract the convergent energy with a compactly supported frequency cutoff equal to one on a smaller ball from the convergent total energy, and then exhaust the frequency space. The symmetry in (6) follows from torus Haar invariance and uniqueness of \(\eta_*\); inserting its common profile reduces minimization to (3) on \(B\).

## 3. Exterior potentials and exact saturation

Take \(A=\{e_i-e_j:1\le i,j\le N,\ i\ne j\}\subset\mathbb Z^N\), \(s=N(N-1)\). The coordinate-permutation group is transitive on \(A\), and
\[
 P_N(z)=\sum_{a\in A}z^a=\Big|\sum_{j=1}^Nz_j\Big|^2-N
\]
is real. Let \(\mu_L\) be the equilibrium of \(K_L\) for this \(A\); fix \(N\) first. For either \(\beta=q,q-1\), and a real smooth compactly supported function \(\phi\), (5)–(7) give
\[
 \begin{split}
 \lim_{L\to\infty}\langle V_\beta^{\mu_L},\phi\rangle
  &=s^{-\beta} S_{\beta,N}\,
       \operatorname{Re}\int |\widehat\nu|^{\beta-1}\widehat\nu\,\overline{\widehat\phi},\\
 \lim_{L\to\infty}D_\beta(\mu_L)
  &=s^{-(\beta+1)} M_{\beta+1,N}\int|\widehat\nu|^{\beta+1},\\
 S_{\beta,N}&=\int_{\mathbb T^N}|P_N|^{\beta-1}P_N,\qquad
 M_{\gamma,N}=\int_{\mathbb T^N}|P_N|^\gamma .
 \end{split}
 \tag{8}
\]
To check these limit passages: locally average the continuous nonlinear multiplier (zero at zero, since \(\beta>0\)). The Fourier test tails for \(\beta=q-1\) vanish by Hölder and \(\widehat\phi\in L^q\); for \(\beta=q\), the \(q\)-energy is bounded and \(\widehat\phi\) vanishes at infinity. The denominator tails follow from (7) and \(|\widehat\mu_L|\le1\). The mixed limits have the same tail bounds. The multipliers factor on the limiting array since \(F_{\eta_*}=\widehat\nu\,P_N/s\).

With \(z_j\) independent and uniform on the circle, the bivariate central limit theorem gives \(P_N/N\Rightarrow X-1\), for \(X\) exponential with mean one. All fixed moments converge: for each integer \(k\), expanding the product and matching multisets gives \(\mathbb E|\sum_jz_j|^{2k}\le k!N^k\), hence uniform integrability of each fixed power of \(P_N/N\). Consequently \(M_{\gamma,N}/N^\gamma\to \mathbb E|X-1|^\gamma>0\), and
\[
 \lim_{N\to\infty}\frac{S_{\beta,N}}{N^\beta}
 =\mathbb E(|X-1|^{\beta-1}(X-1))
 =e^{-1}\left(\Gamma(\beta+1)-\int_0^1 u^\beta e^u\,du\right).
 \tag{9}
\]
This constant is positive for \(\beta>1\) and negative for \(0<\beta<1\). Indeed \(\Gamma(\beta+1)=\mathbb E X^\beta\) lies strictly on the corresponding side of one by strict Jensen, and \(\int_0^1u e^u\,du=1\) with the second integral on the opposite side.

Choose \(\phi=\nu*\rho_\epsilon\) with an even nonnegative \(C_c^\infty\) probability mollifier supported in a small ball about the origin. For sufficiently small fixed \(\epsilon\) the integral in the first line of (8) is at least half \(\int|\widehat\nu|^{\beta+1}\), for either \(\beta\); this follows by dominated convergence from \(\widehat{\rho_\epsilon}\to1\). The test \(\phi\) is itself a nonnegative smooth probability density, supported in \(2B\), which is disjoint from \(K_L\) for all sufficiently large \(L\) since \(b\cdot a\ne0\) for every \(a\in A\). From (8) the normalized test value tends, at fixed \(N\), to
\[
 s\,\frac{S_{\beta,N}}{M_{\beta+1,N}}\,
       \frac{\operatorname{Re}\int |\widehat\nu|^{\beta-1}\widehat\nu\,\overline{\widehat\phi}}
            {\int|\widehat\nu|^{\beta+1}} .
\]
By (9) this is of order \(s/N\asymp N\) with the indicated sign for every \(\beta\ne1\). For \(\beta=q\) this always gives a large positive exterior value of the continuous potential. For \(\beta=q-1>1\) its large positive average forces a large essential supremum in the support of \(\phi\); for \(\beta=q-1<1\) the negative average itself is the claimed distributional statement. At \(p=2\), \(\mu\) on a positive-volume \(K\) is just its normalized Lebesgue measure, and \(V_1^\mu\) is its density.

For exact saturation, fix \(p<2\) and choose the above \(K=K_L\) so that \(V=V_{q-1}^{\mu_L}\) exceeds \(A D_{q-1}(\mu_L)\) on a positive-measure subset of \(2B\), for \(A>\max(1,M)\). Set \(\mu=\mu_L\). At Lebesgue points \(V*\rho_{\epsilon_j}\to V\) for any \(\epsilon_j\downarrow0\); by Egorov and inner regularity choose a positive-measure compact \(E\) in this subset on which the convergence is uniform and the chosen representative of \(V\) exceeds that threshold. Let \(\eta\) be any finite-\(q\)-energy probability on \(K\cup E\). Its restrictions to both pieces have finite energy: since the pieces are compact and separated, either restriction is multiplication by a smooth cutoff, giving Fourier convolution with a Schwartz function. This observation does not require an \(L^q\) majorant property for positive submeasures. The normalized restriction to \(K\) (if nonzero) has pairing with \(\mu\) at least \(D_{q-1}(\mu)\) by (4). The normalized restriction to \(E\) has pairing at least \(A D_{q-1}(\mu)\) by uniform convergence and the Fourier pairing identity. Combining with their masses proves (4) on the enlarged compact, so \(\mu\) is still its unique minimizer by convexity. Finally \(E\) admits a positive probability of finite \(q\)-energy, its normalized indicator density (Fourier bounded and in \(L^2\), so in \(L^q\) since \(q>2\)). Equation (3) proves all stated capacities.

## 4. Sharp geometric orders on separated balls

Scaling reduces (1) to \(R=1\). For \(p<2\) the lower bound follows from inverse Hausdorff–Young, \(\|\widehat u\|_p\ge\|u\|_q\ge |K|^{1/q}\). For \(p>2\) the upper bound follows from forward Hausdorff–Young with a trial function \(u\) the sum of translates about all centers of a fixed nonnegative smooth bump \(\psi\ge1\) on \(B\), supported in \(2B\). Those translates have overlap bounded only by \(d\) by separation, so \(\|\widehat u\|_p\le\|u\|_q\lesssim s^{1/q}\).

Here is one estimate for both square-root bounds. For any fixed Schwartz \(f\), exponent \(1<r<2\), and centers \(a_j\) separated by at least two, put \(S(\xi)=\sum_j e^{-2\pi i a_j\cdot\xi}\). Choose \(w(\xi)=C(1+|\xi|^2)^{-k}\ge|\widehat f(\xi)|^r\) with \(k>d+1\). Its inverse transform decays as \(O((1+|x|)^{-d-1})\) by repeated integration by parts. By separation, the row sums \(\sum_j|\check w(a_j-a_i)|\) are uniformly bounded (pack disjoint unit balls in each dyadic annulus). Hence
\[
 \|\widehat f S\|_r^r
   \le \left(\int w\right)^{1-r/2}
           \left(\int w|S|^2\right)^{r/2}
   \lesssim_{f,r,d}s^{r/2}.
\]
For \(p<2\) apply this with \(r=p\) to the above admissible bump sum. For \(p>2\) apply it with \(r=q\) and \(f\) a smooth probability density inside \(B\); the equally weighted translates give a trial probability on \(K\) with \(\|\widehat\mu\|_q\lesssim s^{-1/2}\), giving the lower bound by (3). The \(p=2\) value is \(\sqrt{|K|}\) by Plancherel and ordinary smooth approximation of the indicator from above.

The root-system configurations of §3 attain order \(\sqrt{s}\) by (6) and \(M_{q,N}\asymp N^q\), for each large \(N\) and \(L\) sufficiently large depending on \(N\). An arithmetic progression of \(s\) centers with spacing \(T\) attains order \(s^{1/q}\), for \(T\) sufficiently large depending on \(s\). For a fixed smooth bump or density the Fourier multiplier of the sum of translates is the Dirichlet sum \(D_s(e^{-2\pi i T\xi_1})=\sum_{j=0}^{s-1}e^{-2\pi i jT\xi_1}\). By the one-torus version of averaging above, its \(L^r\) norm with the indicated fixed Fourier weight tends to the product of the test profile's Fourier norm and \(\|D_s\|_{L^r(\mathbb T)}\). For every \(r>1\) the latter is \(\lesssim_r s^{1-1/r}\), by integrating the elementary bound \(\min(s,C/\operatorname{dist}(t,2\pi\mathbb Z))\). The admissible bump sum with \(r=p\) gives \(C_p\lesssim s^{1/q}\); the trial probability, using \(r=q\) and dividing by \(s\), gives \(C_p\gtrsim s^{1/q}\). Each estimate uses a fixed smooth profile, and \(T\) can be made large for both simultaneously.

To match convex hulls, use the two extreme centers of the root-system union as the endpoints of the arithmetic progression of the same \(s\) unit balls, along their common line. The convex hull of either union is exactly that segment plus \(B\). Their gaps both tend to infinity as \(L\to\infty\) for fixed \(N\), so all stated estimates can be imposed simultaneously before sending \(N\to\infty\). Their capacities differ by order \(s^{|1/2-1/q|}\), in the appropriate direction. This rules out controlling capacity up to uniform factors by those pure size data even for very well separated congruent components; it is not a no-go claim for geometric estimates that include the arithmetic placement of components.
