# Random-rate Coxeter escape is monotone when wall stabilizers are amenable

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

Let \((W,S)\) be a finitely generated Coxeter system. Measure distance in its usual \(S\)-word metric, independent of the rates. On its right Cayley graph give each unoriented edge \(e\) a rate \(\omega_e\in[0,M]\); the continuous-time walk traverses the edge at that rate. Each rate field law below is invariant under left multiplication by \(W\), but need not be ergodic. Write \(V(P)\) for the expected limiting escape speed when the field has law \(P\).

**Theorem.** Suppose \(P_0,P_1\) have a coupling with \(\omega^{(0)}_e\le\omega^{(1)}_e\) at every edge, not necessarily an invariant coupling. If each Coxeter reflection has amenable centralizer in \(W\), then \(V(P_0)\le V(P_1)\). It suffices more generally that, for each oriented wall stabilizer \(K\), the two laws have *some* \(K\)-invariant ordered coupling; these couplings need not be the same for different walls.

This answers [Lyons–White, *Monotonicity for continuous-time random walks*, Ann. Probab. 51 (2023), Question 2.42, p.1128](https://rdlyons.pages.iu.edu/pdf/major-pub.pdf#page=17) for bounded rates and Coxeter systems with amenable reflection centralizers, in particular free products of finite Coxeter groups and discrete hyperbolic-plane Coxeter reflection groups. We do not assume that a monotone coupling can be made invariant under a nonamenable \(W\), and make no assertion for arbitrary reflection centralizers. The deterministic companion answers the separate Question 2.41 by the Coxeter wall cocycle and the earlier [Erschler–Ozawa harmonic-projection identity](https://arxiv.org/pdf/1609.08585#page=6). In the regular-tree case the comparison also follows from the continuous-time version of the [Carrasco–Lessa–Paquette three-conductance formula, Lemma 2.3](https://alea.impa.br/articles/v18/18-30.pdf#page=6). The new ingredient here is to minimize the random-environment energy independently for each wall orbit, so that only the corresponding stabilizer need preserve the coupling.

## 1. The annealed variational formula

Write \((\tau_g\omega)_{\{x,y\}}=\omega_{\{gx,gy\}}\), so \(\tau_h\tau_g=\tau_{gh}\), and \(c_s(\omega)=\omega_{\{1,s\}}\). Denote the set of oriented halfspaces by \(\mathcal U\): both sides of every Coxeter wall are included. As in [Bożejko–Januszkiewicz–Spatzier, 1988](https://jot.theta.ro/jot/archive/1988-019-001/1988-019-001-004.pdf) and [Lyons–White, §2.1](https://rdlyons.pages.iu.edu/pdf/major-pub.pdf#page=5), the word distance is the number of separating walls. On \(\mathcal H=\ell^2(\mathcal U;\mathbb R)\) take \((\pi_g z)(U)=z(g^{-1}U)\) and
\[
 b(g)(U)=\frac{\mathbf1_U(g)-\mathbf1_U(1)}{\sqrt2}.
\]
This is a cocycle, and \(\|b(g)\|^2=|g|_S\) since each separated wall has two oriented sides.

For a \(W\)-invariant field law \(P\), we claim
\[
 V(P)=\inf_{h\in L^2(P;\mathcal H)}
       \mathbb E_P\sum_{s\in S}c_s(\omega)
                \|b(s)+\pi_s h(\tau_s\omega)-h(\omega)\|^2 .
 \tag{1}
\]
Here are details, including the stationary normalization. The jump rate out of any vertex is at most \(M|S|\). The quenched kernel \(p_t^\omega\) is symmetric in its endpoints and \(p_t^{\tau_g\omega}(1,g^{-1})=p_t^\omega(g,1)\). Hence the probability measure \(P(d\omega)\,p_t^\omega(1,g)\), with counting on \(g\), is invariant under \((\omega,g)\mapsto(\tau_g\omega,g^{-1})\). This follows by translating \(P\) separately for each \(g\), using the displayed identity and symmetry. In particular the environment seen from the walker has stationary law \(P\). The re-rooted path shift is measure preserving by this stationarity and the Markov property. Kingman at integer times yields an almost-sure speed; domination of the jump count by a rate-\(M|S|\) Poisson process gives interpolation between integers and uniform integrability, so the speed expectation is also the limit of \(\mathbb E |X_t|_S/t\). No ergodicity is needed.

On \(L^2(P;\mathcal H)\) set \(T_s h=\pi_s h(\tau_s\omega)\), \(A=\sum_s c_s(I-T_s)\), \(u=\sum_s c_s b(s)\), and \(D=\mathbb E\sum_s c_s\|b(s)\|^2\). For \(s^2=1\) one has \(c_s(\tau_s\omega)=c_s(\omega)\); thus the multiplication by \(c_s\) commutes with the self-adjoint involution \(T_s\). In particular \(A\) is bounded self-adjoint and nonnegative. The semigroup \(K_t h(\omega)=\mathbb E^\omega[\pi_{X_t}h(\tau_{X_t}\omega)]\) has generator \(-A\): with \(B\ge M|S|\) positive, uniformization at rate \(B\) gives one-step operator \(I-A/B\) (including the no-move outcome), and the Poisson series gives \(K_t=e^{-tA}\). The cocycle identity similarly implies for \(m_t(\omega)=\mathbb E^\omega b(X_t)\)
\[
        m_t=\int_0^t e^{-sA}u\,ds .
\]
For example, use \(m_{t+h}=m_h+K_h m_t\), with \(m_h/h\to u\) in \(L^2\) by the uniform rate and bounded cocycle increments.

The derivative of \(\mathbb E\|b(X_t)\|^2\) is \(D+2\mathbb E\langle b(X_t),\pi_{X_t}u(\tau_{X_t}\omega)\rangle=D-2\langle m_t,u\rangle_{L^2(P)}\), where the second equality uses the preceding symmetric change of variables and \(\pi_{g^{-1}}b(g)=-b(g^{-1})\). All derivatives or their integral forms follow from the bounded rates and bounded one-jump cocycle norm. As in the deterministic calculation, averaging in time and using the spectral theorem shows that the speed is \(D-2\|A^{-1/2}u\|^2\), with the spectral inverse off the kernel. The inverse form is finite by nonnegativity of \(\mathbb E\|b(X_t)\|^2/t\). Expanding the energy in (1) gives \(D-4\langle u,h\rangle+2\langle Ah,h\rangle\): the cross term uses \(T_s b(s)=-b(s)\) and invariance of \(c_s\) under the \(s\)-shift. Square completion and \(h=(A+\epsilon I)^{-1}u\) prove (1).

## 2. Disentangling the wall orbits

Fix one representative \(U\) of each \(W\)-orbit of oriented halfspaces, and put \(K=\operatorname{Stab}_W(U)\). Let \(B\subset W\) contain one representative of each right coset \(Kx\). There are only finitely many orbits of oriented halfspaces, since every wall is crossed by an edge that can be translated to an edge incident to the identity. The map \(Kx\mapsto x^{-1}U\) enumerates the orbit of \(U\).

A single orbit's coordinates of \(h\) in (1) are equivalent to a measurable scalar potential \(f^\omega(x)\) such that
\[
 f^{\tau_k\omega}(x)=f^\omega(kx)\quad(k\in K,\ x\in W),
 \qquad
 \sum_{x\in B}\mathbb E|f^\omega(x)-\mathbf1_U(x)|^2<\infty .
 \tag{2}
\]
Indeed the conversion is \(f^\omega(x)=\mathbf1_U(x)+\sqrt2\,h(\tau_x\omega)(x^{-1}U)\). Conversely for \(x\in B\) define \(h(\omega)(x^{-1}U)=(f^{\tau_{x^{-1}}\omega}(x)-\mathbf1_U(x))/\sqrt2\), and (2) verifies the inverse at arbitrary \(x\in W\). The square summability is equivalent by invariance of \(P\) under each \(\tau_x\). There are only countably many coordinates and equivariance conditions, so almost-sure versions pose no compatibility issue.

For \(H=x^{-1}U\), the \(H\)-coordinate of the jump correction in (1) is \(1/\sqrt2\) times \(f^{\tau_{x^{-1}}\omega}(xs)-f^{\tau_{x^{-1}}\omega}(x)\). Translating \(P\) by \(x^{-1}\) moves \(c_s\) to the rate of \(\{x,xs\}\), and gives exactly
\[
       V(P)=\tfrac12\sum_{U}
          \inf_{f\ {\rm satisfying}\ (2)}
             \ \sum_{x\in B,\,s\in S}\mathbb E_P
                    \omega_{\{x,xs\}}\,|f^\omega(xs)-f^\omega(x)|^2 .
 \tag{3}
\]
Each sum counts directed arcs at the indicated transversal; no convention about a fundamental domain for unoriented edges is used. The \(1/2\) is from the halfspace cocycle normalization. The infima separate because the energy is a sum in the orthogonal coordinate orbits and there are finitely many. They are finite; for instance \(f=\mathbf1_U\) costs only at the finitely many orbits of wall-crossing directed edges. Indeed an edge \(x\to xs\) crosses the wall of reflection \(a\) exactly when \(x s x^{-1}=a\). For fixed \(s\), the possible \(x\)'s form one right coset of \(C_W(a)\), when nonempty. That centralizer preserves the unoriented wall, with the oriented stabilizer \(K\) of index at most two. These are the usual wall/reflection facts ([Lyons–White, Corollary 2.2 and Lemma 2.5](https://rdlyons.pages.iu.edu/pdf/major-pub.pdf#page=5)).

## 3. Comparison with one coupling per orbit

For a fixed \(U\), assume \(\Lambda\) is a \(K\)-invariant ordered coupling of \(P_0,P_1\). The infimum for either field \(i\) in the summand of (3) is unchanged if it is taken over scalar potentials depending on both coupled fields, with (2) interpreted on the joint probability space. One inequality is immediate by lifting potentials from their marginal. For the other, if \(f\) is a joint potential, set \(\widehat f(\omega^{(i)},x)=\mathbb E_\Lambda[f(x)\mid\omega^{(i)}]\). Invariance of \(\Lambda\) under \(K\) makes conditional expectation commute with every \(K\)-shift, so \(\widehat f\) is \(K\)-equivariant. Jensen preserves the summability in (2) and decreases each energy term because the rate in the \(i\)-th energy is measurable in \(\omega^{(i)}\). Thus both marginal infima are indeed infima on the *same* joint admissible class. Pointwise rate order there gives the ordering of these two infima, with no stationarity assumption on the joining outside \(K\).

Now if \(K\) is amenable, start from the given ordered coupling and average its translates along a right Følner sequence in \(K\). The spaces of bounded edge fields are compact metrizable products; the set of ordered pairs is closed and the two invariant marginals are unchanged by averaging. Any weak limit therefore gives the desired \(K\)-invariant ordered coupling (the right Følner convention accounts for \(\tau_h\tau_g=\tau_{gh}\)). This is done separately for each orbit. Adding the resulting inequalities in (3) proves the theorem. An invariant joining for all of \(W\), if one is given, works for arbitrary Coxeter groups by the same argument; it is not required in the stated amenable-centralizer case.

For a free product of finite Coxeter groups with their natural union of generators, the centralizer of a reflection is conjugate to its centralizer in one finite factor, by the reduced word rule. For a discrete hyperbolic-plane Coxeter reflection group, the stabilizer of a reflecting geodesic restricts to a discrete subgroup of its isometry group, with kernel of order at most two: an isometry fixing the geodesic pointwise is either the identity or its reflection. Thus the stabilizer and its subgroups are virtually cyclic (possibly finite), in particular amenable. These examples include non-tree Cayley graphs, such as the hyperbolic triangle group illustrated in Lyons–White, Figure 1. \(\square\)

## Earlier methods and independent overlapping work

Erschler–Ozawa (2018) already give the deterministic harmonic cocycle method. Satori Komeiji independently posted the deterministic Coxeter speed concavity and Lean formalization on [Hexagon 2612.05099v1](https://hexagonmath.org/pdf/2612.05099v1), December 20, 2026, following the dated December 18 campaign draft. No priority claim is made for the deterministic formula. Here the distinct result is the random-field bounded-rate monotonicity under amenable reflection centralizers (or stabilizer-invariant ordered couplings).
