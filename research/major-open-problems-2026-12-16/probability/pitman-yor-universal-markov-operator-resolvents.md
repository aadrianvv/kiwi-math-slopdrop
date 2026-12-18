# Markov operators with universal conditional averaging are flow resolvents

Same-package abstract companion to the locally compact group classification. Let \((\Omega,\mathcal F,\mathbb P)\) be a probability space and \(T:L^\infty\to L^\infty\) positive, linear, and unital. Then
\[
 \mathbb E[f\mid Tf]=Tf\quad\text{for every bounded real }f
\tag{1}
\]
if and only if there exist a sub-\(\sigma\)-field \(\mathcal F_0\) and a strongly continuous semigroup \(U_t\), \(t\ge0\), of measure-preserving unital algebra endomorphisms of \(L^\infty(\mathcal F_0)\) (strong continuity is in \(L^2\)) such that
\[
  Tf=\int_0^\infty e^{-t}\,U_t\,\mathbb E[f\mid\mathcal F_0]\,dt .
\tag{2}
\]
Endomorphism means preservation of constants, positivity, and products, not invertibility or a promised jointly measurable point-action model. This is an operator-level form of the universal averaging theme in [Pemantle–Peres–Pitman–Yor 2001, Proposition 3.8](https://arxiv.org/pdf/math/0404097#page=11), not another independent resolution of that same original question.

**Necessity.** Taking means in (1) gives preservation of integrals. Positivity, unitality and Jensen then extend \(T\) to a contraction on \(L^2\). By truncating the input \(f\), (1) gives
\[
 \mathbb E[(f-Tf)H(Tf)]=0 \quad(f\in L^2\text{ real},\ H(0)=0,\ H\text{ Lipschitz}).
\tag{3}
\]
The operator argument in §§1 and 3 of the accompanying locally compact group proof now applies verbatim with no group or Poisson tests: \(2T-I\) is an isometry, \(\ker T=\ker T^*\), and \(\mathcal H=\overline{\operatorname{Ran}T}=(\ker T)^\perp\) is stable under all real Lipschitz scalar functions vanishing at zero, by replacing \(f\) with \(f+h\) for \(h\in\ker T\) in (3). The orthogonal projection \(P\) onto \(\mathcal H\) is sub-Markov by truncation. The reciprocal \(D=T^{-1}-I\) on \(T\mathcal H\) generates the \(L^2\)-isometric strongly continuous semigroup \(U_t=\exp(-tD)\) with \(U_tP\) sub-Markov (use the positive contraction resolvents and their Yosida approximations there). That proof also gives \(T=\int_0^\infty e^{-t}U_tP\,dt\).

Here \(1\in\mathcal H\). In the probability setting the subspace is exactly a factor: define \(\mathcal F_0\) modulo null sets by \(1_A\in\mathcal H\). Complements use \(1\), intersections follow from the lattice operation \(\min(x,y)=(x+y-|x-y|)/2\), and countable unions follow by \(L^2\) limits. For any real \(u\in\mathcal H\), approximate each level indicator \(1_{\{u>a\}}\) by bounded Lipschitz functions of \(u-a\), subtracting their values at zero and adding constants when needed. This shows \(\mathcal H\subset L^2(\mathcal F_0)\), and simple functions give the reverse. Hence \(P=\mathbb E[\,\cdot\mid\mathcal F_0]\).

Since \(D1=0\), \(U_t1=1\). Its isometry gives \(U_t^*1=U_t^*U_t1=1\), so \(U_t\) preserves means. For bounded real \(u\), \((U_tu)^2\le U_t(u^2)\) by Jensen. Their equal integrals force equality, and polarization gives multiplication. This argument is the standard identification of a doubly stochastic isometry as multiplicative; compare [Kim, *Uniform approximation of doubly stochastic operators*, Pacific J. Math. 26 (1968), Lemma 1.1](https://msp.org/pjm/1968/26-3/pjm-v26-n3-p11-p.pdf#page=4) for the point-map version on the interval.

**Sufficiency.** Suppose (2) holds. For bounded real \(f\), put \(a=Pf\), \(u=Tf\). The resolvent integral directly gives the derivative
\[
 \frac{U_hu-u}{h}
 =\frac{e^h-1}{h}u-\frac{e^h}{h}\int_0^h e^{-s}U_s a\,ds
 \longrightarrow u-a\quad\text{in }L^2 .
\]
For a \(C^2\) scalar \(F\) with compactly supported smooth derivative, positivity, unitality, and multiplication give \(F(U_hu)=U_hF(u)\) by uniform polynomial approximation on the bounded range. Thus \(\mathbb EF(U_hu)=\mathbb EF(u)\). Taylor's error after division by \(h\) is \(O(\|U_hu-u\|_2^2/h)=O(h)\), so differentiating at zero gives \(\mathbb E[F'(u)(a-u)]=0\). Replacing \(a\) by \(f\) in this expectation is valid because \(u\) is \(\mathcal F_0\)-measurable. Smooth compactly supported derivatives determine the corresponding finite signed measure, proving (1).

**Two concrete distinctions.** On a purely atomic probability factor the continuous semigroup is trivial: for an atom \(A\) of positive mass, \(U_t1_A\) is an indicator of that same mass. For \(t>0\) sufficiently small, its \(L^2\) distance to \(1_A\) is less than \(\sqrt{\mathbb P(A)}\), forcing it to contain \(A\) up to null sets and then equal it. Split arbitrary \(t\) into small equal subintervals. A factor of a purely atomic probability space is purely atomic, so in that case exactly conditional expectations satisfy (1). At the opposite extreme, on one-sided rate-one Poisson configurations, the shift that discards points before \(t\) and translates the future to zero induces a measure-preserving \(U_t\). It is strongly continuous by cylinder-count approximation (the probability of a changed count is bounded by the lengths of finitely many symmetric differences of shifted intervals), but is not onto for \(t>0\), since the past count is nondegenerate and independent of the retained future. Thus a semigroup rather than a group is necessary abstractly; reversibility of the locally compact group result really uses the coset geometry.