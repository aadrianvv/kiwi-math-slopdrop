# Every finitely observable invariant of irrational rotations is constant

**Original question.** [Gutman–Hochman, *On processes which cannot be distinguished by finite observation*, Israel J. Math. 164 (2008), 265–284, §5, first question](https://arxiv.org/pdf/math/0608310#page=19) asks whether every finitely observable scheme for the class of irrational rotations is constant. Their Lemma 4.5 and Theorem 4.6 prove measurability of the angle-parameter function and constancy outside a Lebesgue-null set; this already rules out a complete finitely observable invariant, but leaves the stated all-angles question. [Hochman's problem list, p. 2](https://math.huji.ac.il/~mhochman/problems/estimation-from-samples.pdf#page=2) repeats the question. The proof below strengthens measurable to Baire class one and removes the exceptional set. Focused searches around the paper, both formulations of the question, and Baire-class or all-angles arguments did not locate the full conclusion.

**Theorem.** Fix \(d\ge1\). In the class of all finite-valued stationary processes obtained from generating partitions of ergodic translations on \(\mathbb T^d\) with Haar measure, every finitely observable isomorphism invariant is constant. In particular the first question of Gutman–Hochman §5 has an affirmative answer. Here finite observability is their convergence-in-probability notion, and all generating presentations of each system are allowed. This is not a claim about an estimator restricted to a prescribed regular coding.

## Proof

Write
\[
 P_d=\{\alpha\in\mathbb T^d:
           k\cdot\alpha\notin\mathbb Z\text{ for every }0\ne k\in\mathbb Z^d\}.
\]
It is a nonempty \(G_\delta\) in the compact metrizable torus, hence Polish. Exactly those parameters give an ergodic translation; equivalently their orbits \((n\alpha)_{n\ge1}\) are dense. For \(\alpha\in P_d\), let \(T_\alpha:x\mapsto x+\alpha\).

Let \(J\) be finitely observable by a scheme \(s_n\) valued in a metric space. We may compose with any bounded continuous real-valued function \(h\) on that space. If \(J\) had two distinct values, some such \(h\) would distinguish them, for example truncated distance to one of the two points. We prove \(F(\alpha):=h(J(T_\alpha))\) constant.

**Continuous finite-name laws.** Use the same \(2^d\)-atom partition for every parameter: record in each coordinate whether the point is in \([0,1/2)\) or \([1/2,1)\). The partition generates \(T_\alpha\) for every \(\alpha\in P_d\). Indeed if \(x\ne y\), there is a coordinate with a nonzero shift from \(x\) to \(y\); there is then an open interval of points whose two statuses differ strictly away from the interval endpoints. The orbit of that coordinate is dense, so the two points differ in some positive-time symbol. The Borel itinerary map is thus injective between standard Borel spaces, and generates the Borel sigma field (or one can use that the translated half-interval endpoints are dense in every coordinate).

Denote its name by \(X_i^\alpha(x)\). For fixed \(n\), the law of \((X_0^\alpha,\ldots,X_{n-1}^\alpha)\) is continuous in \(\alpha\) in total variation. Couple two parameters by the same Haar-distributed \(x\). The probability that coordinate \(\ell\) at time \(i\) differs is the measure of the symmetric difference of two halves translated by \(i\alpha_\ell\) and \(i\beta_\ell\), at most \(2\|i(\alpha_\ell-\beta_\ell)\|_{\mathbb T}\). The finite union bound tends to zero as \(\beta\to\alpha\). Therefore
\[
 F_n(\alpha):=\mathbb E_x\big[h(s_n(X_0^\alpha(x),\ldots,X_{n-1}^\alpha(x)))\big]
\]
is continuous. Finite observability for this generating presentation and boundedness of \(h\) imply \(F_n(\alpha)\to F(\alpha)\) for every \(\alpha\), not just almost every angle. Thus \(F\) is Baire class one on \(P_d\).

**Denseness of each factor orbit.** The map \(x\mapsto m x\) on \(\mathbb T^d\) sends Haar measure to Haar measure and is a factor map \(T_\alpha\to T_{m\alpha}\) for every positive integer \(m\). The vector \(m\alpha\) still lies in \(P_d\). These two ergodic systems both have entropy zero, so their factor map is a zero-relative-entropy extension of finite-entropy systems. Apply [Gutman–Hochman, Theorem 3.1](https://arxiv.org/pdf/math/0608310#page=12) to the restriction of the scheme to all generating presentations of these two systems. This gives \(F(m\alpha)=F(\alpha)\). Thus each value \(F(\alpha)\) occurs on a dense subset of \(P_d\), because the orbit of \(\alpha\) under additive iteration is dense in \(\mathbb T^d\), and all these iterates lie in \(P_d\).

A real Baire-one function on a Polish space has a point of continuity. At such a point \(\beta\), for any \(\alpha\) take a sequence \(m_i\alpha\to\beta\) from its dense orbit. Then \(F(\beta)=\lim_iF(m_i\alpha)=F(\alpha)\). This proves constancy, and the separating choice of \(h\) proves constancy of the original metric-valued \(J\).

The key added regularity is the expectation of a bounded scalar function of each finite observation. Taking expectations keeps those approximants continuous in the parameter even though the sample-path estimates are not continuous pointwise in the starting phase. Using only joint measurability of the latter loses exactly the Baire conclusion.
