# Radon strengthening of the perfect-variation Pettis counterexample

This is a companion to the same Rodríguez–Piazza–Romero–Moreno Problem 4.3 counterexample. Both variations can be completions of Radon probabilities on **compact Hausdorff** spaces, and the common actual range can already be a norm-compact convex set. The receiver can be a compact metrizable probability space. The first companion instead achieves the additional feature that both variation measure algebras are the same separable Lebesgue measure algebra.

Use the Banach space \(X\) from the first construction: pairs \((h,a)\) in the supremum-norm càdlàg space \(D([0,1])\) and
\[
 W=\ell^1(T;c_0(U))\cap c_0(T;\ell^1(U)),\qquad T=(0,1),
\]
with maximum norm and \(h(t)-h(t-)=\sum_u a_{t,u}\) for each \(t\in T\). Its two coordinate-dual tests on \(e_{t,u}\) are as before: one can be nonzero on only countably many \(u\) for each \(t\), the other only on countably many \(t\).

## 1. Radon source with null countable fibres

Take \(U=\{0,1\}^{\Gamma}\) with \(|\Gamma|>2^{\mathfrak c}\), where \(\mathfrak c=|[0,1]|\), and let the source scalar probability \(\mu_1\) be the completion of Lebesgue times the independent fair-bit Radon probability on \([0,1]\times U\). More precisely, integrating continuous functions of the base and finitely many bit coordinates gives a positive functional extending by uniform density (Stone–Weierstrass), and Riesz–Markov gives the stated Radon probability with those finite-coordinate laws.

For **any** function \(u:[0,1]\to U\), there are infinitely many distinct coordinates \(\gamma_j\) whose functions \(t\mapsto u(t)_{\gamma_j}\) are identical: the total number of such binary functions of \(t\) is at most \(2^{\mathfrak c}\). The graph of \(u\) lies in the Borel cylinder-limit set where all these bit coordinates agree. That set has measure zero, since agreement of its first \(m\) bits has probability \(2^{1-m}\). Every set with countable vertical sections is a subset of a countable union of such graphs, by choosing enumerations of the sections (and filling empty ones arbitrarily). It is therefore a completed null set, regardless of its original measurability.

On the interior base define \(F_1(t,u)=(h_t,e_{t,u})\), \(h_t(s)=\mathbf1_{\{s\ge t\}}\), and assign zero on the null endpoint fibres. The countable-section property and the two coordinate-dual tests show exactly as before that \(e_{t,u}\) is scalar-null for \(\mu_1\). The càdlàg component is Pettis integrable with integral the continuous base cumulative function: for each \(\ell\in D^*\), \(t\mapsto\ell(h_t)\) is of bounded variation by disjoint interval testing, and ceiling-mesh approximation gives the integral via dominated scalar convergence and uniform error at most the mesh in the cumulative function. For this last bound, the first marginal of \(\mu_1\) is Lebesgue. Thus, writing \(\phi_A(s)=\mu_1(A\cap\{(t,u):t\le s\})\), the measure
\(\nu_1(A)=(\phi_A,0)\) has Pettis derivative \(F_1\). Its variation is \(\mu_1\), because \(\|(\phi_A,0)\|=\mu_1(A)\).

## 2. Radon receiver and equality of actual convex ranges

Let \(\mu_2\) be the completed product of Lebesgue measure on \([0,1]\) with the probability on the one-point compactification \(\mathbb N_{\ge1}\cup\{\infty\}\) giving weight \(2^{-j}\) to \(j\) and zero to \(\infty\). On this compact metrizable product define \(\nu_2(A)=(\mu_2(A\cap\{t\le s\})_{s\in[0,1]},0)\). Both measures are countably additive and \(|\nu_i|=\mu_i\), by the same norm identity. If a Pettis derivative existed for \(\nu_2\) then its restriction to any fixed positive-weight slice \(j\) would be a Pettis derivative for the Lebesgue-base measure \(B\mapsto(m(B\cap(0,s])_{s\in[0,1]},0)\), after cancelling \(2^{-j}\) on both sides of every scalar integral. The jump/selector contradiction of the first construction excludes this.

For every measurable \(A\) in either source, the restricted probability \(\mu_i|_A\) has base pushforward dominated by Lebesgue, with density \(b\in[0,1]\). Thus the two ranges are contained in
\[
 \mathcal C=\left\{\left(\left[s\mapsto\int_0^s b(t)\,dt\right],0\right):
                           0\le b\le1\text{ measurable}\right\}.
\]
Conversely every such \(b\), taking a Borel representative, is achieved in the first source by \(\{(t,u):R(u)\le b(t)\}\), where \(R\) is an independent uniform variable obtained from a countable block of fair bits via its binary expansion. It is achieved in the second source by \(\{(t,j):b_j(t)=1\}\), where \(b(t)=\sum_{j\ge1}2^{-j}b_j(t)\) is a measurable binary-digit expansion (use all ones for the value \(1\)). Hence both actual ranges are exactly \(\mathcal C\). This is convex and norm compact: its first coordinates are precisely the nondecreasing \(1\)-Lipschitz functions vanishing at zero, a uniformly closed equicontinuous bounded family.

Both completed Radon probabilities are perfect, so this is a strengthening of the literal [2016 Problem 4.3](https://arxiv.org/pdf/1607.07787#page=12). It uses the same diagonal Banach-space obstruction, not a second result count. The source product need not be metrizable, and this argument makes no new claim when both measures are required to be standard Borel probability presentations.
