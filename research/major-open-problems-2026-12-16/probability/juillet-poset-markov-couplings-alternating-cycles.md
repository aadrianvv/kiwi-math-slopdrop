# Exactly which finite posets always admit monotone Markov couplings

Research draft, 18 December 2026. Proposed proof for independent review.

[Nicolas Juillet, *Peacocks Parametrised by a Partially Ordered Set*, Séminaire de Probabilités XLVIII (2016), §4.4, first and third bullets](https://juillet.perso.math.cnrs.fr/papers/pcoc_2d.pdf#page=18) asks whether a stochastically increasing real marginal family on a partially ordered set admits a Markovian nondecreasing realization, and whether a family increasing in diatomic convex order admits a Markovian martingale realization. Both answers are no, even for weakly continuous families on the coordinatewise square. For finite index posets we give a complete classification for both problems, with the same criterion.

For a finite poset \(T\), write \(G\) for its unoriented cover graph. Say that it has the separation property if for each \(b\in T\), no connected component of \(G-\{b\}\) contains both a lower cover and an upper cover of \(b\). Equivalently **every cycle of the cover graph is alternating**: at each vertex of the cycle its two incident cover arrows are either both incoming or both outgoing. Indeed an offending cycle provides the path around a vertex between its lower and upper neighbor, and such a path conversely closes up to an offending simple cycle.

**Theorem.** The following are equivalent.
1. \(T\) has the separation property.
2. Every stochastically increasing family of real probability distributions on \(T\) has a nondecreasing Markov realization.
3. Every real centered family increasing in Juillet's diatomic convex order on \(T\) has a Markov martingale realization.

The Markov property is the one used by Juillet in [the proof of Proposition 3, p. 14 of the author's copy](https://juillet.perso.math.cnrs.fr/papers/pcoc_2d.pdf#page=14): for \(s\le t\), the conditional law of \(X_t\) given \(\mathcal F_s=\sigma(X_u:u\le s)\) depends only on \(X_s\). The first bullet of §4.4 does not literally restate the path constraint. If read without it, independent coordinates give a trivial affirmative answer. Item 2 uses the order-preserving reading appropriate to the preceding quantile-process discussion. For the diatomic condition, the characterization we use is Juillet's [§4.1.1](https://juillet.perso.math.cnrs.fr/papers/pcoc_2d.pdf#page=12): for symmetric measures it is the ordinary stochastic order on their absolute values.

The theorem concerns the **index poset** and a real state variable. It is separate from the higher-dimensional-state Kellerer problem and from Juillet's middle bullet concerning convergence of quantile compositions on a line. [Boubel–Juillet, JEP 2022, Theorem A(b) and Corollary 1.13](https://numdam.org/articles/10.5802/jep.177/) provide the nondecreasing Markov construction on a line. [Brooks–Frankel–Kamenica, *Information Hierarchies*, Econometrica 2022, Theorem 1 and §7.1](https://onlinelibrary.wiley.com/doi/full/10.3982/ECTA18589) characterize universal **non-Markov** martingale realization for arbitrary convex-order families on finite posets by the stronger forest condition. Juillet's own general convex-order diamond in §4.2.2 lacks even a martingale; the examples below are diatomic, so they have martingales by his Theorem 4 and rule out only Markov ones. Targeted searches found no earlier alternating-cycle classification or diatomic Markov obstruction.

## 1. Sufficiency by block gluing

Begin with any nondecreasing realization for a stochastically increasing family, for instance the common-quantile coupling. For a diatomic family begin with any martingale realization, provided by Juillet's [Theorem 4](https://juillet.perso.math.cnrs.fr/papers/pcoc_2d.pdf#page=15). Only cover-edge marginals of these realizations are needed for the desired order or martingale increments.

Decompose each connected component of \(G\) into its blocks, including a bridge as a two-vertex block. The incidence graph of blocks and cut vertices is a tree. Preserve from the chosen realization the joint law of all variables in each block. These laws agree on their one-vertex intersections. Glue them by choosing a root, sampling the root block, and sampling each new block conditional on its unique already sampled joining vertex, using fresh randomness. Separate connected components can be independent. This gives all the prescribed block marginals. It also makes the variables on the components of \(G-\{s\}\) conditionally independent given \(X_s\) at every cut vertex \(s\). Indeed the glued law can be rerooted at \(s\): across two neighboring blocks, the joint law is the marginal at the common vertex times the two conditional block laws, and the same expression holds in either rooting. Then the distinct components are conditionally independent branches. At a vertex which is not a cut vertex this conditional-independence assertion is vacuous.

If \(s<t\), a saturated chain from \(s\) to \(t\) puts \(t\) in a component of \(G-\{s\}\) containing an upper cover of \(s\). Every strict predecessor \(u<s\) lies in a component containing a lower cover of \(s\), by the chain from \(u\) to \(s\). Under separation, none of those is the component of \(t\). The conditional-independence property just proved gives the required Markov property. The glued law is still nondecreasing on all covers and hence everywhere in case 2. In case 3 the cover-edge law gives \(E[X_v\mid X_u]=X_u\) for \(u\lessdot v\). Markov gives the same with conditioning on \(\mathcal F_u\), and iteration along a saturated chain proves the martingale property for all comparable pairs.

## 2. A stochastic-order obstruction on every bad poset

Suppose a lower cover \(a\) and an upper cover \(d\) of \(b\) are connected in \(G-\{b\}\); fix one such path. Put
\[
 \ell(t)=\mathbf1_{\{b\le t\}},\qquad h(t)=1+\mathbf1_{\{t\not\le b\}},
 \qquad
 \mu_t=\tfrac12(\delta_{\ell(t)}+\delta_{h(t)}).
\]
Both endpoints are nondecreasing in the order, so the family is stochastically increasing. At \(b\) both endpoints equal 1, while all other marginals have two distinct atoms of equal masses. For any cover \(u\lessdot v\) not incident to \(b\), \(\ell(v)<h(u)\): failure would force \(u<b<v\), not a cover. In a nondecreasing realization this forces the event \(\{X_u=h(u)\}\) to be contained in \(\{X_v=h(v)\}\), and equal masses give equality almost surely. Follow the path avoiding \(b\) to conclude that the high events of \(a,d\) coincide, with probability \(1/2\). Since \(X_b\) is constant, the Markov property along \(a<b<d\) would instead make \(X_d\) independent of \(X_a\), a contradiction.

## 3. A diatomic obstruction on the same bad posets

For \(\epsilon>0\) let \(\mu_t\) put probability \(1/4\) at each of the two signs of the two radii
\[
 L(t)=1+\mathbf1_{\{b\le t\}},\qquad
 H(t)=2+\epsilon\mathbf1_{\{t\not\le b\}}.
\]
Coincident atoms are combined. The radii are ordered at each \(t\) and both are coordinatewise nondecreasing in the poset order, which gives the diatomic condition. The radii by class are \((1,2)\) strictly below \(b\), \((2,2)\) at \(b\), \((2,2+\epsilon)\) strictly above \(b\), and \((1,2+\epsilon)\) incomparable with \(b\). Write \(E_t=\{X_t=H(t)\}\) for \(t\ne b\), so \(P(E_t)=1/4\).

In any martingale realization, across a cover of equal types the two variables are equal almost surely, by the second moment identity. Across a cover from the incomparable type to the above type, the upper endpoint is the same \(2+\epsilon\) in both, so the martingale property at that endpoint gives inclusion of high events and equal masses give equality. Across a cover from below to incomparable, on \(X_u=2\) the variable \(X_v\) is at most 1 except on \(E_v\), where it equals \(2+\epsilon\). Therefore its conditional mean gives
\[
             P(E_v\mid E_u)\ge {1\over 1+\epsilon}.
\]
There are no other unequal-type covers off \(b\); in particular a below-to-above comparison is not a cover. In either traversal direction of any off-\(b\) cover the one-sided mismatch of high events is consequently at most \(\epsilon/[4(1+\epsilon)]\), using their equal masses. If the chosen path from \(a\) to \(d\) has \(m\) edges, then
\[
                  P(E_d\mid E_a)\ge 1-{m\epsilon\over 1+\epsilon}>\tfrac12
\]
for sufficiently small positive \(\epsilon\).

On \(E_a\), \(X_a=2\), and the martingale property forces \(X_b=2\) because its whole support is \(\{-2,2\}\). The Markov property through \(b\) would force
\[
 P(E_d\mid E_a)=P(E_d\mid X_b=2)
              \le {P(E_d)\over P(X_b=2)}=\tfrac12,
\]
a contradiction. Thus the same separation condition is necessary in both settings.

## 4. Weakly continuous counterexamples on the full square

For the stochastic-order question on the coordinatewise square use \(\mu_{s,t}=\tfrac12(\delta_s+\delta_{1+t})\). The ordered corners \(a=(0,0), b=(1,0), c=(0,1), d=(1,1)\) already give the obstruction in §2. For the diatomic question use the symmetric law of the two radii \(1+s,2+t/2\) with weights \(1/2\). At these corners this is the diamond in §3 with \(\epsilon=1/2\); the only mismatching edge on the path \(a,c,d\) is \(a,c\), giving conditional probability at least \(2/3\), strictly above \(1/2\). Both families are weakly continuous, so the negative answers do not rely on a discontinuous family or merely on a finite index set. No claim is made for atomless families.