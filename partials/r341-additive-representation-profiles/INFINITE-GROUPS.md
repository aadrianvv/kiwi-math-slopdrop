# Arbitrary infinite groups: exact counts and the optimal bound

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This supplement to [the countable case](PROOF.md) works in ZFC. Throughout, \(r_A\) counts unordered pairs including doubles, \(jG\) denotes the image of multiplication by \(j\), and \(G[j]\) is its kernel. The general-cardinal formulation permits a complete replacement for [Konyagin–Lev, Theorem 1](https://arxiv.org/pdf/0901.1649#page=2) at the same level of generality as their original.

Let \(G\) be an infinite abelian group of cardinality \(\kappa\). Consider three conditions:

* (D) \(|2G|=\kappa\).
* (T) \(|3G|\ge 3\).
* (Q) \(4G\ne\{0\}\) or \(G[2]=2G\).

**Theorem.** All functions \(f\) on \(G\) with cardinal values at most \(\kappa\) and fewer than \(\kappa\) zeros occur as \(r_A\) if and only if (D), (T) and (Q) hold. The same criterion holds if only finitely many zeros are allowed.

For the constant profile 1 the criterion is (D), (Q) and \(|3G|\ne 2\). Under (D), if there is no perfect basis, a basis having at most two unordered representations everywhere still exists. Without (D), no basis has a uniform finite bound.

## Lower bounds and exceptions

Every basis \(A\) has size \(\kappa\) since \(G=A+A\). Bounded representation counts bound the fibers of doubling on \(A\), giving (D) without any regularity hypothesis on \(\kappa\). The example of two colliding doubles and the case \(|3G|=2\) in the countable proof work as written for any cardinality, proving the other necessary conditions for perfection.

For \(3G=\{0\}\), take a basis of \(G\) over \(\mathbb F_3\) indexed by the initial ordinal of \(\kappa\). Use \(L\) as in the countable proof (last nonzero coefficient 1). Set \(f(-a)=\kappa\) for \(a\in L\) and \(f(-a)=1\) otherwise. If \(a\in A\cap L\), then aside from the double every pair representing \(-a\) has both summands in \(L\), by the two alternative representations of each negative summand. Hence both summands have support bounded by the last index of \(a\). The set of vectors supported up to any one index has size strictly less than \(\kappa\): this is clear for finite indices and for infinite indices follows by counting finite supports. Thus \(A\cap L=\varnothing\). Summands outside \(L\) cannot cancel at their last nonzero coordinate either, so \(r_A(-a)<\kappa\) for any \(a\in L\), a contradiction. This profile has no zeros. The countable proof gives a finite-valued variant when \(\kappa=\aleph_0\).

The Konyagin–Lev graph of the square map still gives a perfect basis for \(3G=\{0\}\), using an algebraically closed field \(K\) of characteristic three and cardinality \(\kappa\), for instance the algebraic closure of a rational function field in \(\kappa\) variables. Both \(G\) and \(K^2\) have \(\mathbb F_3\)-dimension \(\kappa\). For \(|3G|=2\), the decomposition \(G=G[3]\oplus\mathbb Z/2\mathbb Z\) and the product of a perfect basis of \(G[3]\) with both elements of the second factor give at most two representations at each target, as in [Konyagin–Lev, p. 5](https://arxiv.org/pdf/0901.1649#page=5).

## Transfinite construction

Assume (D), (T), (Q). Call a set small if its cardinality is less than \(\kappa\). Finite unions and finite products of small sets are small. No closure under arbitrary unions of fewer than \(\kappa\) sets is needed.

Give each \(t\in G\) exactly \(f(t)\) request tokens. Well-order all tokens in order type the initial ordinal of \(\kappa\); this is possible since the token set has cardinality \(\kappa\). Start from the empty set and take unions at limit stages. At a token for \(t\), skip the token if it is the **first** for \(t\) and \(t\) has already been represented. Otherwise increase \(r_A(t)\) by one, introducing only distinct side sums outside \(D=(A+A)\cup f^{-1}(0)\cup\{t\}\). This suffices: a target can be hit as a side sum at most once, and only before its first token. Such a hit consumes exactly that first token. Every pair in the final set occurs at some stage. Each strict initial segment of the construction adds at most two elements per token, hence the current \(A\) and \(D\) are small, even for singular \(\kappa\).

At the insertion step the proof for countable groups applies with small forbidden sets for \(u,2u\), the condition
\[
 3u\notin(t+A)\cup(2t-A),\qquad 4u\ne2t,
\]
and \(v=t-u\). Here are all cardinal details of the avoidance argument.

* **\(|3G|=|4G|=\kappa\).** Let \(B=(t+A)\cup(2t-A)\). As in the countable proof it suffices to avoid a small set \(E\) of quadruples as well as \(B\) for the triples. If \(|G[3]|=\kappa\), one fiber over a point in \(3G\setminus B\) has size \(\kappa\), and quadrupling is injective there. Otherwise all forbidden tripling fibers together have size at most \(|B|\,|G[3]|<\kappa\), so their quadruples together with \(E\) cannot exhaust \(4G\).
* **\(|3G|<\kappa\).** Then \(|G[3]|=\kappa\). Maintain distinct residues modulo \(3G\) in \(A\). At most two elements of \(3G\) are excluded by \(B\); choose another using (T). On its fiber doubling and quadrupling are injective. The extra exclusions \(u,v\notin A+3G,\ 2u\notin t+3G\) remove fewer than \(\kappa\) candidates, as do the other forbidden values.
* **\(|4G|<\kappa\).** For \(c\in 4G\setminus\{2t\}\), the fiber \(4u=c\) has \(\kappa\) distinct doubles because
  \[
  |2G|\le |4G|\,|2(G[4])|
  \]
  by the decomposition into quadrupling fibers. Tripling is injective on the fiber; after all small exclusions a choice remains. If no such \(c\) exists then \(4G=\{0\}\) and \(t\in G[2]=2G\). A single element of the fiber \(2u=t\) outside \(A\cup(D-A)\) is enough, since that fiber has size \(\kappa\).

This proves the assertion on exact counts. Finally suppose (D) holds but (Q) fails. Then \(4G=\{0\}\), so tripling is negation. Visit each target once and skip already represented targets. Use two-point insertion as above **without** requiring \(4u\ne2t\); doubling has \(\kappa\) values and tripling is injective, so the other exclusions can all be met. The two doubles can coincide, but if so their common sum is new, has multiplicity two, and will never receive another representation. All other new sums have multiplicity one. This proves the claimed sharp bound of two. \(\square\)
