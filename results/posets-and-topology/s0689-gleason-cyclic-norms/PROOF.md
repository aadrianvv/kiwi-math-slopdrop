# Gleason's cyclic norms: a disconnected completion for every admissible sequence

In [Mauldin's *Scottish Book*, Mycielski's commentary on Mazur Problem 160, printed pp. 256–257](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=269), Gleason considers
\[
 N(m)=\inf\left\{\sum_i a_i|k_i|:\ \sum_i k_i p_i=m,\quad k_i\in\mathbb Z\text{ finitely supported}\right\},
\]
where \(a_1=1>a_2>\cdots\downarrow0\), \(p_i\) are positive integers with \(a_i(p_{i+1}/p_i-1)\ge1\), and every tail of the \(p_i\) has gcd one. His Problem 1 asks whether this norm can have finite diameter. His Problem 2 asks whether some such \(N\) permits a partition \(\mathbb Z=X\sqcup Y\) into nonempty parts so that no two sequences in the respective parts can have their two successive-distance series and their termwise mutual-distance series all summable. We show that the supplied factorial example has diameter exactly one and that **every** admissible sequence has the requested partition. In fact every completed group is totally separated, has small inductive dimension exactly one, and has a dense cyclic generator in every neighborhood of \(0\).

**Priority.** The negative answer to the *unrestricted* Mazur 1937 group question is due to [T. Christine Stevens, 1986](https://doi.org/10.4064/cm-50-2-233-240); it is not claimed here. [Le Maître, §5.4, pp. 14–16, especially Theorem 5.15](https://flemaitre.perso.math.cnrs.fr/travaux/QNAgroups.pdf#page=15) explicitly describes Stevens's cited dyadic-rational completions (Theorems 2.1–2.2 of her paper), and his own totally disconnected infinitesimal rank-one quotient. The full text of Stevens was not independently inspected in this priority check; the comparison to her cited constructions uses Le Maître’s explicit account. The scope here concerns Gleason's specific increasing positive integer generators, for every allowed sequence, and their explicit greedy section. The diameter observation is an elementary consequence of Gleason's own factorial example, not a separate historical result.

## 1. Complete quotient and a stable greedy expansion

The same argument below works for any strictly increasing positive integer generators \(p_i\) and positive \(a_i\to0\) with tail gcd one and finite
\[
 M=\sup_i \frac{p_i}{a_i p_{i+1}}.
\]
Gleason's hypotheses give \(M\le1\). For all \(j<i\), \(p_j/(a_jp_i)\le M\).

Let \(H=\{k\in\mathbb Z^{\mathbb N}:\|k\|_a=\sum_i a_i|k_i|<\infty\}\), a complete metric group, and let \(L\) be the subgroup of finite sequences with ordinary weighted integer sum \(\sum_i k_i p_i=0\). A nonzero relation \(k\) with largest index \(i\) satisfies \(p_i\le\sum_{j<i}|k_j|p_j\le Mp_i\|k\|_a\), so its norm is at least \(1/M\). Thus \(L\) is uniformly discrete and closed. The quotient \(H/L\), with its quotient metric, is complete: for a Cauchy sequence take a summable-jump subsequence and lift the jumps by successive adjustments in \(L\). The finite-support sequences are dense in \(H\), their weighted integer sums fill \(\mathbb Z\), and their quotient distances are exactly \(N\), so \(H/L\) is the stated completion. In particular \(N(1)>0\). If \(p_1>1\), insert a generator \(1\) at the beginning with cost \(N(1)\). It does not change \(N\), by subadditivity of the original norm, and keeps \(M\) finite. We may work with the resulting \(p_1=1\).

For an integer \(m\), let its balanced greedy coefficients be given by starting at the largest \(i\) with \(p_i\le2|m|\) and, in decreasing index order, rounding the current remainder divided by \(p_i\) to the nearest integer, then subtracting that multiple of \(p_i\). Choose a fixed tie rule. The last generator \(1\) makes the final remainder zero. If \(m=0\) there are no nonzero coefficients.

Fix \(\varepsilon>0\) so small that \(M\varepsilon<1/8\). The key finite statement is that if
\[
       |s|<p_n/8,\qquad
       m=s+\sum_{i\ge n}k_i p_i,\qquad
       \sum_{i\ge n}a_i|k_i|<\varepsilon
\]
with a finite sum, then the greedy coefficients of \(m\) at \(i\ge n\) are exactly the given \(k_i\), and the lower coefficients are the greedy coefficients of \(s\). Indeed, at the largest nonzero tail index \(i\), the lower remainder \(R=s+\sum_{n\le j<i}k_jp_j\) satisfies \(|R|<p_i/4\). Hence \(p_i\le2|k_ip_i+R|\), but \(|k_ip_i+R|\le \varepsilon M p_{i+1}+p_i/4<p_{i+1}/2\). The algorithm starts at \(i\) and rounds to \(k_i\). The same estimates after subtraction remove the rest of the tail in order; intermediate zero indices do not affect the remainder.

For an arbitrary \(k\in H\), the partial sums \(s_n=\sum_{i<n}k_i p_i\) obey \(s_n/p_n\to0\). To see this, split the sum at any fixed index \(J\); its initial part divided by \(p_n\) tends to zero, and its remaining absolute ratio is at most \(M\sum_{i\ge J}a_i|k_i|\). Thus for all large \(n\), \(|s_n|<p_n/8\) and the tail cost is \(<\varepsilon\). The finite statement gives a canonical sequence \(\Gamma(k)\): use the greedy lower coefficients of \(s_n\) and keep the original tail at indices \(i\ge n\). It is independent of sufficiently large \(n\) since the greedy coefficients of ordinary sum truncations stabilize coordinatewise. We have \(\Gamma(k)-k\in L\). If \(k'=k+\ell\) for \(\ell\in L\), all sufficiently long ordinary integer truncations agree, so \(\Gamma(k)=\Gamma(k')\).

## 2. Topology and Gleason's partition

For each \(k\) choose a cutoff \(n\) as above with strict inequalities. In a sufficiently small weighted-norm neighborhood the finite head through \(n-1\) is fixed and the tail cost stays \(<\varepsilon\). Consequently \(\Gamma(k')-k'=\Gamma(k)-k\) throughout that neighborhood. Thus \(\Gamma\) is continuous and its fixed-point image is clopen in \(H\). The quotient map is open and restricts to a homeomorphism of this image onto \(H/L\). Since integer-coordinate cylinders separate points of \(H\) by clopen sets, the completion is totally separated, not merely disconnected.

There is also a useful exact topological distinction from zero-dimensional spaces. The map \(H\to\mathbb Z^{\mathbb N}\times\mathbb R\), \(k\mapsto(k,\|k\|_a)\), with product topology on the coordinates, is a topological embedding: coordinate convergence plus norm convergence gives weighted-norm convergence by subtracting a fixed finite head and controlling the two tails. Its image, and all subspaces of it, have small inductive dimension at most one by using clopen coordinate cylinders times open intervals, whose boundaries lie in zero-dimensional slices. Conversely \(H\) has no nonempty bounded clopen subset \(U\). Starting at \(x\in U\), choose a fresh coordinate of tiny weight at each stage, and move with the sign that increases its absolute value, stopping at the last point in \(U\) before the first exit by that coordinate (an exit exists by boundedness). The successive moves increase the norm by exactly their lengths, whose sum is finite. Thus their endpoints in \(U\) converge, while the adjacent outside endpoints, at distances tending to zero, have the same limit. This contradicts clopenness. Since the canonical image of \(H/L\) is clopen in \(H\), it cannot have a basis of clopen sets. Its small inductive dimension is exactly one.

Take a clopen partition separating the images of two distinct integers in the completion and intersect it with \(\mathbb Z\). Two sequences from the two parts cannot both be Cauchy and have termwise mutual distance tending to zero. This implies precisely the three-series obstruction in Gleason's Problem 2, for every admissible choice. Finally \(p_i\to0\) in the group norm and any tail generates the dense integer subgroup, so there is no proper open subgroup. For each nonzero integer \(r\), the closure of \(r\mathbb Z\) has index at most \(|r|\) since \(\mathbb Z\) is dense. It must therefore be the whole group. In particular the small \(p_i\) are each dense cyclic generators.

## 3. The supplied factorial norm has diameter one

Gleason's own example \(p_i=(i+1)!-1,\ a_i=1/i\) has consecutive gcd one and satisfies the growth hypothesis. For fixed \(x\in\mathbb Z\), let \(i=p_k+x\) along large \(k\). Then \(i>k+1\) and
\[
       x=p_i-(i+1)p_{i-1}-p_k,
       \qquad
       N(x)\le 1/i+(i+1)/(i-1)+1/k\longrightarrow1.
\]
This uses \(p_i-(i+1)p_{i-1}=i\). Hence \(N(x)\le1\) for all integers. And \(N(1)=1\): a representation using a largest index \(i\ge2\) must cancel at least \(p_i-1\ge p_i-p_{i-1}\ge p_{i-1}/a_{i-1}\) with earlier terms, already costing at least one, since \(p_j/a_j\) increases. The generator \(p_1=1\) has cost one and realizes the bound. The integer metric, and therefore its completion, have diameter exactly one.

## Formalization status

The [Lean scope and replay record](../../../formalization/S0689-SCOPE.md) verifies the factorial diameter calculation, the general weighted-sequence metric, closed relation quotient and its completeness, exact quotient norms, dense cyclic generators, and the greedy cutoff estimates. `Recovery.lean` proves the complete **finite** statement of §1. `Section.lean` now constructs the canonical section for every arbitrary infinite tail, proves independence of all valid cutoffs, identifies its quotient class with the original class, and proves invariance under finite-relation shifts. Small metric balls fix the finite head and preserve the cutoff, so the section-minus-sequence difference is locally constant and the section is continuous. `FixedPoint.lean` proves the section idempotent and its fixed-point range clopen, constructs the restricted quotient homeomorphism, and proves total separation using integer-coordinate clopen cylinders and the homeomorphism transfer. `Dimension.lean` proves the coordinate-plus-norm map inducing and transfers a clopen-cylinder/rational-interval product argument to verify `smallInductiveDimension ≤ 1` for the relation quotient. `LowerDimension.lean` verifies exact coordinate-step distances, arbitrarily close first-exit boundary pairs for bounded sets, and the generic clopen/Cauchy mutual-distance obstruction. The strict fifteen-module cold replay passes with 169 allowed-axiom reports and no nonallowed axioms. The fresh-coordinate reverse dimension construction and explicit Gleason partition assembly remain open; no full ranked closure is claimed.