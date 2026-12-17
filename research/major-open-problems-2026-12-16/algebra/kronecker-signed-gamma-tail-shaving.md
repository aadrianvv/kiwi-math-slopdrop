# Matched sparse-tail shaving beyond the asymmetric side condition

This is a distinct follow-up to [large-Durfee medium-column funding](kronecker-signed-gamma-medium-arms.md), not part of that theorem.

Let \(D=D'\vdash N\) have \(\Gamma(D)\le N^{1/2+o(1)}\), where \(\Gamma(D)\) is maximal equal-row-packet area. Let the target \(\lambda\vdash N\) have Durfee \(r=N^{1/2-o(1)}\). Fix \(0<\varepsilon<1/2\) and \(0<\xi<\min(1/6,\varepsilon/2)\), and let \(K=\lceil N^{1/2+\xi}\rceil\).

**Candidate theorem.** Suppose
\[
  h(\lambda)\le N^{1-\varepsilon},\qquad
  \sum_{j>K}\lambda'_j\le N^{1-\varepsilon}.                 \tag{1}
\]
Then \(\lambda\) is double (symmetric and exterior occurrence) for \(D\) eventually. If (1) also holds for \(\lambda'\), both actual orientations are double. Here the original sides can both be \(N^{.9+o(1)}\), so the conclusion need not satisfy the medium theorem's asymmetric side condition.

The new step removes essentially **all far columns in cardinality**, not merely most of their area, while preserving small \(\Gamma\). It uses the medium theorem only after shaving.

## 1. Find a far tail whose Young cost can be paid

For width \(\le3K\) there is no need to shave: \(h(\lambda)\le N^{1-\varepsilon}\) and \(w(\lambda)\le3K\) already give a polynomial margin in the [medium theorem's side condition](kronecker-signed-gamma-medium-arms.md). Indeed the cube/side-product bound needed there follows from
\[
 L_\lambda\max(\sqrt N,\min(w,h))^2
  \le \max(h,w)\max(\sqrt N,w)^2
  \le N^{\max(2-\varepsilon+2\xi,\;3/2+3\xi)+o(1)}.
\]
Both exponents are below 2. Henceforth assume \(w(\lambda)>3K\).

For each \(k\) let \(P(k)=\sum_{j>k}\lambda'_j\) and \(H(k)=\lambda'_{k+1}\). Some \(K\le k<2K\) has \(P(k)\ge4\Gamma H(k)\). Otherwise \(P(k+1)=P(k)-H(k)<(1-1/(4\Gamma))P(k)\) at each such step, giving \(P(2K)\le N\exp[-K/(4\Gamma)]<1\), contrary to \(w>3K\) and \(\Gamma\le N^{1/2+o(1)}\). Fix such \(k\). Put \(A=P(k)\), \(H=H(k)\). Now
\[
       K\le A\le N^{1-\varepsilon},
       \quad H\le N/K,\quad A\ge 4\Gamma H.               \tag{2}
\]
The lower bound uses the number of columns after \(k\). The upper bound follows from (1), and the height bound from monotonicity of column heights and total target area.

## 2. Exact bilateral accounting, including unused columns

Write \(d\) for the source Durfee. From the side bound \(D_1\le\Gamma\sum_{i\le N}1/i\) and \(2dD_1\ge N\), we have \(d=N^{1/2-o(1)}\). Let \(G=\lceil\Gamma/d\rceil=N^{o(1)}\). From zero through the first occurring length at or above \(d\), all gaps are at most \(G\): a drop whose lower endpoint is \(<d\) occurs at row index \(\ge d\). List distinct source lengths increasingly as \(\ell_1,\ell_2,\ldots\), and take an even-indexed prefix \(Q=\{\ell_2,\ell_4,\dots,\ell_{2t}\}\) of total weight \(S\) up to the first crossing of \(4A/3\). This prefix exists entirely below \(d\). In fact \(t\le\lceil2\sqrt A\rceil\) suffices since \(\ell_{2i}\ge 2i\), while \(2\lceil2\sqrt A\rceil G<d\) by (2). The bound on consecutive gaps ensures enough eligible lengths, each early \(\ell_j\le jG\). Hence
\[
  \max Q=O(\sqrt A\,G),\quad |Q|\gg\sqrt A/G,\quad
  S=(4/3+o(1))A.
\]
As \(A\ge K\), the distinct-list density ratio \(|Q|^2/\max Q\gg\sqrt A/G^3\) grows polynomially. [Bringmann–Wellnitz, Thms. 4.1 and 4.3](https://arxiv.org/pdf/2010.09096#page=10) give a modulus \(s=N^{o(1)}\) such that every integer multiple of \(s\) in \([S/4,S/2]\) is a subset sum of \(Q\): the lower threshold is \(O((\max Q)S/|Q|^2)=o(S)\), and the divisor obtained by their proof divides at least \(3|Q|/4\) entries, so \(s\le4\max Q/(3|Q|)\). No choice of a particular equal-sum packet is used to define this modulus.

Apply the [medium note's paired-block lemma](kronecker-signed-gamma-medium-arms.md#1-equal-sum-paired-blocks-without-repeated-column-heights) to **all** columns after \(k\). Explicitly, in any \(B=\lceil4\log_2(N+1)\rceil\) remaining columns two distinct subsets collide in sum, since \(2^B>BH+1\). Cancel their intersection from both; remove the remaining two nonempty disjoint lists as an equal-weight pair, returning all unused items to the pool. At most \(B-1\) individual columns remain at termination. Group the common weights of pairs modulo \(s\) by the partial-sum argument, using disjoint groups of at most \(s\) pairs and leaving fewer than \(s\) ungrouped pairs. **Take every completed group.** The number of columns not used in either side is \(O(sB)=N^{o(1)}\) (each original pair uses at most \(B\) indexed columns in both lists combined), and their weight is \(O(sBH)\). From \(AH^{-1}\ge K^2/N=N^{2\xi+o(1)}\), this weight is \(o(A)\). The two selected lists \(\gamma_1,\gamma_2\) therefore have the exact same weight
\[
       P\equiv0\pmod{s},\qquad P=(A-O(sBH))/2=(1/2+o(1))A.
\]
They may have different shapes. Since \(S=(4/3+o(1))A\), this exact \(P\) lies in \([S/4,S/2]\), so choose the matching subset of \(Q\). Notice the difference from taking a prefix of the target groups in the medium theorem: here we calibrate the source pool to \(A\), and take *all* the target groups, controlling the remaining width.

## 3. Delete outside the source Durfee, preserve \(\Gamma\), and use the medium theorem

For each chosen optional length delete one row of that length, with index set \(I\), and then delete the columns with those same indices. All lengths chosen are \(<d\), so those row indices are \(>d\). Thus the deleted rows and columns are disjoint as sets of cells, the source residual \(R\) is self-conjugate of size \(N_0=N-2P\sim N\), and the two paid factors are \(E\) and its transpose, where \(E\) is the partition of the chosen row lengths. More precisely \(D=E\sqcup T\) by row union and \(T'=E\sqcup R'\), since the columns selected had not lost any boxes in the first deletion. No powers or signs are inferred from deleting row-col intersections.

The selected lengths come from the alternating list \(Q\), so no two consecutive distinct positive **old lengths** are entirely deleted. Between consecutive retained old rows there can be at most two nonzero old drops, since crossing three would pass through two consecutive old length classes both entirely deleted. The same holds for the drop to zero. The column deletion maps old lengths via \(f(x)=|[x]\setminus I|\), nondecreasing, \(1\)-Lipschitz and fixing zero. Therefore each new drop is bounded by the sum of at most two original drops at old indices no smaller than its new index, giving
\[
                        \Gamma(R)\le2\Gamma.
\]
This only preserves small \(\Gamma\); it does not assert subpower maximal multiplicity.

The equal-row packet areas of \(E\) are at most \(\Gamma\) (indeed all chosen lengths are distinct). Its ordinary square supplies each \(\gamma_i\) by the [Young/strict-band criterion](kronecker-signed-gamma-short-arms.md#3-ordinary-short-column-payment-then-the-signed-core): from (2) and \(P=(1/2+o(1))A\), their heights \(\le H\) are \(<P/\Gamma\). There is no requirement that the signs available for the two different shapes agree.

The residual target \(\lambda_0\) (all unused columns) has width at most \(k+O(sB)\le3K\), height at most \(N^{1-\varepsilon}\), and the same Durfee size \(r\), because the first \(k\ge K>r\) columns stay. At size \(N_0\sim N\), it retains a polynomial margin in the asymmetric side condition by the calculation in §1. The large-Durfee medium theorem supplies both flips of \(\lambda_0\) in the square of \(R\), since \(\Gamma(R)\le 2\Gamma\). Combine it with one available occurrence sign of each \(\gamma_i\) by the signed Cartan row-union semigroup, transposing both source copies for the second cut. The fixed product of the two paid signs yields both signs of \(\lambda=\gamma_1+\gamma_2+\lambda_0\). Applying the argument separately to \(\lambda'\) if it meets (1) proves the stated second orientation.

## 4. Short-mass form and a fixture outside the medium theorem itself

For any \(0<\delta<\min(\epsilon_a/2,1/6)\) and fixed \(0<\epsilon_a<1/2\), assume both orientations have area at most \(N^{1-\epsilon_a}\) in columns of height \(\le N^{1/2-\delta}\). Set \(\xi=\delta\) and choose \(2\delta<\varepsilon<\min(\epsilon_a,1/2-\delta)\). Every column beyond \(K\) is short, since its height is at most \(N/(K+1)\). Every row beyond \(K\) likewise has length \(\le N^{1/2-\delta}\), so the number of such rows is bounded by the transpose's short area. Consequently \(h,w\le K+N^{1-\epsilon_a}\le N^{1-\varepsilon}\) eventually, and both actual orientations meet (1). Thus this theorem covers genuinely negligible short areas under the stated relation of exponents **without** the original asymmetric side assumption.

For a concrete family use \(D=(2j,j-1,\ldots,2,1^{j+1})\), the fat staircase with \(N=j(j+1)/2+2j\) and \(\Gamma=2j\) but maximal multiplicity \(j+1\asymp\sqrt N\). Start from the \(r\times r\) square \(r=\lfloor.8\sqrt N\rfloor\), make two linear shoulders as in the [medium fixture](kronecker-signed-gamma-medium-arms.md#5-exact-family-separating-the-previously-used-windows), and give the first \(\lfloor N^{1/20}\rfloor\) rows additional equal extensions of \(\lfloor N^{17/20}\rfloor\) boxes, and the first \(\lfloor N^{1/50}\rfloor\) columns additional equal extensions of \(\lfloor N^{9/10}\rfloor\) boxes. Specifically reserve those far extension areas first (both \(o(N)\)), then divide the remaining exterior area one-third among the first \(\lfloor r/3\rfloor\) rows and the rest among the first \(\lfloor r/4\rfloor\) columns as equally as possible, with larger amounts first. Add the far extensions afterward. The arms are disjoint and nonincreasing by construction. The width and height are \(\Theta(N^{17/20})\), \(\Theta(N^{9/10})\), so \(L\min(w,h)^2=\Theta(N^{13/5})\), far outside the original side condition. Both short areas are \(O(N^{23/25}+\sqrt N)=o(N^{19/20})\), since the far weights are of exponents \(9/10\) and \(23/25\), and the two earlier shoulder heights/widths are \(\Theta(\sqrt N)\) apart from at most one partial row or column per shoulder. Take \(\delta=1/100,\epsilon_a=1/20\). The far arms are also outside the exterior-area and product windows, as in the prior fat fixture; neither standard bounded-step nor previous short-column funding applies. Both actual orientations are double by the theorem here.

The ordinary large-column removal of the earlier universal-square argument left a bound on residual **area** and transposed the intermediate target. Here a small far area instead permits a source subset-sum interval calibrated to half the tail, and full equal-sum packet matching bounds **remaining column count**. This distinction is essential for the signed proof. No general assertion is made for dense far arms or for longest sides with no fixed power gap below \(N\).
