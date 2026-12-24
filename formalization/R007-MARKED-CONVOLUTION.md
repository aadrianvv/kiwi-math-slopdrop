# R007: reducing two-partition comparison to a marked one-field convolution

**Scope.** Exact finite counting/probability identity, for the asymptotic proof on this branch. This does not claim a new asymptotic or an independently ranked result.

For fixed smaller Durfee side \(d\), write \(P_d(U,V)\) for the ordinary partition with that side and nonnegative wing multiplicities \(U_j,V_j\), \(1\le j\le d\). Define the integer marks and signed path
\[
 a=d^2+\sum j(U_j+V_j),\quad h=\sum j(U_j-V_j),\quad
 H_k=\sum\min(j,k)(U_j-V_j).
\]
Let \(N_{d,b}(a,h)\) count such partitions of size \(a\), imbalance \(h\), satisfying \(H_k+kb\ge0\) for every \(1\le k\le d\). Impossible integer marks have count zero (in particular, \(a-d^2-h\) must be even). At \(d=0\) only the empty partition contributes. The direction of \(H\) means “partition dominates its transpose” when \(b=0\); transposition exchanges this event with the conjugate-domination convention in R007. The imbalance changes sign under the exchange.

Take an ordered pair \((\lambda,\mu)\) of size \(n\), with larger or equal side \(d+w\) on the LEFT and smaller side \(d\) on the right. Fix the two unpaired tails \(x_i,y_i\) (row and column wing on the long side at index \(d+i\), \(1\le i\le w\)). Put
\[
 \Delta=2dw+w^2+\sum_{i=1}^{w}(d+i)(x_i+y_i),\qquad
 b_+=w+\sum x_i,\quad b_-=-w-\sum y_i .
\]
Then the number of these pairs with \(\lambda\) dominating \(\mu\) is
\[
 \boxed{\quad\sum_{a,h\in\mathbb Z}N_{d,b_+}(a,h)
                N_{d,b_-}(2n-\Delta-a,\ h+\Delta).\quad}
\]
Only finitely many summands are nonzero. To recover the total ordered count over all fixed sides and tails, sum the formula with weight 1 on \(w=0\) and 2 on \(w>0\). The extra factor is the bijection \((\lambda,\mu)\leftrightarrow(\mu',\lambda')\), swapping which diagram has the larger Durfee side while preserving ordered dominance. **These are ordered counts**. For unordered comparability probability R007 uses twice the ordered probability minus the identical-pair probability.

**Proof.** Denote the common first \(d\) wings by \((X_\lambda,Y_\lambda)\), \((X_\mu,Y_\mu)\). Re-pair them as the two independent sets of coordinates \(P_d(X_\lambda,X_\mu)\) and \(P_d(Y_\mu,Y_\lambda)\). This is a bijection for fixed tails and does not assume that conditioning preserves independence. Call their marks \((a_1,h_1),(a_2,h_2)\). Expanding the weighted sums gives
\[
 |\lambda|+|\mu|=a_1+a_2+\Delta,\qquad
 |\lambda|-|\mu|=h_1-h_2+\Delta .
\]
Both original sizes equal \(n\) exactly when \(a_2=2n-\Delta-a_1,\ h_2=h_1+\Delta\). By [the common-Durfee-cut identity](R007-COMMON-DURFEE-BRIDGE.md), the row inequalities through \(d\) are the first shifted path with bias \(b_+\); the reversed column inequalities through \(d\) are exactly the second with bias \(b_-\). These suffice even when the sides differ. For each pair of compatible marks, the independent choices counted by the two factors reconstruct both original diagrams uniquely. Sum over the first marks.

**Probability version.** If the common wings are independent under the same geometric tilt \(q\), replace \(N\) by the marked subprobability \(\Phi_{d,b}\) under the true two-wing product at side \(d\). The exact conditional-on-the-tails probability of both sizes and comparison is the same convolution with \(\Phi\) in place of \(N\). At \(w=0\) this uses shifted matching marks of two independent copies of one marked law, *not* the square of a persistence probability. After fixing individual sizes, none of the naive independence shortcuts is valid. In a local-limit use the pair \((a,h)\) lives on a covolume-two lattice; alternatively use the two uncompressed wing masses as marks to avoid the index. The endpoint term \(\Delta\) here is **not** the unpaired corner \(T=w^2+\sum i(x_i+y_i)\) of the terminal-cut representation: \(\Delta=T+d(2w+\sum(x_i+y_i))\). In the central unequal-side range that distinction need not vanish after normalization.

**Independent check route:** [check_r007_marked_convolution.py](checks/check_r007_marked_convolution.py) enumerates ordinary partitions and compares this convolution against all literal ordered dominance inequalities. Every size \(0\le n\le18\) agrees, including \(59\,507\) ordered pairs out of \(385^2\) at \(n=18\). The finite check is illustrative and not the proof. A usable persistence-weighted local limit for the marks, with the correct drift and tails, is still needed for a positive asymptotic prefactor.
