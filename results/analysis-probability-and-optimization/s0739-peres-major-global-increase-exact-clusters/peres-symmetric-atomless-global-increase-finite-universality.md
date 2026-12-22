# Exact finite cut-pattern laws for atomless symmetric walks

Research manuscript, 19 December 2026. Independent review requested. This is a same-package strengthening of the [finite-variance rare cut-cluster law](peres-major-strict-weak-global-increase-exact-rare-cluster-law.md), but uses a finite combinatorial identity and requires **no moments at all**.

[Peres, *Points of Increase for Random Walks*, Theorems 1.1 and 2.3](https://www.math.stonybrook.edu/~bishop/classes/math331.F18/Projects/PointsOfIncrease.pdf) and [Bishop–Peres, §6.12](https://www.math.stonybrook.edu/~bishop/fractalbook.pdf#page=199) prove the order \(1/\log n\), including arbitrary symmetric increment distributions. The Sparre Andersen universality theorem gives the one-sided probability \(q_j=\binom{2j}{j}4^{-j}\) in the atomless symmetric case. [Francesco Mori, *Extreme value statistics of stochastic processes: from Brownian motion to active particles* (2022), §2.1.3, PDF pp. 66–67 and 176](https://www.lptms.universite-paris-saclay.fr/francesco-mori/files/2022/10/115500_MORI_2022_archivage.pdf#page=66) already proves the exact two-sided bridge probability by a Spitzer combinatorial transformation. We give an alternative signed-permutation wall-crossing proof, and then derive the distribution of all global increase points at every finite \(n\), plus the conditional cluster limits for arbitrary symmetric atomless laws. The bridge identity itself is prior. This does not claim an arbitrary atomic no-moment result, or a new answer for the already known order of the probability.

## 1. Two-sided bridge enumeration

For distinct labels \(1,\ldots,n\), attach positive magnitudes \(w_1,\ldots,w_n\). Assume they are generic in the sense that no nonempty signed subset has sum zero. Over the \(2^n n!\) signed permutations \(x_1,\dots,x_n\), write \(s_j=\sum_{i\le j}x_i\) and \(s_0=0\). Then exactly
\[
                        2^{\,n-1}(n-1)!
 \tag{1}
\]
of them have strict minimum at \(0\) and strict maximum at \(n\). Equivalently, all nonempty prefix sums and all nonempty suffix sums must be positive.

To see that the count is constant, vary the magnitudes within the positive orthant. The possible change surfaces are the finitely many signed-subset hyperplanes \(\sum_{i\in B}\epsilon_i w_i=0\), counting the same hyperplane only once if all signs reverse. Connect any two generic points by a path crossing these walls one at a time away from their intersections. Consider one such crossing. A changing signed permutation must have the wall's block as an entire prefix or suffix, with those specified signs up to global reversal on that block. It cannot be both when \(B\) is a proper subset, since labels are used only once. If it is the entire word and \(n\ge2\), no change of a successful permutation can occur there: an interior split has both prefix and suffix strictly positive at the wall whenever neither is zero, contradicting total sum zero. The singleton \(n=1\) assertion is immediate.

For a proper prefix or suffix block at the wall, replace that block by its **negated reversal**, keeping all other positions fixed. If the block's internal partial sums are \(b_i\) and its total is zero, the new internal partial sums are exactly \(b_{|B|-i}\) at the wall. Thus the set of whole-path intermediate heights inside the block is unchanged, and the paths outside agree at the wall. Every other required strict inequality holds at the wall in one word if and only if it holds in its partner. Meanwhile the zero-sum inequality for the changed prefix or suffix has opposite signs on either side for the two words. Since there is no other signed-subset zero at this crossing, all remaining inequalities have fixed signs in its neighborhood. The involution pairs every lost word with a gained word. This proves constancy.

Now choose superincreasing magnitudes \(w_j>\sum_{i<j}w_i\). A word is successful only if the largest magnitude has positive sign. Conditional on it sitting after \(r\) other positions and having positive sign, every prefix or suffix containing it is already positive. Therefore we need only positive strict prefixes on the left word and on the **reversed** right word. In each, a partial sum is signed as its largest magnitude; consequently the signs encountered at successive records in magnitude must all be positive. In a uniform permutation of \(j\) labels, the successive insertion ranks are independent uniform on their respective \(1,\dots,i\) ranges (the rank sequence is a bijection); each record indicator has probability \(1/i\). With independent fair signs the probability of positive signs at the records is
\[
         q_j=\prod_{i=1}^{j}\left(1-\frac1{2i}\right)
              =\binom{2j}{j}4^{-j}.
\]
Conditionally on the partition of labels to left and right their orders and signs are independent, and these probabilities do not depend on the label sets. The largest-label position is uniform. Thus the fraction of successful signed permutations is
\[
       \frac1{2n}\sum_{r=0}^{n-1}q_rq_{n-1-r}=\frac1{2n},
\]
using \(\sum q_j z^j=(1-z)^{-1/2}\). This proves (1).

Now let the increments be i.i.d. symmetric atomless real variables. Their absolute magnitudes are atomless; conditioning on all but one magnitude in each signed-subset sum shows the magnitudes are generic almost surely. The joint law is invariant under arbitrary permutation and independent sign flips. Applying (1) after randomizing by these operations shows that the probability \(p_n\) of the strict two-sided bridge is exactly \(1/(2n)\), for every \(n\ge1\). Strict and weak inequalities agree almost surely because ties of partial sums have probability zero.

## 2. The exact universal cut law

For \(0\le j_1<\cdots<j_k\le n\), the probability that all \(j_i\) are up-cuts is
\[
 q_{j_1}\,p_{j_2-j_1}\cdots p_{j_k-j_{k-1}}\,q_{n-j_k}.
 \tag{2}
\]
The event is the product of the reversed positive prefix event, the two-sided bridge events between successive times, and the positive suffix event, on disjoint increment blocks. Equations (1)–(2) determine the law of the whole random subset of cut times by finite inclusion-exclusion, independently of the increment distribution.

For a useful closed law include both endpoints and write \(\widetilde N_n\) for the number of cuts. Let \(B(z)=-\tfrac12\log(1-z)=\sum_{j\ge1}p_jz^j\). Formal generating series for the factorial moments of (2) give
\[
 \sum_{n\ge0}z^n\,\mathbb E[(1+w)^{\widetilde N_n}]
   =\frac{1}{1-z}\left(1+\frac{w}{1-wB(z)}\right).
 \tag{3}
\]
Indeed, for a nonempty selected set of \(k\) times the two end gaps contribute the generating function \((\sum q_jz^j)^2\); the \(k-1\) positive internal gaps contribute \(B^{k-1}\). In particular \(\mathbb E\widetilde N_n=1\), exactly at every \(n\).

Let \(R(n)\) count the number of renewals up to time \(n\) of the gap law with generating function \(F(z)=B(z)/(1+B(z))\), starting with no renewal counted at time zero. This is the proper gap law obtained by factoring the bridges at their first cut, as in §4 of the companion, since \(\sum p_j=\infty\). Subtracting the constant-generating series in (3) after substituting \(w=s-1\) gives the tail identity, for \(k\ge1\),
\[
 \sum_{n\ge0} z^n\mathbb P(\widetilde N_n\ge k)
   =\frac{B(z)^{k-1}}{(1-z)(1+B(z))^{k}}
   =\frac{(1-F(z))F(z)^{k-1}}{1-z}.
\]
The last series enumerates \(R(n)=k-1\) (the \((k-1)\)-st renewal has occurred, but the \(k\)-th has not). Thus the finite-\(n\) relation is
\[
       \mathbb P(\widetilde N_n\ge k)=\mathbb P(R(n)=k-1).
 \tag{4}
\]
In particular the rare-event probability is exactly the first-renewal tail, and asymptotically \(2/\log n\). This identity is for both endpoints included; the complete pattern formula (2) also gives the law upon deleting either endpoint.

## 3. No-moment conditional limits

All arguments in §§3–4 of the finite-variance companion use only \(q_j\sim c/\sqrt j\), \(p_j\sim L/j\), and the elementary path factorizations at cuts. Those inputs now hold for **every** symmetric atomless increment law, with \(c=1/\sqrt\pi\), \(L=1/2\), by the exact laws above. Hence conditional on any up-cut: the first cut on the \(n\)-scale is arcsine, the last lies within \(o_{\mathbb P}(n)\) of the first, the count divided by \(\tfrac12\log n\) is mean-one exponential, and the entire finite-dimensional log-window count law is the inverse Poisson extreme profile of the companion, independent of the normalized first time. Endpoint changes are \(O(n^{-1/2})\) in probability and do not affect these rare-event limits.
