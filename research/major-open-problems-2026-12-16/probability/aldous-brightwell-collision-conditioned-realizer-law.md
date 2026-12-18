# A total-variation description of the two realizers in an Aldous–Brightwell collision

Research proof, 18 December 2026. Not externally refereed. Same Aldous–Brightwell package; not a new resolution of Subproblem 4.

**What was already proved.** The [existing coincidence theorem, §§1 and 3, especially (5)–(6)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/discrete/aldous-brightwell-exact-poset-coincidence-probability.md) resolves [Aldous–Brightwell Subproblem 4](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf#page=5), with \(p(n)\sim 3e/(n!)^2\), and [the all-palette refinement](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/discrete/transitive-colorings-exact-inverse-and-poset-collisions.md) gives the \(O(1/n)\) relative error. The companion below interprets the existing weighted root counts as an explicit sampler in total variation, and contrasts them with the unconditioned typical realizer law. It does not address the limit constant for largest coincident subsets.

Choose independent uniformly random ordered pairs of total orders \((L_1,L_2)\) and \((L'_1,L'_2)\) of the same \(n\) labels. Say there is a collision if \(L_1\cap L_2=L'_1\cap L'_2\). Normalize by relabeling \(L_1\) as the identity. A permutation below is the value-rank vector of the second order in that first order. The total variation error between the following experiment and the full joint normalized four-order law conditional on collision is \(O(1/n)\):

* With probability \(2/3\), draw independent \(A\sim{\rm Poisson}(1)\) and \(D\sim{\rm Poisson}(2)\). With \(k=n-A-D\), choose a uniformly random simple permutation on \(k\) blocks. Here simple means no proper interval of size greater than one, simultaneously consecutive in positions and in values. Choose uniformly disjoint sets of \(A\) and \(D\) positions from the \(k\) blocks; inflate the first set by ascending pairs (12), the second by descending pairs (21), and leave the other blocks as singletons. This gives \((L_1,L_2)\). For \((L'_1,L'_2)\) use the same block-order pair or its swap with equal probability; in each descending-pair block independently choose which of the two local orders goes first, equally likely, and retain the common order of each ascending pair.
* With probability \(1/3\), draw \(A\sim{\rm Poisson}(1)\), set \(D=0\) and \(k=n-A\). The skeleton of \((L_1,L_2)\) is the decreasing permutation of the \(k\) blocks. Inflate a uniformly selected \(A\) of the blocks by ascending pairs. For \((L'_1,L'_2)\) use a uniformly random first order of the blocks and exactly its reverse as the second, retaining the common order inside every ascending pair.

On impossible count outcomes (too few blocks or no such simple permutation) one may redraw, altering the law by \(o(1/n)\). To restore the original labeling after normalized sampling, choose \(L_1\)'s label order uniformly and independently; the conditional experiment has that same invariance.

## 1. Unconditioned typical realizers

Write \(R\) for the number of ordered total-order pairs realizing an unconditioned random intersection. Its law has total variation distance \(O(1/n)\) from \(2^{1+{\rm Poisson}(1)}\). To see this, the expected number of proper intervals of size \(m\) of a uniform permutation is \((n-m+1)^2/\binom nm\). Summing over \(3\le m\le n-1\) is \(O(1/n)\): handle \(m=3,4,n-4,\ldots,n-1\) individually and bound the others by \(n^3/\binom n5\). Two overlapping size-two intervals force a size-three interval, since their three distinct neighboring values must form a monotone consecutive run. Outside the exceptional event compress all size-two intervals. The quotient is simple, since any proper nontrivial interval of the quotient would lift to a forbidden longer interval or a size-two interval that should already have been compressed. It has at least \(n/2\) blocks, and for large \(n\) the Gallai orientation formula (see existing §1, also [Ille–Rampon](https://combinatorialpress.com/ars-articles/volume-078-ars-articles/a-counting-of-the-minimal-realizations-of-the-posets-of-dimension-two/)) gives \(R=2^{1+D_n}\), where \(D_n\) is the number of descending size-two intervals.

Index a descending adjacency by the value bond \(j+1\) immediately before \(j\). Any specified \(a\) distinct bonds collapse into descending chains; the joint probability of all these requirements is \((n-a)!/n!\). Hence \(\mathbb E(D_n)_a=(n-a)_+/n\) for every \(a\ge0\). The inverse factorial-moment formula
\[
 \mathbb P(D_n=k)=\frac1{k!}\sum_{j\ge0}\frac{(-1)^j}{j!}\mathbb E(D_n)_{k+j}
\]
follows by the binomial theorem and is finite on the left model. The analogous Poisson(1) formula has all factorial moments 1. The total \(L^1\) difference is bounded by
\(\sum_{k,j\ge0}(k+j)/(n k!j!)=2e^2/n\).
Together with the size-three-and-larger interval event this proves the total variation estimate. The mean of the limiting law is \(2e\), whereas the existing coincidence theorem gives \(\mathbb E R\to3e\). The rare skew-root configurations below supply the remaining \(e\) to the unconditioned mean.

## 2. The collision tilt and the sampler's total variation bound

Conditional on collision the first normalized permutation has law proportional to \(R(\pi)\), where \(R(\pi)\) is its realization multiplicity. Conditional on that first permutation, the second ordered presentation is uniform among its \(R(\pi)\) realizers. Use the existing canonical root decomposition: direct sum, skew sum, or simple skeleton. The total weight of configurations with any child of size at least three is \(O(n! /n)\) by the displayed bound (5) and its uniform tail summation in the prior proof. The total weight \(\sum_\pi R(\pi)\) is asymptotic to \(3e n!\), so those configurations cost \(O(1/n)\) in the collision law.

With every child of size one or two, write \(a,d\) for the counts of ascending and descending pairs, \(r=a+d\), \(k=n-r\). The exact prime-root weight divided by \(n!\) is
\[
  \frac{2s_k}{k!}H_{n,r}\binom ra\,2^d,\qquad
  H_{n,r}=\binom{k}{r}\frac{k!}{n!}
         =\frac1{r!}\prod_{j=0}^{r-1}\left(1-\frac r{n-j}\right),
\]
where \(s_k\) counts simple permutations, and inadmissible choices contribute zero. This is the term in existing (6) refined by the two binary types. For a skew root only \(d=0\) is allowed, and its weight divided by \(n!\) is \(H_{n,r}\). A direct root only permits descending pairs and has extra factor \(1/k!\) compared to \(2^rH_{n,r}\), so its total normalized weight is \(o(1/n)\) (on these configurations \(k\ge n/2\)). For \(r\le n/2\),
\[
 0\le \frac1{r!}-H_{n,r}\le \frac{2r^2}{n\,r!}.
\]
This follows by summing the deficits of the product factors, each in \([0,1]\). Also \(s_k/k!=e^{-2}+O(1/k)\), by [Albert–Atkinson–Klazar, Theorem 5](https://arxiv.org/pdf/math/0304213#page=9). Thus in the prime and skew cases the weights divided by \(n!\), viewed as finite measures on the root type and counts, differ in total \(L^1\) by \(O(1/n)\) from, respectively,
\[
 \big(2e^{-2} 2^d/(a!d!)\big)_{a,d\ge0},\qquad
 \big(1/a!\big)_{a\ge0,\ d=0}.
\]
Indeed the error bounds sum against factorial tails (with at most the polynomial factor \(1+r^2\)); the portions with \(r>n/2\) are superexponentially small and are zero in the actual counts. The two displayed finite measures have masses \(2e\) and \(e\). Normalizing produces the claimed probabilities \(2/3,1/3\) and independent Poisson counts in the first case. In particular in the skew component \(R=(n-A)!\) exactly under the sampler, and in the simple component \(R=2^{1+D}\).

At fixed valid root type and binary counts, the first permutation's conditional law is exactly uniform over the permitted skeletons and placements and over binary type assignments relative to counts: all such permutations have the same multiplicity under the product orientation rule. The uniform conditional second realization has exactly the independent orientation choices of the sampler. Indeed the empty quotient has a single orientation, the prime inversion quotient has its two opposite orientations, and the complete quotient has all \(k!\) transitive orientations, each giving a block order. A binary ascending pair is a comparable pair, and a binary descending pair permits the two contrary local orientations. Together with the weight comparison, identical conditional kernels transfer the \(O(1/n)\) total variation bound to the full normalized four-order presentations. This gives a conditional structural law, not merely the already-known coincidence probability.
