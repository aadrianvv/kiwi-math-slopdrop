# All-splits coefficientwise submultiplicativity of averaged cover polynomials

Let \(B_M(N)\) denote the exact mean number of configurations at prescribed complete local type \(N\) in a uniformly permuted \(M\)-cover of a finite Boolean factor graph. Suppose every allowed local relation is a chain in the coordinatewise order, after at most one fixed complement per variable. Then for every \(0\le m\le M\) and every profile \(N\),
\[
 \boxed{\quad
 B_M(N)\ \le\ \sum_R B_m(R)\,B_{M-m}(N-R).
 \quad} \tag{1}
\]
The sum is on empirical variable and factor profiles. Thus the averaged cover enumerators are coefficientwise submultiplicative at **every split**, not just when one side has one sheet. In particular, for every finite bipartite graph, the mean projected independent-set polynomials \(P_M\) satisfy \(P_M\preceq_{\rm coeff}P_mP_{M-m}\), with \(P_1\) the original independent-set polynomial. The hard-support mechanism is the chain condition, not a graph width or seam restriction. No comparison for each fixed cover is claimed.

This is a companion to [the one-sheet recursion and Bethe equivalence](watanabe-average-cover-bethe-type-equivalence.md). It is not the permanent inequality in [Huang–Kashyap–Vontobel, arXiv:2306.02280, Conjecture 28](https://arxiv.org/pdf/2306.02280#page=11): their matching factors are not Boolean chains in a common orientation. The comparison is different from [Watanabe 2026](https://arxiv.org/html/2610.14892v1#S1), which compares fixed covers to the trivial cover in structural base classes, not general random-cover splits. Targeted searches did not locate (1).

## 1. Exact split ratios and consistent hypergeometric laws

The cases \(m=0,M\) are equality with the empty type of size zero; assume \(0<m<M\). An inconsistent profile has \(B_M(N)=0\), so fix a consistent one. Set \(s=M-m\). For each original node (factor or variable) \(j\) and each split type \(r\) at that node, let
\[
 \lambda_j(r)=\frac{\prod_t \binom{N_j(t)}{r(t)}}{\binom M m}.
\]
This is the multivariate hypergeometric law of the counts in a uniformly chosen \(m\)-subset of the \(M\) prescribed local words. All split types have total \(m\); impossible counts have weight zero. The factorial formula (2) in the main note, or [Vontobel, arXiv:1012.0065v2, Lemma 29](https://arxiv.org/pdf/1012.0065v2#page=14), gives for every consistent split with \(0\le R\le N\),
\[
 \frac{B_m(R)B_s(N-R)}{B_M(N)}
  =\prod_a\lambda_a(R_a)\prod_v\lambda_v(R_v)^{\,1-d_v}. \tag{2}
\]
The factor follows from the identity
\(\binom m{R_j}\binom s{N_j-R_j}/\binom M{N_j}
=\prod_t\binom{N_j(t)}{R_j(t)}/\binom M m\).
At incidence \(a,v\), applying the coordinate \(v\) to each of the \(M\) words at \(a\) gives exactly the prescribed multiset at \(v\), by consistency of \(N\). Therefore \(\lambda_a\) has marginal \(\lambda_v\) on the induced splitting of the \(v\)-counts.

A Boolean variable split \(R_v\) is determined by its one-count \(r_v=R_v(1)\); restrict its alphabet to those \(r_v\) of positive hypergeometric weight. This is an integer interval, possibly a point, hence a finite chain. The next section shows that in each factor the vector of incident \(r_v\)'s determines its valid \(R_a\) uniquely. Consequently, summing (2) is exactly the partition function of a model on these count variables with factor potentials \(\lambda_a\) and unary potentials \(\lambda_v^{1-d_v}\). Its pseudomarginal with laws \(\lambda_a,\lambda_v\) is feasible by the incidence marginal calculation, and at that pseudomarginal the expected log potential cancels the Bethe entropy, as in the one-sheet recursion. It remains to show that the count-variable model is log-supermodular.

## 2. Hypergeometric chain factors are log-supermodular

Order the distinct allowed local words \(t^0<\cdots<t^k\). An incident Boolean coordinate is constant on this chain or flips from 0 to 1 at a unique transition \(i=1,\ldots,k\). Each transition has at least one coordinate that flips there. For a consistent allocation, a constant coordinate has count 0 or \(m\), and all coordinates flipping at transition \(i\) have the same count \(c_i\), necessarily the number of selected words of types \(t^i,\ldots,t^k\). Set \(c_0=m\) and \(c_{k+1}=0\). Thus
\[
 R_a(t^i)=c_i-c_{i+1}\qquad(0\le i\le k).
\]
In particular the local split type is unique whenever it exists; all validity flags besides equality and constant pins are precisely the difference bounds \(0\le c_i-c_{i+1}\le N_a(t^i)\).

The factor is therefore, up to the fixed factor \(1/\binom M m\), the product of
\(\binom{N_a(t^i)}{c_i-c_{i+1}}\) on representative count coordinates, times the indicators of the equality and constant pins just described. Binomial sequences extended by zero are log-concave with interval support. For any such sequence \(b\), the kernel \(b(x-y)\) on two integer chains is TP2: if \(x\le x'\), \(y\le y'\), the same-order differences \(x-y,\ x'-y'\) are a more balanced pair with the same sum as \(x-y',\ x'-y\). If the latter pair lies in the support, discrete log-concavity gives the product comparison, and otherwise the right side is zero. TP2 is exactly log-supermodularity for a two-chain kernel. Equality and pinned supports are closed under coordinatewise meet and join, so their indicators are log-supermodular. Products are log-supermodular. This covers \(k=0\), zero entries of \(N_a\) (binomial support just one), and all endpoint count values.

For completeness the Bethe lower bound for the finite-chain count alphabets is the standard distributive-lattice extension pointed out by [Ruozzi 2013, introduction](https://arxiv.org/pdf/1309.6859#page=1). Encode an ordered alphabet by its nested threshold bit strings, and impose the valid-encoding indicator at each variable. Their set is a chain, and the log-supermodular factor potentials extended by zero off encoded tuples stay log-supermodular, since the embedding preserves meet and join. Every cover of the **original count model** becomes a cover of the encoded Boolean model by using the same incidence permutation on all bits of that variable, and the identity within the encoding constraint. Partition functions agree exactly in base and in these synchronized covers. Ruozzi's Boolean cover bound thus bounds every original count-model cover by the trivial one. Apply Vontobel's cover-average characterization of the Bethe partition function to the **original count model**. It yields the desired finite-chain lower bound without replacing an entropy of a joint bit block by a sum of its bit entropies.

Apply that bound to the feasible hypergeometric pseudomarginal above; its Bethe log-value is zero. The sum on the right of (2) over all consistent split profiles is at least 1. This proves (1). For bipartite independent sets, the fixed complement on one side turns edge factors into implication chains, and joint empirical types are determined by the vertex counts in each part of the split. Thus the convolution on complete profiles becomes the usual product of the vertex-occupation polynomials, as claimed.
