# The Aldous–Fill stationary cover-time bound for rank-one bipartite chains

17 December 2026. This proves a scoped case of [Aldous–Fill Open Problem 6.30, §6.6.4](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch6.S6.html), not the full reversible-chain conjecture.

**Theorem.** Let \(A,B\) be disjoint nonempty finite vertex classes of sizes \(a,b\), \(n=a+b\). Across the bipartition use conductances \(w_{ij}=\alpha_i\beta_j\) with every factor positive; there are no edges within either class except arbitrary holding weights \(s_x=w_{xx}\ge0\). For the discrete-time walk with transition probabilities proportional to conductances and stationary initial law \(\pi\), let \(C\) be the first time all vertices have been visited, counting the start at time zero. Then
\[
\mathbb E_\pi C\ge (n-1)H_{n-1}.
\]
The inequality is strict for \(n\ge3\). For \(n=2\) equality holds exactly at zero holding weights.

## 1. Remove nonuniform within-class draw weights in the loopless model

First set all holding weights to zero, and normalize each factor list to sum one (a common conductance scaling changes nothing). The class of the stationary initial vertex is an independent fair coin; within the initial class it has that class's factor distribution. All subsequent class visits alternate strictly. Thus using two independent iid coupon streams, with distributions \(\alpha,\beta\) and starting phase an independent fair coin, exactly reproduces the loopless walk, including time zero.

In any fixed number of iid draws from one class, the probability of having seen all its labels is maximal for the uniform distribution. To see this, average the probabilities \(p,q\) of two labels, leaving their sum fixed. Condition on the draws outside the pair and the count \(k\) of draws in the pair. When \(k=0\) complete coverage is impossible. When \(k\ge1\), the conditional probability of seeing both labels is
\[
1-\left(\frac{p}{p+q}\right)^k-\left(\frac{q}{p+q}\right)^k,
\]
maximized when the two probabilities agree. Iteratively averaging largest with smallest converges to the uniform vector: the squared deviations from the mean decrease by half their squared difference at each step. Finite-time covering probability is continuous in the vector. Given a phase and time, the two streams have prescribed lengths and the corresponding coverage events are independent. Therefore the two uniform factor lists can only decrease the loopless stationary cover time in stochastic order. It remains to prove the expectation bound for the uniform walk on \(K_{a,b}\).

## 2. Larger-side bias of the last of a uniformly chosen target set

Suppose \(a\le b\). For each \(1\le j\le n\), choose a uniform \(j\)-subset \(S\) of the vertices, independently of the walk. In the uniform loopless model just described, the probability its last-discovered target lies in \(B\) is at least \(1/2\).

To prove this, first enlarge \(A\) to \(A^+\) of size \(b\). On two iid uniform size-\(b\) streams, start with the same independent fair phase. For a fixed \(j\), the conditional probability \(h(k)\) that the last target lies in \(B\) given \(k\) targets in \(B\) depends only on \(k\), by exchangeability within each class. It is nondecreasing in \(k\): couple by nested increasing target lists in \(B\) and nested decreasing lists in \(A^+\), leaving the streams and phase unchanged. The maximum first-hit time of the former can only increase and that of the latter only decrease (an empty class maximum is set to \(-\infty\)). With a uniformly chosen \(j\)-set on the enlarged population, balanced phase symmetry makes the probability exactly \(1/2\).

Now choose the uniform \(j\)-set \(S\) only on \(A\cup B\), while still running the enlarged walk. Its count of \(B\)-targets is stochastically no smaller than in the balanced experiment: use one independent uniform random permutation of \(A^+\cup B\), and take its first \(j\) labels before and after deleting \(A^+\setminus A\). Deleting only excluded \(A^+\)-labels does not remove any earlier \(B\)-label from the first \(j\) slots. By monotonicity of \(h\), the same lower bound \(1/2\) holds for the enlarged walk with the restricted target set \(S\).

Finally delete all draws of excluded labels from the \(A^+\)-stream, retaining an iid uniform \(A\)-stream independent of the \(B\)-stream, of the first phase, and of \(S\). Alternate using the very same first phase, so time \(2r\) and \(2r+1\) are allocated to the same classes as before. The first-hit index of any \(A\)-target in its own stream can only decrease, and the index of each \(B\)-target is unchanged. If a \(B\)-target was last, it still is. This proves the larger-side bias in the actual walk.

## 3. Matthews's random-order identity and the constant term

On \(K_{a,b}\), for a target \(v\) in a class of size \(s\) and \(x\ne v\), the hitting expectation \(H(x,v)\) equals \(2s\) if \(x\) is in the target class and \(2s-1\) otherwise: draws of the target's class are spaced by two, and the number required is geometric of mean \(s\). In particular \(H(x,v)\ge 2s-1\).

Take an independent uniform permutation \((J_1,\ldots,J_n)\) and let \(C_j\) be the time when every member of \(S_j=\{J_1,\ldots,J_j\}\) has been seen. Conditional on the ordered list, \(C_{j-1}\) is a stopping time. For \(j\ge2\),
\[
 \mathbb E(C_j-C_{j-1})=
 \mathbb E\big[\mathbf1_{\{\tau_{J_j}>C_{j-1}\}}H(X_{C_{j-1}},J_j)\big].
\]
Indeed on the event indicated, which is measurable at \(C_{j-1}\), the remaining duration is the next hitting time of \(J_j\). For each realization of the path and unordered set \(S_j\), the last target \(L_j\) is unique, and \(J_j\) is uniform on \(S_j\) independently of the path. The indicator is exactly \(\mathbf1_{\{J_j=L_j\}}\); on it the two vertices in \(H\) are distinct. Hence
\[
 \mathbb E(C_j-C_{j-1})\ \ge\
 \frac1j\,\mathbb E\big[2|\operatorname{class}(L_j)|-1\big]
 \ \ge\ \frac{n-1}{j}
\]
by §2 and \(a\le b\).

The \(j=1\) constant term is necessary. Against a fixed target \(v\) in a class of size \(s\), the stationary start is in the other class with probability \(1/2\), and given its own class is uniform. Consequently \(\mathbb E_\pi\tau_v=(2s-1)/2+(1-1/s)2s/2=2s-3/2\), and
\[
 \mathbb E C_1=2(a^2+b^2)/n-3/2\ \ge\ n-3/2.
\]
Summing gives the explicit loopless uniform lower bound
\[
 \mathbb E_\pi C
 \ \ge\ (n-1)H_{n-1}+\frac12-\frac1n+\frac{(b-a)^2}{n}.
\]
This proves the claim for zero holdings, including strictness via §1. No arbitrary-start assertion at the full constant is needed below.

## 4. Arbitrary holding weights

Use the standard occupation-time lift (compare [Goel, Lemma 2.2(2b)](https://hexagonmath.org/pdf/2612.00837v1#page=8)), with a direct proof here. Let \(d_x=\sum_{y\ne x}w_{xy}\), \(D_0=\sum_x d_x\), \(s=(s_x)\), and let \(G_{xi}=\mathbb E_x N_i/d_i\), where \(N_i\) is the number of visits to \(i\) *before* its loopless walk covers the full graph. The matrix \(G\) is symmetric and entrywise nonnegative. In fact
\[
 d_x\mathbb P_x(X_t=i,\ C>t)=d_i\mathbb P_i(X_t=x,\ C>t)
\]
by reversing paths of \(t\) steps under edge balance; the range being proper is unchanged by reversing. Summing and dividing by \(d_xd_i\) proves the symmetry. With holdings, the embedded jump chain is unchanged and a pre-cover visit at \(i\) waits a geometric number of steps of mean \(1+s_i/d_i\) for its next jump, so
\[
 \mathbb E_\pi C=\frac{(d+s)^\mathsf T G(d+s)}{D_0+\sum_i s_i}.
\]
Thus a loopless stationary bound \(D_0^{-1}d^\mathsf T Gd\ge M\), together with the loopless arbitrary-start bound \((Gd)_x\ge M/2\), lifts to the same stationary bound \(M\): expand the numerator, use symmetry for the mixed term and \(s^\mathsf T Gs\ge0\). A strict loopless stationary bound stays strict by this proof.

Here \(M=(n-1)H_{n-1}\). We check the required arbitrary-start half-bound for all positive factors. Again \(a\le b\). From any fixed start, the entirely unseeded opposite class of size \(r\) requires at least \(rH_r\) iid draws in expectation, by the coupon averaging argument of §1; its draws occur at times \(1,3,\ldots\), giving mean cover at least \(2rH_r-1\). If the start is in \(A\), or if \(a=b\), this gives \(r=b\). Since \(n-1\le 2b-1\), \(H_{n-1}\le2H_b\) and \(H_b\ge1\) show \(2bH_b-1\ge M/2\). If the start is in the strictly larger class \(B\), its \(b-1\) other labels are unseeded. Ignoring draws of the initial label leaves an iid stream on those labels, so the expected number of subsequent \(B\)-draws to see them is at least \((b-1)H_{b-1}\). Those draws are at times \(2,4,\ldots\). Now \(n-1\le2(b-1)\) and \(H_{2(b-1)}\le2H_{b-1}\) give \(2(b-1)H_{b-1}\ge M/2\). This proves the hold lift. For \(n=2\) the underlying walk alternates deterministically, \(\mathbb E_x C^0=1\) at each vertex, and the mixed term is strictly more than needed whenever some \(s_i>0\).

## Prior and exact scope

The original Aldous–Fill problem concerns arbitrary finite irreducible reversible chains. Their [Chapter 7 §7.2](https://stat-www.berkeley.edu/pub/users/aldous/RWG/Book_Ralph/Ch7.S2.html) gives the known bound for arc-transitive graphs, covering the balanced unweighted bipartite case by symmetry. For \(a\ne b\), the two directions on a bipartite edge cannot lie in the same arc orbit because their endpoints have different degrees; arbitrary product weights need not preserve vertex symmetries even if \(a=b\). The weighted star boundary is a prior weighted-tree case. [Goel's recent Theorem 1.6](https://hexagonmath.org/pdf/2612.00837v1#page=5) treats rank-one weighted **cliques** with holding weights, not zero within-class edges. The distinct ingredient here is the alternating two-stream bias in §2, not an application of the failed global Kron-gap inequality, a new local perturbation result, or a claim for arbitrary bipartite conductance matrices.
