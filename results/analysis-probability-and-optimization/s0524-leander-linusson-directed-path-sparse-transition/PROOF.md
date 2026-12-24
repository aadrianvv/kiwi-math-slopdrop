# Distinct-endpoint directed paths: the exact sparse positive/negative transition

**Original question and scope.** Leander and Linusson, *Correlation of Paths Between Distinct Vertices in a Randomly Oriented Graph*, Math. Scand. 116 (2015), 287–300, [published §4, Conjecture 2, p. 295](https://journals.msp.org/mscand/article/download/389/388/420#page=9), conjectured positive correlation at every density in the fixed-edge-count model. Their Corollary 3.5 and Theorem 4.4 prove positive correlation at fixed nonvanishing edge density for large n. Here the edge density is of order 1/n: we give the exact covariance limit, including a genuine sign transition in the fixed-count model and a positive limit in the independent-edge model throughout the subcritical directed phase. The latter supports, but does not prove, their independent-edge Conjecture 1. The related [Alm–Janson–Linusson paper](https://www2.math.uu.se/~svantejs/papers/sj248.pdf) treats different events sharing an endpoint; its Fact 8.1 compares the independent model to an **average** over edge counts. A targeted search by exact title, authors, conjecture and sparse regime found no primary proof of the distinct-endpoint limits below; this is not an assertion of exhaustive priority.

## 1. Statement

Fix four different vertices s,a,t,b. Write I and J for indicators of directed paths from s to a and from t to b, respectively. Let M=n(n−1)/2. In the first model choose unordered edges independently with probability p_n and give each present edge an independent fair direction. In the second choose a uniform m_n-subset of the M unordered edges, again orienting each independently and fairly. Let q_n denote the marginal probability of a specified directed edge: p_n/2 or m_n/(2M), respectively. Suppose n q_n→μ with 0<μ<1. Then
\[
\begin{aligned}
n^3\operatorname{Cov}_{p_n}(I,J)
   &\longrightarrow \frac{\mu^3(2-\mu)^2}{(1-\mu)^5},\\
n^3\operatorname{Cov}_{m_n}(I,J)
   &\longrightarrow \frac{\mu^3(2-\mu)^2}{(1-\mu)^5}
                        -\frac{\mu}{(1-\mu)^4}.
\end{aligned} \tag{1}
\]
For fixed count, m_n/n→μ. The fixed-count limiting sign is the sign of
\[
 h(\mu)=\mu^2(2-\mu)^2+\mu-1.
\]
There is one root in (0,1), since h'(μ)=1+4μ(2−μ)(1−μ)>0 there and the endpoint signs differ. The actual covariance therefore is negative for all large n at every fixed μ below the root and positive for all large n at every fixed μ above it within (0,1). The statement does not give the sign exactly at the root or at μ=1. Complementing both indicators, as in the source, preserves covariance.

Even m=1 disproves the literal universal Conjecture 2: each individual event has probability 1/(2M) and the joint event is impossible. Equation (1) supplies the macroscopic sparse obstruction and the opposite regime, not just this finite counterexample. At equal marginal density p_n=m_n/M, it also gives
\[
 n^3(\operatorname{Cov}_{p_n}(I,J)-\operatorname{Cov}_{m_n}(I,J))
       \longrightarrow \frac{\mu}{(1-\mu)^4}>0.
\]
The pointwise comparison in the two sentences following Conjecture 2 in the published paper is thus reversed in this regime. Fact 8.1 of its reference [2] instead gives a nonnegative difference from the *binomial average* by the total-covariance identity.

## 2. Truncation and bound for path patterns

Choose constants μ<μ_+<1 and C sufficiently large, and put K=⌈C log n⌉. We may replace directed reachability by existence of a simple path of length at most K with error O(n^−10) in each event. Indeed, in the independent model, a breadth-first out-exploration discovers new vertices with a number of children stochastically bounded by an independent Bin(n,q_n) at each processed vertex. Tested pairs to undiscovered vertices are fresh because neither endpoint was previously processed. A uniformly subcritical branching process with this offspring bound has an exponential total-progeny tail, uniformly for n large: if it reaches k vertices its first k−1 explored offspring counts sum to at least k−1, and a fixed-parameter Chernoff bound applies. The existence of a reachable target with shortest path longer than K forces more than K vertices in the out-cluster. In the fixed-count model, couple by a uniform permutation of all unordered edges and shared independent directions. Choose the larger independent-edge law with parameter 2μ_+/n; its binomial count is at least m_n except with probability exponentially small in n, and it dominates the fixed-count graph on this event. Apply the same tail bound. Enlarging C absorbs its constant. All replacements in covariances of indicators therefore cost o(n^−3).

For later use consider at most four constituent simple paths of positive length at most K, on b_0=2 or 4 fixed distinct marked endpoints, all present as endpoints. The undirected union H has v vertices, e edges, c components and cycle rank j=e−v+c. All leaves are marked, and each component contains a marked vertex. Marked vertices are retained when suppressing all other degree-two vertices to form a multigraph core. The identity
\[
 \sum_{\deg x\ge3}(\deg x-2)=2(j-c)+\#\{\text{leaves}\}
\]
shows that the number of core vertices, and then that of core edges, is O(j+1). There are at most (CK)^{C_0(j+1)} pattern choices at this j, for absolute constants: index the core vertices, record core endpoints with multiplicity, record lengths up to 4K on core edges, and for each path record its itinerary with direction on core edges. Each path must run through a segment in full, since branch vertices or marked endpoints terminate it, and uses each segment at most once. This counts even cases in which separate paths demand conflicting directions on shared segments; one need not choose a sign on each degree-two vertex. A pattern with v vertices has at most n^{v-b_0} embeddings with the marks fixed.

Consequently, whenever the probability weight of an embedded tuple, including any forced-path probability being charged, is at most q_n^e, the sum over patterns with c−b_0−j≤−r is O(n^−r(log n)^{C_1}) for each fixed r used below. To see this, use \(n^{v-b_0}q_n^e\le n^{c-b_0-j}\) and sum at each possible c starting from the smallest allowed j; the ratio as j increases is at most (CK)^{C_0}/n. Here c and b_0 are bounded, so the polynomial in log n has a fixed exponent.

## 3. Covariance of path counts

Let X and Y count the eligible simple s→a and t→b paths. The probability of prescribing directions on r different unordered edges is \(Q_r=q_n^r\) in the independent model and
\[
 Q_r=\frac{(m_n)_r}{2^r(M)_r}\le q_n^r
\]
in the fixed-count model. Here (x)_r is the falling factorial.

First consider path pairs using disjoint unordered edges, with lengths k,l. In the independent model these terms contribute zero. For the fixed-count model, expanding the two falling factorials, uniformly for k,l≤K,
\[
 Q_{k+l}-Q_kQ_l
   =q_n^{k+l}
     \left[-kl(1/m_n-1/M)+O(K^4/n^2)\right]. \tag{2}
\]
Indeed for r≤2K, \(\log((x)_r/x^r)=-\binom r2/x+O(K^3/x^2)\) for both x=m_n,M; expanding the exponential adds at most O(K^4/n^2). For each fixed k,l the number of such pairs divided by \(n^{k+l-2}\) tends to 1: the leading count has mutually distinct internal vertices avoiding the four marks. The quotient is always at most 1. Since \(nq_n\le\mu_+\) eventually, summing (2) by domination gives the scaled limit
\[
 -\frac{1}{\mu}\left(\sum_{k\ge1}k\mu^k\right)^2
 =-\frac{\mu}{(1-\mu)^4}.
\]
The summed remainder after multiplication by n³ is O(K⁴/n).

Now suppose the pair shares at least one unordered edge. The union is connected. If it has a cycle, the bound in §2 makes its total intersection and product contribution O(n^−4(log n)^{C_1}), with b_0=4 and c=1. If the union is a tree, the product probability is at most \(q_n^{e+1}\), since at least one edge was used twice, again giving o(n^−3) by §2. Conflicting path directions have intersection probability zero.

In the remaining case the union is a tree and directions agree. Two paths in a tree intersect on a single segment, of edge length r≥1 here. Write its oriented ends as merge u and split v. The two incoming arms from s,t have lengths k_1,k_2≥0, not both zero, and the two outgoing arms toward a,b have lengths k_3,k_4≥0, not both zero. A zero means that the indicated endpoint is u or v itself. Except for these designated meetings, the segment and the four arms are disjoint. Conversely every such length specification gives exactly one abstract ordered pair, with four marks, and has exactly \((n-4)_{e-3}\) embeddings, where \(e=r+\sum k_i\). For fixed lengths, \(n^3(n-4)_{e-3}Q_e\to\mu^e\) in either model. The corresponding terms are bounded by \(\mu_+^e\), summable over all the lengths, and the cap K eventually allows every fixed choice. Thus the common positive limit is
\[
  \sum_{r\ge1}\mu^r
  \left(\sum_{\substack{k_1,k_2\ge0\\k_1+k_2>0}}\mu^{k_1+k_2}\right)^2
   =\frac{\mu}{1-\mu}\left(\frac1{(1-\mu)^2}-1\right)^2
   =\frac{\mu^3(2-\mu)^2}{(1-\mu)^5}. \tag{3}
\]

## 4. Reachability rather than multiplicity

A first-moment error would be too large here. Let \(U=X-\mathbf1_{\{X>0\}}\) and \(W=Y-\mathbf1_{\{Y>0\}}\). We show the covariance errors are all o(n^−3). We have \(0\le U\le\binom X2\), and two distinct simple paths between the same endpoints yield an undirected cycle. Hence \(E U,E W=O(n^{-2}(\log n)^{C_1})\). To estimate \(E UW\), consider two distinct paths of each kind. If their undirected union is connected it has a cycle; if disconnected it has two components, each with a cycle. Either case gives \(E UW=O(n^{-4}(\log n)^{C_1})\) by §2, and the same bound holds for \(\operatorname{Cov}(U,W)\) up to adjusting the log power.

For the cross term, fix an eligible simple t→b path P of length l. Construct \(G^P\) coupled to the original random oriented graph G and having its law conditioned on P. In the independent model simply prescribe the P edges. In the fixed-count model add the missing unordered P edges and remove the same number of unordered edges uniformly from the old present edges outside P. Overwrite all P directions. The resulting set of m_n−l outside edges is uniform by symmetry under permutations of unordered edges outside P, and surviving outside directions are still independent fair coins, since the displacement depends only on presence. This is the required conditional law.

Let \(\bar G\) be the union of the arc set of G and the specified arcs of P; it can contain both directions on P edges, and contains both G and \(G^P\). Conditional on G and P, \(\bar G\) does not depend on the choice of displaced edges. The function \(u(x)=x-\mathbf1_{\{x>0\}}\) is nondecreasing; thus
\[
 |U(G^P)-U(G)|\le (U(\bar G)-U(G))+(U(\bar G)-U(G^P)).
\]
Each difference is zero if \(\bar G\) has fewer than two eligible s→a paths. Otherwise, for either lower graph, it is at most the number of ordered pairs of distinct such paths S,T in \(\bar G\) with S missing in the lower graph. This follows because any missing path has at least one distinct companion in \(\bar G\), and the increment of u is bounded by the increment of path count. S then either uses an unordered P edge, or uses an outside edge displaced in the fixed-count construction. Thus there are two bounds.

* If S uses a P edge, the union of P,S,T is connected and contains a cycle, with all four marked vertices present. Its weighted contribution, summing over P as well, is O(n^−4(log n)^{C_1}) by §2.
* If S uses a displaced outside edge, conditional on G,P and the known S,T paths in \(\bar G\), this has probability at most \(Kl/(m_n-l)\), by uniformity of the removed set and a union bound over the outside edges of S. The unrestricted union of P,S,T has at least one cycle and at most two components, giving O(n^−3(log n)^{C_1}) by §2 before this additional O(K²/n) factor.

For both estimates, the weight of a fixed tuple before any displacement factor is at most \(q_n^e\): charge \(P(P\subset G)\le q_n^l\), and in the original G the e−l outside edges must have their specified directions, an event of probability at most \(q_n^{e-l}\). Ignore requirements inside P, where both directions might be available. Any incompatible outside direction requirements have probability zero. In particular the bounds used above depend on the full tuple only through valid path-pattern constraints.

Finally \(Y=\sum_P\mathbf1_{\{P\subset G\}}\) implies
\[
 |\operatorname{Cov}(U,Y)|
 \le\sum_P P(P\subset G)\,E|U(G^P)-U(G)|
 =o(n^{-3}).
\]
By symmetry the other cross term obeys the same estimate. It follows that the covariance of \(\mathbf1_{\{X>0\}},\mathbf1_{\{Y>0\}}\) equals that of X,Y up to o(n^−3). Together with §2, (2), and (3), this proves (1).
