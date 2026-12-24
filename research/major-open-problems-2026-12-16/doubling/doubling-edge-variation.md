# A five-regular Ollivier strip with strict growth of every uniformly weighted gradient variation

**Status.** This obstructs an edge-semigroup approach, not volume doubling. It is a simultaneous norm obstruction, not the statement that an individual edge lacks an optimal transport plan.

Let \(P\) denote simple random walk, \(Q=(I+P)/2\), \(P_t=e^{t(P-I)}\). On a graph with unoriented edge set \(E\), put
\[
                 V_w(f)=\sum_{e=xy\in E}w_e|f(x)-f(y)|.
\]
There is a connected infinite simple 5-regular graph with nonnegative half-lazy Ollivier curvature such that for **each** \(T=P_t\), \(t>0\), or \(T=Q^k\), integer \(k\ge1\), no weights \(0<c\le w_e\le C<\infty\) give
\[
                  V_w(Tf)\le V_w(f)
        \quad\text{for all finitely supported real }f.                    \tag{1}
\]
The graph has linear growth. The failure persists even if the weights are chosen separately for the specified time.

## 1. The strip and its transport certificate

At each height \(n\in\mathbb Z\), take a hub \(H_n\) and three spokes \(S_{n,i}\), \(i=1,2,3\). Join the hub to all its spokes. Between successive heights join the hubs, and join \(S_{n,i}\) to \(S_{n+1,j}\) precisely for \(i\ne j\). These are all the edges. Each vertex has degree five. In fact the graph is bipartite, by parity of height plus the indicator of being a spoke. Its bounded layer size and the hub rail give uniform linear volume growth.

For an edge \(x\sim y\), cancel one unit at each endpoint in the laws \(10Q_x,10Q_y\), and send four units from x to y. The remaining four neighbors on either side (excluding the opposite endpoint) need a matching of total length at most six.

* From \(H_0\) to \(S_{0,i}\), write \(j,k\) for the other indices. Match \(H_{-1},H_1\) to \(S_{-1,j},S_{1,k}\), respectively, then send \(S_{0,j}\) to \(S_{-1,k}\) and \(S_{0,k}\) to \(S_{1,j}\). All four distances are one.
* From \(H_0\) to \(H_1\), match the spokes by any derangement of their indices. Match \(H_{-1}\) to \(H_2\) along the rail. The cost is six.
* From \(S_{0,i}\) to \(S_{1,j}\) with \(i\ne j\), let \(k\) be the remaining index. Match \(H_0\) to \(H_1\), \(S_{1,k}\) to \(S_{2,i}\), and \(S_{-1,j}\) to \(S_{0,k}\), each at distance one. Send \(S_{-1,k}\) to \(S_{2,k}\) by the three-step path through the two endpoints. The cost is six.

This exhausts all edge types up to reflection and translation, establishing the curvature hypothesis.

## 2. The two height laws differ for every positive time

For either operator T, let \(Z_H,Z_S\) have the respective final height laws from height zero at the hub and at any spoke. Translation and permuting the three labels preserve the graph. Thus at any initial height n the two final height laws are \(n+Z_H,n+Z_S\).

The height is a martingale. In one P-step the conditional second moment of its increment is \(2/5\) at a hub and \(4/5\) at a spoke. The hub/spoke transition matrix is
\[
          \begin{pmatrix}2/5&3/5\\1/5&4/5\end{pmatrix}
\]
with nontrivial eigenvalue \(1/5\). The corresponding matrix for Q has nontrivial eigenvalue \(3/5\), and the increment second moments are halved. Subtracting the two expectations of the accumulated conditional variances gives
\[
   \mathbb E Z_S^2-\mathbb E Z_H^2=
   \begin{cases}
      \displaystyle\frac15\sum_{j=0}^{k-1}(3/5)^j
               =\tfrac12(1-(3/5)^k),&T=Q^k,\\
      \displaystyle\frac25\int_0^t e^{-4s/5}\,ds
               =\tfrac12(1-e^{-4t/5}),&T=P_t .
   \end{cases}
\]
The second identity also follows by averaging the P-step sum over a Poisson number of steps. Both differences are strictly positive, so the distribution functions differ at some integer.

## 3. Averaging the weights and retaining finite supports

Suppose (1) holds. All height translates of w have the same property by translation invariance of T, and so do their averages over shifts between \(-N\) and N. By sequential compactness on the countable edge set, a subsequence converges pointwise to weights \(\bar w\in[c,C]\), invariant under height translation by the vanishing relative boundary of the averaging intervals. Fatou on the left side and finite support on the right give (1) for \(\bar w\).

Let A be the sum of \(\bar w\) over the seven edges between two consecutive layers, and B the sum over the three hub-spoke edges of one layer. Both are positive. Test
\[
               f_R=\mathbf1_{\{-R\le n\le R\}},\qquad R\ge1.
\]
Then \(V_{\bar w}(f_R)=2A\). Put
\(u_b(n)=\mathbb P(-R\le n+Z_b\le R)\), \(b=H,S\). These are the values of \(Tf_R\). They vanish as \(|n|\to\infty\), and \(u_b(0)\to1\) as \(R\to\infty\). Every vertical edge type joins the same two vertex types H–H or S–S, so the sum of its absolute differences over translates is at least \(2u_b(0)\) by telescoping. The vertical contribution therefore has limit inferior at least \(2A\). Choose an integer m for which
\(\delta=|\mathbb P(Z_H\le m)-\mathbb P(Z_S\le m)|>0\). At level \(n=R-m\) the horizontal contribution tends to \(B\delta\). This contradicts (1).

## 4. Consequence for edge transfer

Fix one orientation of each edge and write \(\nabla f(e)\) for its signed difference. Even allowing a signed matrix K with arbitrary propagation, the intertwining \(\nabla T f=K\nabla f\) cannot hold together with
\[
                   \sum_e w_e |K(e,e')|\le w_{e'}
                        \qquad\text{for every }e'
\]
for any such weights: summing the triangle inequality would give (1). In particular one cannot impose this column condition simultaneously with the row condition \(\sum_{e'}|K(e,e')|\le1\) motivated by individual optimal transports. This also rules out a symmetric row-contractive signed transfer.

This does not rule out operator bounds by a constant greater than one, degenerating edge weights, larger state spaces, or other analytic approaches to the diffusion problem.

The obstruction concerns total variation of the **function across spatial edges**, not total-variation distance between two heat-kernel probability laws. It is also compatible with the Lipschitz contraction of the heat semigroup under nonnegative Ollivier curvature; see [Münch, *Non-negative Ollivier curvature on graphs*](https://www.sciencedirect.com/science/article/pii/S0021782422001714).
