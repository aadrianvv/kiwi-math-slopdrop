# The upper spectral tail from large positive weight deviations

This is the upper-tail counterpart to [the lower-tail counting theorem](LOWER-MERGE.md). It uses a different variational profile, with weights at least one.

## 1. Setting and statement

Use the same deterministic high-girth connected simple $d$-regular graphs, fixed $d\ge3$, counting-measure Laplacians, and one-time regular models as in the lower-tail note. Thus $t/\log n\to c\in(0,\infty)$, independent $N_e\sim\mathrm{Pois}(t)$, and either $W_e=N_e/t$ or independent conditional $\mathrm{Gamma}(N_e+1,\mathrm{rate}\ t+\beta)$ draws for fixed $\beta\ge0$. The corresponding cost on $[0,\infty)$ is $J_{\rm P}(w)=1-w+w\log w$ or $J_{\rm B}(w)=(1-\sqrt w)^2$, respectively, with $0\log0=0$. Write $\lambda_j^0$ and $\lambda_j^W$ for the true and noisy eigenvalues in increasing order, with all multiplicities.

Let $E_+=d+2\sqrt{d-1}$, and define
$$
 F_+(B)=\sup_{\substack{w\ge1,\ w=1\ \text{off a finite set}\\
                       \sum_eJ(w_e)\le B}}
          \sup\sigma_{\ell^2(\mathbb T_d)}(L_w),
 \qquad
 \theta_{n,k}^+=F_+\!\left(\frac{1-\log k/\log n}{c}\right),
 \quad 1\le k\le n .
 \tag{1}
$$
Let $\mu^+_{n,j}$ be the $j$th **largest** member of the multiset union of the true spectrum and the $n$ extra levels $\theta^+_{n,k}$. For $j\le n$ it is at least $E_+$. Let $N_0^+(x),N_W^+(x),D_+(x)$ count the true, noisy, and extra levels, respectively, **at least** $x$.

**Theorem.** For every fixed $x,h$ with $E_+<x-h<x+h$, with probability tending to one,
$$
 N_0^+(x+h)+D_+(x+h)
 \ \le\ \#\{i:\lambda_i^W>x\}
 \ \le\ N_W^+(x)
 \ \le\ N_0^+(x-h)+D_+(x-h).
 \tag{2}
$$
Consequently
$$
 \mathbb E\max_{1\le j\le n}
  \left|\max\{\lambda_{n-j+1}^W,E_+\}-\mu^+_{n,j}\right|
 \longrightarrow0 .
 \tag{3}
$$
For any deterministic $1\le m_n=o(n)$, clipping can be omitted in (3) if the maximum is restricted to $1\le j\le m_n$. No claim about exact counts at tied thresholds or fluctuations on shrinking scales is made.

## 2. The upper profile and weight tails

The unit tree top is $E_+$: bipartite sign conjugation sends $L_{1,T}$ to $2dI-L_{1,T}$, and the unit bottom is $d-2\sqrt{d-1}$. Both cost functions are continuous, strictly increasing and unbounded on $[1,\infty)$. At finite budget $B$ every weight lies below or at $J^{-1}(B)$ using the increasing branch, so $F_+(B)$ is finite and continuous at zero by the bound $2d\|w-1\|_\infty$ on the operator perturbation. For $0<B\le B'$ shrink the differences $w_e-1$ by the factor $B/B'$. Convexity gives cost at most $B$ and the change in norm is at most $2d(1-B/B')(J^{-1}(B')-1)$. Thus $F_+$ is continuous and nondecreasing everywhere. It tends to infinity, by increasing one edge and testing an endpoint indicator. Hence
$$
 A_+(y)=\min\{B\ge0:F_+(B)\ge y\},\qquad y>E_+,
$$
is positive, strictly increasing, and satisfies $F_+(A_+(y))=y$. Therefore
$$
 D_+(y)=\left\lfloor n^{1-cA_+(y)}\right\rfloor\qquad(y>E_+).
 \tag{4}
$$

The compact probability upper bounds and positive-neighborhood lower bounds of the lower-tail note's §2 hold also above one, by the same log mgfs and tilts. Put $Z_n=\max_e W_e$. For one fixed $s\in(0,1)$ the normalized log mgf of $t W_e$ is bounded by a constant $K$ for all sufficiently large $n$. Thus
$$
 \mathbb P(Z_n>u)\le (nd/2)\exp[t(K-su)]\le\exp(-stu/2)
 \quad (u\ge M)
 \tag{5}
$$
for some sufficiently large fixed $M>1$, since $(\log n)/t\to1/c$. In particular $Z_n\le M$ with probability tending to one and $\sup_{n\ {\rm large}}\mathbb E Z_n^2<\infty$. We may increase $M$ so that $M>J^{-1}(1/c)+1$. The estimates are under the joint count-and-draw law for the Bayesian model.

## 3. Adding true and rare high modes

Fix $x,h$ as in (2), and put $Q=\mathbf1_{[x+h,\infty)}(L_G)$. The polynomial
$$
 p_R(z)=(z/(x+h))^{2R}
$$
is nonnegative on $[0,2d]$, at least one for $z\ge x+h$, and has tree norm at most $r^{2R}$ with $r=E_+/(x+h)<1$. As in the localization fact of LOWER-MERGE.md, §2, for any union $S$ of bounded-diameter vertex sets at pairwise distances greater than $2R$, the principal submatrix of $p_R(L_G)$ on $S$ is block diagonal and each block agrees with the tree restriction for all large $n$. Consequently
$$
 \|P_S Q\|^2\le\|P_Sp_R(L_G)P_S\|\le r^{2R}
 \tag{6}
$$
where $P_S$ is the coordinate projection. This includes $Q=0$ if $x+h>2d$.

For any fixed $\eta>0$ the edges with $|W_e-1|>\eta$ have probability at most $n^{-\rho}$ for some $\rho>0$ by the two small tilts. In the adjacency of minimum endpoint distance at most $2R$, their components have bounded sizes with high probability: the expected number of connected $k$-sets of them is $O(n^{1-k\rho})$ for fixed $k$. Their endpoint sets therefore satisfy (6). On $Z_n\le M$, the contribution of such edges to $Q(L_W-L_G)Q$ has norm at most $2d(M+1)r^{2R}$. The remaining edges contribute at most $2d\eta$. Taking $\eta$ arbitrarily small and $R$ arbitrarily large but fixed proves $\|Q(L_W-L_G)Q\|=o_{\mathbb P}(1)$. Thus the noisy form on $\mathrm{ran}(Q)$ is at least $(x+h/2)I$ with high probability, without any rank assumption.

When $D_+(x+h)>0$, choose a finite tree profile of cost $a<A_+(x+h)$ with a finitely supported unit test of quotient above $x+3h/4$. Such a choice follows by continuity in the weights under a small shrinking of their differences from one, by $F_+(A_+(x+h))=x+h$, and by density of finite tests. Prescribe all incident edges near these positive values so that the quotient remains above $x+h/2$. Choose $R$ with $(2dM+x)r^R<h/4$. There are at least $n/C$ separated candidate tree balls whose test supports and one-neighborhoods have mutual distance greater than $2R$. The success events are independent with probability at least $n^{-ca'}$ for any fixed $a<a'<A_+(x+h)$ eventually. By (4) their mean count exceeds $D_+(x+h)$ by a factor tending to infinity; variance is at most the mean. Select that many successes with high probability. When the desired count is zero use the zero subspace.

The span $U$ of the selected tests has noisy form at least $(x+h/2)I$ by disjointness and absence of edges between supports. For $v\in U$, both $v$ and $L_W v$ are supported on the union of their one-neighborhoods. By (6), for $u\in\mathrm{ran}(Q)$,
$$
 |\langle u,(L_W-xI)v\rangle|
 \le (2dM+x)r^R\|u\|\|v\|\le(h/4)\|u\|\|v\|.
$$
The shifted form on $u+v$ is positive for every nonzero pair by the two diagonal margins. This proves directness and the lower count in (2), including coincidences of true and extra levels.

## 4. Excess-rank upper bound

Fix $A_+(x-h)<A<A_+(x)$, put $g=x-F_+(A)>0$, and choose $1<a_0<M$ so close to one that $a_0(x-h)<x$ and $2d(a_0-1)<g/2$. Raise every weight below $a_0$ to $a_0$, which can only increase eigenvalues. Mark all edges above $a_0$. The tree baseline $H_T=xI-a_0L_{1,T}$ is positive. For any retained finite edge pattern with exceptional weights $w_e\in[a_0,M]$ of cost at most $A$, let $M_S$ consist of the columns $\sqrt{w_e-a_0}\,b_e$, $b_e$ an oriented incidence vector. Raising the background to $a_0$ from one costs at most $2d(a_0-1)$ in operator norm. It follows that
$$
 H_T-M_SM_S^*\succeq(g/2)I,\qquad
 \|M_S^*H_T^{-1}M_S\|\le1-\xi,\quad \xi=g/(2\|H_T\|)>0.
$$

Choose a real square polynomial $P$ approximating $(x-a_0z)^{-1}$ on $[0,x-h]$ to uniform error less than $\xi/(8dM)$, by first approximating the inverse square root. Form components of the marked edges by minimum endpoint distance at most $\deg P$. With high probability the components have bounded size by the same fixed-size counting argument. On $Z_n\le M$, the number $b$ of marked edges belonging to components of cost greater than $A$ is at most $D_+(x-h)$ with high probability: for each fixed size below the component bound, count connected edge sets with weights in $[a_0,M]$ and total cost at least $A$. The compact-set upper bound gives expected number, even weighted by the fixed size, at most $n^{1-cA+o(1)}$. This is $o(D_+(x-h))$ when the exponent in (4) for $x-h$ is positive and tends to zero when that exponent is nonpositive. Apply Markov, having separately excluded the event of an oversized component or $Z_n>M$.

Use only the remaining components to form the column matrix $M_0$ with entries as in the tree construction. Its squared operator norm, and those of the corresponding tree column matrices, are at most $2dM$. The polynomial defect matrix $M_0^*P(L_G)M_0$ is exactly block diagonal by finite propagation. Each block agrees up to orientation signs with the corresponding tree block by the girth assumption. Thus its norm is at most $1-\xi+\xi/4$. Project onto the true spectral space $V$ of eigenvalues **strictly below** $x-h$ by $\Pi$. Since $P$ is nonnegative and $\Pi$ commutes with $L_G$,
$$
 0\preceq M_0^*\Pi P(L_G)\Pi M_0\preceq M_0^*P(L_G)M_0 .
$$
The inverse of $(xI-a_0 L_G)|_V$ may now replace $P$ on $V$ at additional cost at most $\xi/4$. Conjugation gives strict positivity of $xI-a_0L_G-M_0M_0^*$ on $V$. Intersect $V$ with the kernels of the $b$ discarded edge functionals. Restoring these edges leaves the same strict inequality on this intersection, whose codimension is at most $N_0^+(x-h)+b$. Undoing the raising of small weights preserves the strict upper form bound. Min–max gives the upper count in (2).

## 5. Ordered consequences

The extra levels are bounded above by $F_+(1/c)$, the true levels by $2d$, and on the event in (5) all noisy levels are at most $2dM$. Use (2) on a fixed grid with mesh $h>0$, at points above $E_++h$ and extending beyond these upper bounds. If two corresponding descending entries of the clipped noisy and merged lists differ by more than $4h$, a mesh point lies between them at distance greater than $h$ from both. The larger list has at least $j$ entries above that point with the relevant slack, the smaller has fewer than $j$, contradicting the appropriate side of (2). Let $h\downarrow0$. This proves uniform convergence in probability, upgraded to (3) by $\lambda_n^W\le2dZ_n$ and (5).

A finitely supported unit-weight tree test with quotient above $E_+-\epsilon$ exists by the unit tree top. Linearly many disjoint separated candidate copies attain noisy quotient above $E_+-2\epsilon$ with high probability by the convergence of each fixed list of edge weights to one. Their span gives the upper-tail unclipping on each $m_n=o(n)$, by min–max and the same moment bound. This is an assertion at the upper edge, not about the whole bulk by itself.
