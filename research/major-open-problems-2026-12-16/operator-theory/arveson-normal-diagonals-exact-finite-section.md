# Arveson's critical normal diagonals: an exact finite-section criterion

## 1. Statement and priority

[Arveson, *Diagonals of normal operators with finite spectrum*, 2006 preprint / PNAS 2007](https://arxiv.org/pdf/math/0606321#page=17), Theorem 6.1 and the final paragraph of §7, gives an index obstruction for the rapidly accumulating diagonal sequences of a normal operator whose finite spectrum equals its essential spectrum and consists of the vertices of a polygon. The obstruction is not sufficient already for a triangle (Proposition 7.1). We give a necessary-and-sufficient test by finite positive-matrix optimizations, with an explicit error in every finite section, and evaluate it in closed form on the one-skeleton. This is not a finite closed-form index criterion for arbitrary interior data or a polynomial-time algorithm.

[Loreaux, *Restricted diagonalization of finite spectrum normal operators and a theorem of Arveson*, JOT 2019](https://arxiv.org/pdf/1712.06554#page=11), Theorems 4.2–4.3, gives the Hilbert–Schmidt restricted diagonalization and the essential-codimension trace obstruction, not a test for realizability of the input sequence. The geometric leakage estimate below is already the mechanism of Arveson's Lemma 3.3 and Loreaux's Lemma 4.1; the added step is the quantitative finite-section converse. [Müller–Tomilov, *Diagonals of operators and Blaschke's enigma*, 2019](https://arxiv.org/pdf/1805.08188#page=4) has a different sufficient condition, divergence of the distance sum to the boundary of the essential numerical range. It cannot hold in Arveson's rapidly accumulating class. Its introductory reference [39] is the just-cited Loreaux paper; that reference does not assert sufficiency of the obstruction. Targeted searches for finite sections, positive-matrix hierarchies and the exact boundary test found no earlier matching theorem. The projection diagonal result of Kadison and finite Schur–Horn are antecedents used in the one-dimensional edge calculation.

Let $X=\{\lambda_1,\ldots,\lambda_s\}\subset\mathbb R^b$ be the vertex set of a polytope, $s\ge2$, and $z_i\in\operatorname{conv} X$ be a sequence with
$$
 \tau_n=\sum_{i>n}\operatorname{dist}(z_i,X)<\infty
 \quad(n\ge0).
$$
Require that every $\lambda_a$ be a subsequential limit of $(z_i)$; this is necessary for uniformly infinite multiplicities in this regime, as also follows from the estimate below. For each $a$ fix a unit vector $v_a$ which strictly separates that vertex from all the others:
$$
 g_X=\min_{a\ne b}\langle v_a,\lambda_b-\lambda_a\rangle>0 .
$$
Here and below the vertex subscripts range from $1$ to $s$. Let
$$
 D_n=\min\left\{ \sum_a\operatorname{tr}(B_a-B_a^2):
      B_a\in M_n(\mathbb C),\ B_a\succeq0,\quad
      \sum_a B_a=I_n,\quad
      \sum_a\lambda_a (B_a)_{ii}=z_i\quad(1\le i\le n)\right\}.
$$
The constraints are compact and nonempty: diagonal $B_a$ can be chosen by barycentric representations of each $z_i$. The objective is the sum of the elementary projection defects; equivalently it is $n-\sum_a\operatorname{tr}B_a^2$.

**Theorem.** The limit $D_\infty=\lim_{n\to\infty}D_n$ always exists, and
$$
 |D_n-D_\infty|\le \frac{2}{g_X}\tau_n. \tag{1}
$$
There exist pairwise orthogonal projections $P_a$ on $\ell^2(\mathbb N)$, each of infinite rank, with $\sum P_a=I$ and $\sum_a\lambda_a\langle P_ae_i,e_i\rangle=z_i$ for every $i$, if and only if $D_\infty=0$. Equivalently, require the explicit inequalities
$$
 D_n\le \frac{2}{g_X}\tau_n\qquad\text{for every }n. \tag{2}
$$
For $b=2$ identify $\mathbb R^2$ with $\mathbb C$; the projection partition is exactly a normal operator of the class $\sigma(A)=\sigma_{\rm ess}(A)=X$. The vector statement is the same result for a commuting self-adjoint tuple with this finite joint spectrum. For a specified input with a known summable-tail bound, (1) controls an approximation of $D_\infty$ by finite-dimensional problems. Every obstruction has a finite violating prefix in (2), with its tail bound. Computing the global finite minimum is a separate, generally nonconvex problem.

## 2. Leakage, two-way finite comparison, and the converse

Choose a nearest vertex $x_i=\lambda_{a_i}$ to $z_i$ with any deterministic tie rule, and let $Q_a$ be the diagonal projection on the indices with $a_i=a$. For any barycentric weights $p_i^a$ for $z_i$, the exposing functionals give
$$
 1-p_i^{a_i}\le g_X^{-1}|z_i-x_i|. \tag{3}
$$
For any positive matrix partition $(B_a)$, with these diagonals, $B_a^2\preceq B_a$ gives the per-row estimate
$$
 \sum_a\|(B_a-Q_a)e_i\|^2
 \le \sum_a p_i^a+1-2p_i^{a_i}
 =2(1-p_i^{a_i})\le 2g_X^{-1}|z_i-x_i|. \tag{4}
$$
It applies to finite, truncated or infinite positive partitions, with $Q_a$ restricted as appropriate.

For $m>n$, extend the minimizing partition at $n$ by diagonal barycentric weights on the next $m-n$ sites. Each new site costs $\sum_a p_i^a(1-p_i^a)\le1-(p_i^{a_i})^2\le2(1-p_i^{a_i})$. Thus $D_m\le D_n+(2/g_X)\sum_{i=n+1}^m|z_i-x_i|$. Conversely compress the minimizing partition at $m$ to its first $n$ sites, with $E_n$ that coordinate projection. For a positive contraction $B$, the defect identity is
$$
 E_nBE_n-(E_nBE_n)^2
 = E_n(B-B^2)E_n+E_nB(I-E_n)BE_n.
$$
The sum of the first traces is at most the full objective $D_m$ because all the defects are positive. The second traces sum to $\sum_{a,n<i\le m}\|E_n B_a e_i\|^2$. These terms are bounded by (4) since $E_nQ_a e_i=0$ for $i>n$. This proves the reverse inequality with the same error and hence (1). If $(P_a)$ are projections, their true compressions have only the second trace terms, giving (2) directly.

For sufficiency select a minimizing tuple at each $n$ and extend it on the tail by the projections $Q_a$ there. The extended $\widetilde B_{a,n}$ is a positive contraction and their sum is $I$. In (4) the estimate is exact for the all-zero error on sites $i>n$. Thus the self-adjoint differences $K_{a,n}=\widetilde B_{a,n}-Q_a$ have uniformly bounded Hilbert–Schmidt norm, with the sums of squared column norms beyond site $M$ bounded by $(2/g_X)\tau_M$ uniformly in $n,a$. The row tails have the identical bound by self-adjointness. It follows that
$$
 \|K_{a,n}-E_MK_{a,n}E_M\|_{\rm HS}
 \le 2\bigl(2\tau_M/g_X\bigr)^{1/2},
$$
so finite-dimensional compactness and a diagonal subsequence give convergence in Hilbert–Schmidt norm of all $K_{a,n}$ at once. In particular the $\widetilde B_{a,n}$ converge in operator norm to positive contractions $P_a$ with sum $I$. Since
$$
 \|\widetilde B_{a,n}-\widetilde B_{a,n}^2\|
 \le \operatorname{tr}(B_{a,n}-B_{a,n}^2)\le D_n\longrightarrow0,
$$
each $P_a$ is a projection. For $f\in\operatorname{ran}P_a$, $\sum_{b\ne a}\langle P_bf,f\rangle=0$, yielding pairwise orthogonality. The diagonal equation is exact from prefix $n=i$ onward and passes to the limit. Finally along a subsequence with $z_i\to\lambda_a$, that vertex is eventually uniquely nearest and (3) gives $\langle P_ae_i,e_i\rangle\to1$. Hence each rank is infinite. Conversely if $\lambda_a$ is not a subsequential limit, then because $\tau_0<\infty$ its nearest-vertex diagonal projection $Q_a$ would have finite rank; (4) for actual $P_a$ would make $P_a-Q_a$ Hilbert–Schmidt, hence $P_a$ a compact projection, a contradiction to infinite rank.

## 3. Exact edge obstructions and a closed formula on the one-skeleton

Suppose every $z_i$ is a vertex or in the relative interior of an edge $e=[\lambda_a,\lambda_b]$. Fix an orientation of each edge and write such entries as $z_i=(1-t_i)\lambda_a+t_i\lambda_b$. For points at the vertices, positivity forces their coordinate vectors to be fixed by the matching $B_a$ and annihilated by the others. For a point in the interior of $e$, the exposing functional for that face shows all effects other than its two endpoints have zero diagonal entry there, so they annihilate that coordinate vector. Two distinct edges have at most one common endpoint. Thus in the block between their coordinate groups, every $B_a$ is zero: there is at most one possibly nonzero matrix entry among the effects, and its sum in $\sum B_a=I$ vanishes. Therefore each edge group decouples and contributes exactly one scalar positive contraction $C$ with those diagonals $t_i$, and its complement $I-C$.

Put $w_{e,n}=\sum_{i\le n:\ z_i\in\operatorname{relint}e}t_i$. With $\{w\}$ denoting fractional part,
$$
 D_n=2\sum_e \{w_{e,n}\}(1-\{w_{e,n}\}). \tag{5}
$$
Indeed eigenvalues of $C$ lie in $[0,1]$ and sum to $w$. Their square sum is maximized by $\lfloor w\rfloor$ ones, a single fractional part if nonzero, then zeros (transfer mass between two fractional entries). This candidate majorizes the list of edge diagonals: each top-$k$ sum is $\min(k,w)$, an upper bound for any $[0,1]$ list of trace $w$. The finite Schur–Horn theorem realizes it.

The summability assumption implies absolute convergence of
$$
 \eta_e=\sum_{i:\ z_i\in\operatorname{relint}e}
          \bigl(t_i-\mathbf 1_{\{t_i>1/2\}}\bigr).
$$
In fact $\min(t_i,1-t_i)$ and $\operatorname{dist}(z_i,X)$ are comparable on a fixed edge: near each endpoint this is literal proportional distance; away from the endpoints compactness and no other vertex on the edge give a positive uniform lower ratio. The periodic function $w\mapsto\{w\}(1-\{w\})$ is continuous and $w_{e,n}$ differs from the corresponding partial sum for $\eta_e$ by an integer. Hence $D_\infty=2\sum_e\{\eta_e\}(1-\{\eta_e\})$. Thus the exact obstruction on the one-skeleton is that **every edge index $\eta_e$ must be an integer independently**. It agrees with the independent edge application of Kadison's theorem. In particular the three single midpoints of a triangle, padded with infinitely many copies of all its vertices, have vanishing global Arveson index but $D_\infty=3/2$; this recovers rather than claims novelty for Arveson's example. The finite-section criterion above remains valid when arbitrarily many entries lie in the interior.
