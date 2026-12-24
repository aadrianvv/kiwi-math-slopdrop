# Uniform Eulerian circuits on transient tori have no mesoscopic excursions

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r453.md). This is not peer review or formal verification.

**Proposed proof of Aldous–Yu Conjecture 0.1.** See [Aldous and Yu (2014), pp. 1–3](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=3) and [Aldous's problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/euler.html). The paper dates the original problem to 1996 in conversation. The argument here is independent of high-degree estimates on the cube or complete graph. We prove the stated count-vector limit, not the more speculative laws of the normalized large lengths. We do not treat dimension two. Ferudun's [2026 complete-graph result](https://doi.org/10.5281/zenodo.23051216) addresses part (a) of the examples in the same paper and explicitly excludes the torus. This draft has not had external review.

## 1. Statement and strategy

Fix $d\ge3$, put $q=2d$, $n=N^d$, and let $G=G_N$ be the torus $(\mathbb Z/N\mathbb Z)^d$ with each undirected edge replaced by the two opposite directed arcs. In a uniform Eulerian circuit let $L_1,\ldots,L_q$ be the excursion lengths from the origin $o$, in any order. For **every** $\omega_N\to\infty$ with $\omega_N^2<n$ eventually, let $b_N,t_N,m_N$ count lengths respectively above $n/\omega_N$, below $\omega_N$, and in the intervening closed interval.

**Theorem.** For a random integer $S$ supported on $\{1,\ldots,q\}$,
$$
 (b_N,t_N,m_N)\ \Longrightarrow\ (S,q-S,0).
$$
In particular the assertion holds for arbitrarily slowly diverging cutoffs.

We work with uniform local routings, initially allowing extra cycles away from the root. A determinant identity keeps track of the path from a uniformly chosen departure while suppressing these extra cycles. At a parameter $z=1-x/n$ the identity has a term growing linearly in $x$ after a common exponential factor is removed. We show that **fixed finite paths exhaust the linear coefficient**, by comparison with a separate problem with an absorbing exterior. In that problem returns are tight by the one-ended wired spanning forest theorem. On the other hand, any paths of length $o(n)$ that have positive probability in the true Eulerian model must pay at least a constant times the linear term in the determinant identity. The latter assertion requires a lower bound on the determinant even for a nonsymmetric, path-dependent residual graph.

## 2. Open routings and an exact identity

Use a finite balanced directed graph. Designate a set of boundary vertices containing $o$; use only $\{o\}$ on the torus. At every nonboundary vertex choose an independent uniform bijection pairing its incoming arcs to its outgoing arcs. Leave the boundary unpaired. The arcs now form directed paths from boundary departures to boundary arrivals, as well as cycles avoiding the boundary. Here paths and cycles use each of their arcs just once but may repeat vertices. Write
$$
 W_z=\prod_{\text{cycles }c}(1-z^{|c|}),\quad 0\le z\le1.
$$
Choose a uniform outgoing arc of $o$, independently of the pairing, and let $\gamma$ be its path. Write $P$ for the uniform outgoing-arc transition matrix, with zero rows on any isolated vertices. Let $I$ be the nonboundary vertices and define
$$
 C_G(z)=\det(1-zP_{I,I}),\qquad D_G(z)=\det(1-zP_{I\cup\{o\},I\cup\{o\}}).
$$
The same boundary convention will be used on subgraphs. Then
$$
 \mathbb E W_z=C_G(z),\qquad
 \mathbb E[W_z z^{|\gamma|}\mathbf1_{\{\gamma\ \mathrm{ends\ at}\ o\}}]
    =C_G(z)-D_G(z).                                                \tag{1}
$$

Indeed, form the arc-to-arc transition matrix $U$ using the chosen bijections, with zero rows at boundary arrivals. The determinant $\det(1-zU)$ is $W_z$, by decomposing into paths and cycles. Alternatively insert at $o$ the deterministic block sending each incoming arc uniformly to the outgoing arcs, with every other boundary still unpaired. In the determinant expansion any minor using at least two rows from that block vanishes by rank one. The determinant is now $W_z$ times
$$
 1-\frac1q\sum_{\text{paths from }o\text{ back to }o}z^{\text{length}},
$$
where in this paragraph $q$ denotes the outdegree of $o$: an extra cycle must close exactly one such path. In both determinants expectation replaces each independent permutation block by its mean. To see this expand in principal minors. A minor is zero unless at each vertex the selected incoming rows and outgoing columns are equally numerous (or both empty at unpaired vertices). After row and column permutations it is a signed product of independent block minors. A uniform permutation minor of size at least two has expectation zero by row symmetry, exactly as for the mean block; size one is immediate. The mean arc transition factors through the allowed vertices by sending each arc to its head if allowed, then each allowed head to a uniform outgoing arc. Reversing the factors in the determinant gives the corresponding vertex matrix by $\det(1-AB)=\det(1-BA)$. This proves (1).

For a specified possible return trail $\gamma$ let $w_\gamma$ be its probability under the **unconditioned** routing with a uniform first arc. In a $q$-regular interior it equals
$$
 w_\gamma=\frac1q\prod_{v\in I}\frac1{(q)_{j_v}},
$$
where $j_v$ counts its departures from $v$ and $(q)_j=q(q-1)\cdots(q-j+1)$. Given the trail, all remaining pairings are uniform independent on the residual graph $G-\gamma$. Thus
$$
 \sum_{\gamma:o\to o} w_\gamma z^{|\gamma|} C_{G-\gamma}(z)
     = C_G(z)-D_G(z).                                              \tag{2}
$$
All terms are nonnegative. In particular at $z=1$, $C_G(1)$ is the probability of no extra cycles.

On the torus the routing conditioned on no extra cycles has exactly the uniform Eulerian excursion law. Indeed, order the $q$ root departures uniformly and concatenate the corresponding paths. This is a bijection between such routings with an order and Eulerian tours started at $o$; each cyclic tour has $q$ choices of start. The distribution of a uniformly chosen excursion in this model is therefore
$$
 \Pr_G(\gamma)= w_\gamma C_{G-\gamma}(1)/C_G(1).                 \tag{3}
$$
If $C_{G-\gamma}(1)>0$, the residual graph after discarding isolated vertices is connected: any other component has arcs that must form extra cycles. The residual is balanced, hence then also strongly connected. The root has degree $q-1>0$.

## 3. The absorbing exterior

On $\mathbb Z^d$, write
$$
 g(u,v)=\sum_{j\ge0}P_{\mathbb Z^d}^j(u,v),\qquad g_0=g(o,o),
 \qquad a=g_0-1
$$
for the simple random walk Green kernel and constants, finite since $d\ge3$. Take a finite box around $o$, identify the exterior to one vertex $\partial$ keeping crossing edges with multiplicity, and discard loops there. Use both $o,\partial$ as boundary for the resulting graph $G_R$, with $R$ the box radius. For each fixed finite lattice return trail define
$$
 \rho_\gamma=\lim_{R\to\infty}
     C_{G_R-\gamma}(1)/C_{G_R}(1).
$$
This limit exists. In fact if $\Delta$ is the change in the nonboundary transition submatrix on deleting the trail, then for every finite graph and $z$ for which the original inverse exists,
$$
 \frac{C_{G-\gamma}(z)}{C_G(z)}
 =\det\!\left(1-z\Delta(1-zP_{I,I})^{-1}\right).               \tag{4}
$$
We keep the zero-row convention at isolated vertices. Only finitely many rows of $\Delta$ are nonzero, independent of $R$ for a fixed trail, so the determinant needs only finitely many Green entries. The inverse at one in the box is the Green kernel killed at $o$ and the exterior. By monotone convergence it tends on fixed pairs to the infinite walk kernel killed at $o$,
$$
 K(u,v)=g(u,v)-g(u,o)g(o,v)/g_0\qquad(u,v\ne o),
$$
by the Markov property. In particular $\rho_\gamma$ is the finite-row determinant (4) using $K$ and $z=1$.

The key normalization is
$$
 \sum_{\gamma\ \mathrm{finite}} w_\gamma \rho_\gamma
    =1-1/g_0.                                                     \tag{5}
$$
By (2) at one, the sum of the corresponding finite-box probabilities of returning to $o$, conditional on no extra cycles, is $1-D_{G_R}(1)/C_{G_R}(1)$. The determinant ratio is the reciprocal of the diagonal Green entry at $o$ with **only the exterior** absorbing, by the cofactor formula. Thus the total tends to $1-1/g_0$. Passing this total to the finite paths requires tightness; we prove it next.

Given the first arc of the path under study, process the boundary departures in any fixed order putting this one **last**. For an extra-cycle-free routing, following these paths in order lists the outgoing arcs at each interior vertex in chronological order. Their last exits form a directed forest to the boundary, since departure times strictly increase on following a last exit to another interior vertex. Conversely prescribe any such forest, put each last exit in its final slot, and order the other outgoing arcs arbitrarily. Process the prescribed boundary departures in order, taking the next unused outgoing arc at each interior arrival. There is always one by degree balance. The walks end at boundary vertices; afterwards any unused arcs are balanced and entirely interior, which is impossible since the unused last exits would lead to the boundary. This is a bijection and the number of lists per forest is constant. Consequently the forest law is the uniform spanning tree with $o$ and $\partial$ identified, split back into its two boundary components and oriented toward them.

If the last path returns to $o$, every interior vertex on it lies in the component of $o$: its last exit is on this final path and iterating such exits leads to $o$. The $o$-component is tight in radius as the box grows. Indeed the forest converges locally to the wired spanning forest with $o$ also wired to infinity, whose $o$-component is almost surely finite by [Lyons, Morris and Schramm, *Ends in Uniform Spanning Forests*, Proposition 3.1 and Theorem 4.1](https://arxiv.org/pdf/0706.0358#page=6). Reaching any fixed radius is a local event. As a bounded-radius trail uses at most the number of directed arcs there, the returning paths are tight in length, proving (5).

## 4. The torus determinant at scale $1/n$

Return to $G_N$ with boundary $\{o\}$. In this section take $z=1-x/n$ for fixed $x>0$ and let $N\to\infty$. Write $\lambda$ for the eigenvalues of the full torus walk $P$, counted with multiplicity. They are
$$
 \lambda_\xi=\frac1d\sum_{i=1}^d\cos(2\pi\xi_i/N),
 \qquad \xi\in(\mathbb Z/N\mathbb Z)^d .
$$
With $R_z=(1-zP)^{-1}$ we have
$$
 \begin{split}
 R_z(u,v)&\longrightarrow 1/x+g(u,v),\\
 \prod_{\lambda\ne1}\frac{1-z\lambda}{1-\lambda}
       &\longrightarrow e^{a x}.                                \tag{6}
 \end{split}
$$
Here and below we use fixed lattice vertices under projection to the torus. For clarity, let $\lambda(\theta)=d^{-1}\sum_i\cos(2\pi\theta_i)$ on $[-1/2,1/2]^d$. The infinite Green kernel is the Fourier integral of $1/(1-\lambda(\theta))$, with the appropriate character; this follows by first summing with a discount and then using dominated convergence. The denominator is comparable to $|\theta|^2$. The nonconstant Fourier modes of $R_z$ give the corresponding Riemann sum, with the low-frequency part $0<|\xi|\le\epsilon N$ bounded by
$C n^{-1}N^2\sum_{1\le j\le\epsilon N}j^{d-3}=O_d(\epsilon^{d-2})$
using centered representatives and integer shells. The constant mode contributes $1/x$. The same estimate holds for nonconstant modes at $z=1$. For the product, take logs. Each term is $\log(1+(x/n)\lambda/(1-\lambda))$. Its argument differs from one by at most $O_x(N^2/n)=o(1)$; the sum of the absolute deviations is bounded by the same integrable comparison. Linearizing and taking the Riemann limit gives $x\int\lambda(\theta)/(1-\lambda(\theta))\,d\theta=a x$.

Cofactors give $C_G(z)=D_G(z)R_z(o,o)$ and $C_G(1)=n^{-1}\prod_{\lambda\ne1}(1-\lambda)$. Thus
$$
 \frac{C_G(z)}{C_G(1)}\to (1+xg_0)e^{a x},\qquad
 \frac{C_G(z)-D_G(z)}{C_G(1)}\to (1+a x)e^{a x}.                \tag{7}
$$
By the single-site resolvent formula, the inverse on $I$ in (4) has entries
$$
 R_z(u,v)-\frac{R_z(u,o)R_z(o,v)}{R_z(o,o)}.
$$
It follows for each fixed trail that
$$
 \lim_{x\to\infty}\lim_{N\to\infty}
 \frac{w_\gamma z^{|\gamma|}C_{G-\gamma}(z)}
      {x e^{a x} C_G(1)}
 =g_0 w_\gamma\rho_\gamma .                                      \tag{8}
$$
Indeed (6) in the single-site formula gives a kernel tending to $K$ as $x\to\infty$. Fixed lattice trails correspond exactly to torus trails of bounded length for large enough $N$. Note that (8) includes trails for which the residual graph is disconnected and the probability in (3) is zero; it is essential not to drop such terms from (2).

## 5. A uniform lower bound for short deletions

For any sequence of return trails with $|\gamma|=o(n)$ and $C_{G-\gamma}(1)>0$, put $F=G-\gamma$. We claim that for fixed $x>0$,
$$
 \liminf_{N\to\infty}\frac{C_F(1-x/n)}{C_F(1)}
      \ \ge\ \frac{q}{q-1}\,x e^{a x}.                          \tag{9}
$$
The residual walk $P'$ on nonisolated vertices is irreducible by §2. Its invariant probability $\pi'$ is proportional to remaining outdegree, so $\pi'_o=(q-1)/(qn-|\gamma|)$. Pad with zero rows and columns at isolated vertices, obtaining an $n\times n$ matrix still denoted by $P'$. It has a single eigenvalue 1. By the same cofactor calculation as in (7), now using that the residue of $(1-zP')^{-1}_{oo}$ at the simple pole is $\pi'_o$ in the convention of multiplying by $1-z$,
$$
 \frac{C_F(z)}{C_F(1)}
 =\frac{x}{n\pi'_o}(1-zP')^{-1}_{oo}
   \prod_{\lambda'\ne1}\frac{1-z\lambda'}{1-\lambda'} .           \tag{10}
$$
The inverse entry is at least one by the nonnegative walk expansion.

We justify the product lower bound despite possible complex eigenvalues. All eigenvalues are in the closed unit disk. The empirical spectral measures of $P'$ converge weakly to the law of $\lambda(\theta)$ for uniform $\theta$ in the unit cube. In fact $P'-P$ changes only $o(n)$ rows with bounded absolute row sums. Normalized traces of every fixed power therefore have the same limit as for $P$, for instance by discarding the bounded-radius neighborhoods of changed rows. Moreover
$$
 \sum_{\lambda'}|\Im\lambda'|^2
 \le \tfrac14\|P'-(P')^*\|_F^2=o(n)
$$
by unitary triangularization and symmetry of $P$; $\|\cdot\|_F$ denotes the Frobenius norm. Hence all subsequential limits are real-supported and determined by their moments on $[-1,1]$.

For $|\lambda'|\le1$, $\lambda'\ne1$, write $b(\lambda')=\Re(\lambda'/(1-\lambda'))\ge-1/2$. For each fixed positive $M$ and sufficiently large $N$,
$$
 \log\left|\frac{1-z\lambda'}{1-\lambda'}\right|
 \ge \log\left(1+\frac{x}{n}\min(b(\lambda'),M)\right)
 \ge \frac{x}{n}\min(b(\lambda'),M)-O_{M,x}(n^{-2}).
$$
The bounded truncated function is continuous except possibly at 1 (set its value there arbitrarily), a null point for the limiting law. Omission of the single eigenvalue 1 makes no difference to the normalized truncated sum. Summing, taking the lower limit and then $M\to\infty$, we obtain a lower bound $a x$ on the log product, since the limiting real integral is the one in (6). The product is positive, by conjugate pairing. This proves (9). The proof works along **every** sequence, so the bound is uniform over the eligible trails of length at most $n/\omega_N$.

## 6. No medium mass; the joint count limit

Let $p_N$ be the probability that a uniform excursion in the true Eulerian circuit has length in $[\omega_N,n/\omega_N]$. Consider (2) divided by $x e^{a x} C_G(1)$. The medium terms contribute at least
$$
 \left(\frac{q}{q-1}-o(1)\right)p_N
$$
by (3), (9), and $z^{|\gamma|}=1-o(1)$ uniformly in this range, with $x$ fixed. All other terms are nonnegative. Retain in addition **any fixed finite list** $\mathcal L$ of finite lattice return trails. Eventually these are disjoint from the medium range. Along a subsequence realizing $\limsup p_N$, use (7), then take $x\to\infty$ and apply (8). This yields
$$
 \frac q{q-1}\limsup_N p_N+g_0\sum_{\gamma\in\mathcal L}
       w_\gamma\rho_\gamma \ \le\ a .
$$
Increasing the list to all finite trails, the second term equals $a$ by (5). Thus $p_N\to0$. The expected number of medium excursions is $q p_N$, proving their absence with high probability.

For completeness we prove convergence of the tiny count, not only absence of medium lengths. For a fixed cutoff $J$ consider the indicators of length at most $J$ at the $q$ specified departure arcs of $o$. All their joint probabilities converge. Indeed prescribe compatible trails of length at most $J$ for any subset of the departures. The probability is $\prod_{v\in I}(q)_{j_v(\Gamma)}^{-1}$, with $j_v(\Gamma)$ the total number of prescribed departures at $v$, times $C_{G-\Gamma}(1)/C_G(1)$, with $\Gamma$ the union of these trails. As in (4) only finitely many rows enter; this applies even when $o$ becomes isolated, as $o$ is excluded from both determinants. The killed torus Green entries at one converge to
$$
 g(u,v)-g(u,o)-g(o,v)+g_0 .
$$
To verify this, first let $z\uparrow1$ at fixed $N$ in the single-site formula. The common pole $1/(n(1-z))$ cancels, leaving the indicated four-term combination of the nonconstant Fourier sums at one; their limits were checked in §4. Summing over the finitely many compatible trails proves the assertion.

Write $T_N(J)$ for this bounded-length count. The limiting count laws as $N\to\infty$ increase stochastically with $J$, so have a limit as $J\to\infty$. Moreover
$$
 \lim_{J\to\infty}\limsup_N
 \Pr\big(T_N(J)\ne t_N\big)=0.
$$
Otherwise take $J_i\to\infty$ and a subsequence $N_i$ with $J_i<\omega_{N_i}$ and a discrepancy with probability bounded away from zero. Such a discrepancy requires a length between $J_i$ and $\omega_{N_i}\le n/\omega_{N_i}<n/J_i$, contrary to the medium estimate applied on this subsequence with cutoff $J_i$. Thus $t_N$ converges in law. Since the lengths sum to $qn$, at least one is large for all sufficiently large $N$. Together with the absence of medium lengths and $b_N+t_N+m_N=q$ this proves the theorem.
