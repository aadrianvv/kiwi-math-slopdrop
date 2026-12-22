# The Hutchcroft–Münch diffusion conjecture holds on average

> **Priority note added on 22 December 2026 (after the write-up).** Most of this note is **not new**. M. Kripner,
> V. Rozhoň, R. Šámal, M. Šindelář and A. Zámečník, *Stationary diffusion on nonnegatively curved graphs*
> ([hexagonmath.org/2611.00052v1](https://hexagonmath.org/2611.00052v1), 4 November 2026), already prove that the lazy
> random walk started in stationarity (that is, from an average vertex) on a bounded-degree graph of nonnegative
> Ollivier–Ricci curvature has E d(X₀,Xₙ)² ≤ 4Dn, with Gaussian upper tails, including unimodular random graphs. Our
> novelty audit reports that this covers Theorem A, the diffusive half of Theorem B (with a better constant than 94d) and the
> unimodular half of Theorem C. The author's search missed it, so the statements below that a search did not find A–D
> elsewhere, and the section on what was known, are superseded by this note.
>
> **Outcome of the internal review** ([report](../hutchmunch2-review/REPORT.md)): an independent AI referee rederived Lemmas
> 1–5 and Theorems A–D and found no mathematical error (a failing numerical check turned out to be a tolerance error in
> the referee's own test; the inequality holds exactly in integer arithmetic). Compared with Kripner et al., whose
> Theorems 1.3, 1.4 and Corollary 4.3 cover every moment with better constants: Theorem A (moments), the bound 94dn in
> Theorem B and the unimodular case of Theorem C are **not new**; the averaged log-doubling, the explicit doubling
> constant e^{Cd²}, the statement for m vertex orbits and the statement along balls in infinite graphs are short
> corollaries of their results; **only Theorem D** (a vertex with diffusive displacement within C√n(log n)^{3/2} of every
> vertex) was not found elsewhere, and it depends on the growth theorem of arXiv:2612.15157, which was not refereed.
> Unimodular and quasi-transitive cases: see also arXiv:2512.03968v2, Remark 1.5 and Corollary 4.9. The remark that the
> averages cannot be localised describes a limit of this method, not a proved impossibility.

**AI-generated research draft. Not peer reviewed.**

**Source question.** [Hutchcroft and Münch, Conjecture 5.1](https://arxiv.org/abs/2512.03968v1), restated in [Zhou, Conjecture 1.2](https://arxiv.org/abs/2607.27162) and [Brena, Hutchcroft and Münch, Remark 1.4](https://arxiv.org/abs/2512.03968v2): if $G$ has degrees at most $D$ and nonnegative Ollivier–Ricci curvature, is $\mathbb E_xd(X_0,X_n)^2\le C_Dn$ for **every** vertex $x$ and every $n$? This is equivalent to uniform volume doubling at every center ([equivalence](../../hutchcroft-munch/stationary/local-duality.md)). The polynomial volume bound in the same conjecture is known ([2612.08697](https://arxiv.org/abs/2612.08697), [2612.15157](https://arxiv.org/abs/2612.15157)).

**Verdict for the source question: PARTIAL.** The statement for every vertex remains open. It is proved here for an average vertex, with no restriction on triangles, and for every vertex of a transitive or quasi-transitive graph.

## Results

Throughout, $G$ is a connected simple graph, finite or infinite, with at least two vertices and degrees at most $D$, where $D\ge2$. $Q$ is simple random walk, $P=(I+Q)/2$, $\pi(x)=\deg x$, $B(x,r)$ is a closed ball. The assumption is $W_1(P_x,P_y)\le1$ for $x\sim y$. $X$ is the walk with kernel $P$; every statement also holds for $Q$, with other constants (Section 6). $C(\cdot)$ depends only on the listed parameters.

**Theorem A (finite graphs).** If $G$ is finite, then for all integers $k,n\ge1$ and all $p,R\ge1$, $R$ an integer,
$$\frac1{|V|}\sum_x\mathbb E_xd(X_0,X_n)^k\le C(D,k)\,n^{k/2},\qquad
\frac1{|V|}\sum_x\Bigl(\log\frac{|B(x,2R)|}{|B(x,R)|}\Bigr)^p\le C(D,p).$$

**Theorem B (transitive graphs).** There is a universal constant $C$ such that if $G$ is transitive of degree $d$, finite or infinite, then for every $x$, $n\ge1$ and integer $R\ge1$
$$\mathbb E_xd(X_0,X_n)^2\le 94\,d\,n,\qquad |B(x,2R)|\le e^{Cd^2}|B(x,R)| .$$
The dependence on $d$ in the first bound has the correct order: $\mathbb Z^{d/2}$ has $\mathbb E_xd(X_0,X_n)^2\sim c\,dn$ with $c$ bounded below. If instead $\operatorname{Aut}(G)$ has $m<\infty$ vertex orbits and degrees are at most $D$, then $\mathbb E_xd(X_0,X_n)^2\le C(\sqrt{Dn}+m)^2$ for every $x$.

**Theorem C (infinite graphs, large-scale average).** If $G$ is infinite and $o\in V$, there are radii $r_j\to\infty$ such that for all integers $k,n\ge1$
$$\limsup_{j\to\infty}\frac1{|B(o,r_j)|}\sum_{x\in B(o,r_j)}\mathbb E_xd(X_0,X_n)^k\le C(D,k)n^{k/2}.$$
For unimodular random rooted graphs in the class, $\mathbb E\,\mathbb E_\rho d(X_0,X_n)^k\le C(D,k)n^{k/2}$.

**Theorem D (a good center near every vertex).** For every $x\in V$, $n\ge2$ and $0<\varepsilon<1$ there is $r\le C(D)\sqrt n(\log n)^{3/2}$, not depending on $\varepsilon$, such that all but a $\pi$-fraction $\varepsilon$ of the vertices $y\in B(x,r)$ satisfy $\mathbb E_yd(X_0,X_n)\le C(D)\varepsilon^{-1}\sqrt n$. Consequently for every $x$ and integer $R\ge2$ there is $y$ with $d(x,y)\le C(D)R(\log R)^{3/2}$ and $|B(y,2R)|\le C(D)|B(y,R)|$.

**What was known.** For finite graphs, [2512.03968v2, Theorem 1.3](https://arxiv.org/abs/2512.03968v2) has the first bound of Theorem A for $k=2$ with $n(\log n)^{3/2}$ in place of $n$. The polynomial growth theorems give $n\log n$ at every vertex. For transitive graphs, Corollary 1.2 there has the diffusive bound and Corollary 4.9 has metric doubling, both through the structure theory of approximate groups and without explicit constants. Theorem B replaces this by a direct argument. A search on 22 December 2026 did not find Theorems A–D elsewhere. That is not a claim of priority.

**Not claimed.** Nothing here bounds $\mathbb E_xd(X_0,X_n)^2/n$ at an exceptional vertex $x$ beyond the known logarithm. The averages cannot be localized to a ball $B(x,C\sqrt n)$ without already having doubling there (see [STATUS.md](STATUS.md)).

## The idea

Couplings bound $\sum_y|P^t(x,y)-P^t(x',y)|$ for $x\sim x'$. The growth rate of $\mathbb E_yd(y,X_t)$ is bounded by the variation of $z\mapsto P^t(y,z)/\pi(z)$ over **edges in the second variable**. By reversibility these are the same quantity with the roles of the starting point and the endpoint exchanged. Hence they agree after summing over all starting points.

## 1. Notation and the coupling

Let $J=(I+P)/2=(3I+Q)/4$. It is reversible for $\pi$, $\pi(x)J(x,y)=\frac14$ on edges, and $J(x,x)=\frac34$. Put $p_t(x,y)=J^t(x,y)/\pi(y)$, which is symmetric, and $a_t(x)=\mathbb E_xd(x,X^J_t)$ for the $J$-walk $X^J$. By summing along geodesics, $W_1(P_x,P_y)\le d(x,y)$ for all $x,y$, so also $W_1(J_x,J_y)\le d(x,y)$. Thus $J$ preserves 1-Lipschitz functions.

**Lemma 1.** There is a Markov chain $(X_t,Y_t)$ on $V\times V$, each coordinate of which is a $J$-walk with respect to the joint filtration $\mathcal F_t$, with $X=Y$ after the first meeting time $\tau$, such that $Z_t=d(X_t,Y_t)$ is a supermartingale, $|Z_{t+1}-Z_t|\le2$, and
$$\mathbb P(\tau>t)\le B\,Z_0/\sqrt t\quad(t\ge1),\qquad B=12\sqrt D .$$

*Proof.* Let $x\ne y$, $r=d(x,y)$, and let $y^-$ be a neighbor of $y$ with $d(x,y^-)=r-1$. Take an optimal coupling $\theta$ of $J_x,J_y$, of cost at most $r$. Since $J_x(x)=J_y(y)=\frac34$, $\theta(x,y)\ge\frac12$. The column $y^-$ has mass $1/(4\deg y)\le\frac14$. If $\theta(w,y^-)>0$ with $w\ne x$, move an amount of mass from $(w,y^-)$ and the same amount from $(x,y)$ to $(x,y^-)$ and $(w,y)$. The cost changes by a nonnegative multiple of $(r-1)+d(w,y)-d(w,y^-)-r\le0$. Continue until the column is supported on $x$. This uses at most $\frac14$ of the atom at $(x,y)$. The new coupling still has cost at most $r$, and with probability at least $\nu=1/(4D)$ the distance changes by $-1$. Use this coupling at each step before meeting and identical moves afterwards.

Let $L\ge Z_0=z\geq 1$, let $\sigma$ be the first time that $Z=0$ or $Z\ge L$, and $h(u)=u(2L+4-u)$. While $0<Z<L$ the conditional drift of $h(Z)$ is $(2L+4-2Z)\mathbb E\Delta Z-\mathbb E(\Delta Z)^2\le-\nu$. As $h\ge0$ on $[0,L+2]$, $\nu\,\mathbb E(\sigma\wedge t)\le h(z)\le z(2L+4)$. Also $\mathbb P(Z_{\sigma\wedge t}\ge L)\le z/L$. Hence
$$\mathbb P(\tau>t)\le\frac zL+\frac{4Dz(2L+4)}t .$$
If $t<8D$ or $z>\sqrt{t/8D}$ the claimed bound exceeds one. Otherwise take $L=\sqrt{t/8D}$. The right side is $2z\sqrt{8D/t}+16Dz/t\le4z\sqrt{8D/t}\le12z\sqrt{D/t}$, because $8D/t\le1$. $\square$

In particular, for $x\sim x'$,
$$\sum_y|J^t(x,y)-J^t(x',y)|\le2\,\mathbb P(\tau>t)\le24\sqrt{D/t}. \tag{1.1}$$

## 2. A weighted version of the total variation bound

**Lemma 2.** Let $x\sim x'$, let $g$ be 1-Lipschitz, $q\ge1$ and $t\ge1$. Then
$$\sum_y|J^t(x,y)-J^t(x',y)|\,|g(y)-J^tg(x)|^q\le C(D,q)\,t^{(q-1)/2}.$$

The point is the absence of a logarithm: a set of probability $t^{-1/2}$ could carry deviations of order $\sqrt{t\log t}$ if only (1.1) and Gaussian concentration were used.

*Proof.* Use Lemma 1 from $(x,x')$, so $Z_0=1$. Since $X_t=Y_t$ on $\{\tau\le t\}$,
$$|J^t(x,y)-J^t(x',y)|\le\mathbb P(X_t=y,\tau>t)+\mathbb P(Y_t=y,\tau>t).$$
Consider the first term. Put $N_r=J^{t-r}g(X_r)$, $0\le r\le t$, a martingale with $N_t=g(X_t)$, $N_0=J^tg(x)$. Given $X_r$, $N_{r+1}$ is a 1-Lipschitz function on a set of diameter at most two and $N_r$ is its mean, so increments are at most two in absolute value. By Azuma–Hoeffding, $\mathbb E[|N_{r'}-N_r|^{q}\mid\mathcal F_r]\le c_q(r'-r)^{q/2}$ for all $q\geq 1$.

We bound $\|N_t-N_0\|$ in $L^q$ of the measure $\mathbf 1\{\tau>t\}d\mathbb P$. If $t<4$ this is bounded by a constant, so let $t\ge4$. Split $[0,t]$ at $0,1,2,4,\dots,r_*$, where $r_*$ is the power of two in $(t/4,t/2]$.

* On $[0,1]$: $\mathbb E[\mathbf 1\{\tau>t\}|N_1-N_0|^q]\le2^qB/\sqrt t$.
* On $[r,2r]$ with $2r\le t/2$: by the Markov property at time $2r$ and Lemma 1, $\mathbb P(\tau>t\mid\mathcal F_{2r})\le\sqrt2BZ_{2r}/\sqrt t$. Moreover $\mathbb E[Z_{2r}^2\mid\mathcal F_r]\le Z_r^2+4r$, since $Z$ is a nonnegative supermartingale with increments at most two. With Cauchy–Schwarz,
$$\begin{aligned}\mathbb E[\mathbf 1\{\tau>t\}|N_{2r}-N_r|^q]&\le\frac{\sqrt2B}{\sqrt t}\,\mathbb E\bigl[\mathbf 1\{\tau>r\}|N_{2r}-N_r|^qZ_{2r}\bigr]\\
&\le\frac{\sqrt2B}{\sqrt t}\,c_{2q}^{1/2}r^{q/2}\,\mathbb E\bigl[\mathbf 1\{\tau>r\}(Z_r+2\sqrt r)\bigr]
\le\frac{\sqrt2B}{\sqrt t}\,c_{2q}^{1/2}r^{q/2}(1+2B).\end{aligned}$$
* On $[r_*,t]$: at most $\mathbb E[\mathbf 1\{\tau>r_*\}|N_t-N_{r_*}|^q]\le c_qt^{q/2}B/\sqrt{r_*}\le2Bc_qt^{q/2}/\sqrt t$.

By Minkowski's inequality the $L^q$ norm is at most $(C/\sqrt t)^{1/q}$ times a geometric sum of terms $\sqrt r$ up to $\sqrt t$. Its $q$-th power is at most $C\,t^{(q-1)/2}$. The term with $Y$ is the same with $J^tg(x')$ in place of $J^tg(x)$. These differ by at most one, which costs a further $2^qB/\sqrt t$. $\square$

For $t\ge1$ and $k\ge1$ define
$$\Phi_{t,k}(z)=\sum_{z'\sim z}\sum_y\pi(y)\,|p_t(y,z)-p_t(y,z')|\,(d(y,z)+1)^{k-1}.$$

**Lemma 3.** $\Phi_{t,1}(z)\le24\sqrt{D/t}\,\deg z$, and for $k\ge2$
$$\Phi_{t,k}(z)\le C(D,k)\,\deg(z)\,t^{-1/2}\bigl(t^{(k-1)/2}+a_t(z)^{k-1}\bigr).$$

*Proof.* By symmetry $\pi(y)p_t(y,z)=\pi(y)p_t(z,y)=J^t(z,y)$. So the inner sum is $\sum_y|J^t(z,y)-J^t(z',y)|(d(z,y)+1)^{k-1}$. For $k=1$ use (1.1). For $k\ge2$ use Lemma 2 with $x=z$, $x'=z'$, $q=k-1$, $g=d(z,\cdot)$, for which $J^tg(z)=a_t(z)$, together with $(d+1)^{k-1}\le3^{k-1}(|g-a_t(z)|^{k-1}+a_t(z)^{k-1}+1)$ and (1.1). $\square$

## 3. The exchange

**Lemma 4.** For finite $W\subseteq V$ and integers $k\ge1$, $t\ge0$ put $S_W^k(t)=\sum_{y\in W}\pi(y)\mathbb E_yd(y,X^J_t)^k$, and let $W^{+s}$ be the set of vertices within distance $s$ of $W$. Then for $t\ge1$
$$S^k_W(t+1)-S^k_W(t)\le\frac k8\sum_{z\in W^{+(t+1)}}\Phi_{t,k}(z). \tag{3.1}$$

*Proof.* Fix $y$ and write $\rho=p_t(y,\cdot)$, $u=d(y,\cdot)^k$. By reversibility and summation by parts (all sums are finite)
$$\mathbb E_yu(X^J_{t+1})-\mathbb E_yu(X^J_t)=\sum_z\pi(z)\rho(z)(J-I)u(z)=-\frac14\sum_{\{z,z'\}\in E}(\rho(z)-\rho(z'))(u(z)-u(z')).$$
On an edge $|u(z)-u(z')|\le k(d(y,z)+1)^{k-1}$ from either endpoint. So the right side is at most $\frac k8\sum_z\sum_{z'\sim z}|\rho(z)-\rho(z')|(d(y,z)+1)^{k-1}$, and the terms with $d(y,z)>t+1$ vanish. Multiply by $\pi(y)$ and sum over $y\in W$. All terms are nonnegative, so the $y$-sum may be extended to $V$ for each $z\in W^{+(t+1)}$. $\square$

*Proof of the moment bound in Theorem A, for the $J$-walk.* Take $W=V$ and $m_k(t)=S_V^k(t)/\pi(V)$. For $k=1$, Lemmas 3 and 4 give $m_1(t+1)-m_1(t)\le3\sqrt{D/t}$ for $t\ge1$, and $m_1(1)\le\frac14$, so
$$m_1(n)\le\tfrac14+6\sqrt{Dn}. \tag{3.2}$$
For $k\ge2$, Jensen's inequality $a_t^{k-1}\le\mathbb E d^{k-1}$ gives
$$m_k(t+1)-m_k(t)\le C(D,k)\,t^{-1/2}\bigl(t^{(k-1)/2}+m_{k-1}(t)\bigr).$$
By induction $m_{k-1}(t)\le Ct^{(k-1)/2}$, and summing over $1\le t<n$, with $m_k(1)\le1$, gives $m_k(n)\le C(D,k)n^{k/2}$. Averages over the uniform measure and over $\pi/\pi(V)$ differ by a factor at most $D$. $\square$

*Proof of Theorem C, for the $J$-walk.* By [2612.15157, Theorem 2.1](https://arxiv.org/abs/2612.15157), $|B(o,r)|\le(1+r)^{2D-2}$. For each $j$ there is $r_j\ge j$ with $\pi(B(o,r_j+j))\le(1+\frac1j)\pi(B(o,r_j))$, since otherwise iteration gives exponential growth. Put $W_j=B(o,r_j)$. For each fixed $s$, $\pi(W_j^{+s})/\pi(W_j)\to1$. In (3.1) use Lemma 3 and
$$\sum_{z\in W_j^{+(t+1)}}\pi(z)a_t(z)^{k-1}\le S^{k-1}_{W_j}(t)+t^{k-1}\pi(W_j^{+(t+1)}\setminus W_j).$$
Dividing by $\pi(W_j)$ and taking the limit superior, the numbers $\bar m_k(t)=\limsup_jS_{W_j}^k(t)/\pi(W_j)$ satisfy the recursion just used for $m_k$. For a unimodular random rooted graph, apply the mass transport principle to $F(y,z)=\pi(y)\sum_{z'\sim z}|p_t(y,z)-p_t(y,z')|(d(y,z)+1)^{k-1}$ in place of the exchange of sums. The increments of $\mathbb E[\deg(\rho)\mathbb E_\rho d(\rho,X_t^J)^k]$ are then at most $\frac k8\mathbb E\Phi_{t,k}(\rho)$ and the same recursion applies. $\square$

*Proof of the displacement bounds in Theorem B, for the $J$-walk.* If $G$ is transitive, $a_t$ is constant. The case $k=1$ above, with $W=V$ or $W=W_j$, gives
$$a_n(x)\le\tfrac14+6\sqrt{dn}\le6.25\sqrt{dn}\qquad\text{for every }x. \tag{3.3}$$
The martingale $J^{n-r}g(X^J_r)$ with $g=d(x,\cdot)$ has conditional variance at most $\frac14$ per step, because the walk moves with probability $\frac14$ and $J^{n-r}g$ is 1-Lipschitz. So $\mathbb E_xd(x,X^J_n)^2\le a_n(x)^2+\frac n4\le40\,dn$. (For $d=1$ the graph is an edge and the bounds hold trivially.)

If there are $m$ orbits, some $y$ has $a_n(y)\le\frac14+6\sqrt{Dn}$, because the averages have this upper bound as limit superior and $a_n$ takes at most $m$ values. The quotient graph is connected with $m$ vertices, so every $x$ is within distance $m-1$ of the orbit of $y$. The function $a_n$ is 2-Lipschitz, since $a_n(x)-a_n(x')=(J^nd_x-J^nd_{x'})(x)+J^nd_{x'}(x)-J^nd_{x'}(x')$. Hence $a_n(x)\le\frac14+6\sqrt{Dn}+2m$ for every $x$, and the variance bound applies again. $\square$

## 4. Diffusion at a vertex gives doubling at that vertex

**Lemma 5.** Let $R\ge1$ and $t\ge12R$ be integers with $a_t(o)\le R/4$. Then
$$\pi(B(o,2R))\le4\exp(576\,DR^2/t)\,\pi(B(o,R)).$$

This is Zhou's implication from diffusion to doubling at a single vertex. The proof is a version of the one in [the earlier note](../../hutchcroft-munch/stationary/local-duality.md).

*Proof.* Let $y\in B(o,2R)$ and $\delta=12R/t\le1$. Start $X$ at $o$ and $Y$ at $y$. Before meeting, with probability $1-\delta$ use the coupling of Lemma 1. With probability $\delta$ let $X$ take a $J$-step while $Y$ moves one step along a geodesic toward the present position of $X$. After meeting use identical $J$-steps. In the second case the expected distance falls by at least $1-\frac14$. So $\frac34\delta\,\mathbb E(\tau\wedge t)\le2R$ and $\mathbb P(\tau>t)\le\frac{8R}{3\delta t}=\frac29\leq\frac14$. The first coordinate is a $J$-walk, so $\mathbb P(X_t\in B(o,R))\ge\frac34$ by Markov's inequality, and $\mathbb P(Y_t\in B(o,R))\ge\frac12$.

Given its own past ending at $v$, the next step of $Y$ has law $(1-\delta)J_v+\delta\mu$ with $\mu$ either supported on neighbors of $v$ or a mixture of such a law with $J_v$, so $\mu\le4DJ_v$. The relative density to $J_v$ has second moment $1+\delta^2(\sum\mu^2/J_v-1)\le1+4D\delta^2$. Multiplying over the steps, the density $\mathcal L$ of the path of $Y$ relative to the $J$-walk from $y$ has $\mathbb E\mathcal L^2\le\exp(4D\delta^2t)$. By Cauchy–Schwarz
$$\tfrac12\le(\mathbb E\mathcal L^2)^{1/2}J^t(y,B(o,R))^{1/2},\qquad J^t(y,B(o,R))\ge\tfrac14\exp(-576DR^2/t).$$
Sum against $\pi(y)$ over $y\in B(o,2R)$, using $\sum_y\pi(y)J^t(y,B(o,R))=\pi(B(o,R))$. $\square$

*Proof of the doubling bound in Theorem B.* If $R\ge8125d$, take $t=\lfloor R^2/(625d)\rfloor$. Then $t\ge13R-1\ge12R$ and $a_t\le6.25\sqrt{dt}\le R/4$ by (3.3), while $R^2/t\le1250d$. Lemma 5 gives the ratio $4\exp(720000d^2)$. If $R<8125d$, the ratio is at most $|B(x,2R)|\le(d+1)^{2R}\le e^{16250d^2}$. $\square$

*Proof of the doubling statement in Theorem A.* Fix $R$ and let $M\ge1$. If $R\ge13M$, take $t=\lfloor R^2/M\rfloor$. Then $t\ge13R-1\ge12R$ and $R^2/t\le2M$. By the moment bound for the $J$-walk, for each $k$ all but a $\pi$-fraction $m_k(t)(4/R)^k\le C(D,k)M^{-k/2}$ of the vertices satisfy $a_t(x)\le R/4$. For these, Lemma 5 bounds $\log(|B(x,2R)|/|B(x,R)|)$ by $\log(4D)+1152DM$. If $R<13M$, the same quantity is at most $26M\log(D+1)$ at every vertex. So for a constant $C_D$ the fraction of vertices where the logarithm exceeds $C_DM$ is at most $C(D,k)M^{-k/2}$ for all $M\ge1$, uniformly in $R$. Take $k>2p$ and integrate the tail. $\square$

## 5. Proof of Theorem D

Work with the $J$-walk. Polynomial growth and [2512.03968v2, Proposition 2.6](https://arxiv.org/abs/2512.03968v2) give $\mathbb E_yd(y,X_t)\le C\sqrt{n\log n}$ for the $P$-walk, all $y$, $n\geq 2$ and $t\le n$. The $J$-walk at time $t$ is the $P$-walk at an independent binomial time at most $t$, so $a_t(y)\le C\sqrt{n\log n}$ also. By Azuma–Hoeffding for the martingale of Section 2, there is $A=A(D)$ such that with $s=\lceil A\sqrt{n\log n}\rceil$
$$\mathbb P_y(d(y,X^J_t)\ge s)\le n^{-1}\qquad(y\in V,\ t\le n). \tag{5.1}$$
Let $V(r)=\pi(B(x,r))$. If $V(i(s+1))>2V((i-1)(s+1))$ for $1\le i\le l$, then $2^l\le D(1+l(s+1))^{2D-2}$, so $l\le C\log n$. Hence there is $r\le C(s+1)\log n\le C\sqrt n(\log n)^{3/2}$ with $V(r+s+1)\le2V(r)$. Put $W=B(x,r)$.

Return to the proof of Lemma 4 with $k=1$. For $y\in W$, the edges having no endpoint in $W^{+s}$ contribute at most $\frac14\sum_{d(y,z)\ge s}\pi(z)p_t(y,z)\le\frac1{4n}$ to the increment at $y$. The remaining edges have both endpoints in $W^{+(s+1)}$. So for $1\le t<n$
$$S^1_W(t+1)-S^1_W(t)\le\tfrac18\sum_{z\in W^{+(s+1)}}\Phi_{t,1}(z)+\frac{\pi(W)}{4n}\le\Bigl(6\sqrt{D/t}+\frac1{4n}\Bigr)\pi(W).$$
Summing, the $\pi$-average of $a_n$ over $W$ is at most $\frac12+12\sqrt{Dn}$. Markov's inequality gives the first statement.

For the second, let $C_1$ be the constant for $\varepsilon=\frac12$ and $n=\lfloor R^2/(16C_1^2)\rfloor$, with $C_1\ge1$. For $R\ge C(D)$ we have $n\ge\max(2,12R)$ and there is a vertex $y$ with $d(x,y)\le CR(\log R)^{3/2}$ and $a_n(y)\le C_1\sqrt n\le R/4$. Apply Lemma 5. For smaller $R$ take $y=x$. $\square$

## 6. Other walks

Let $Y$ be the walk with kernel $P$ and let $N$ be binomial with parameters $(2n,\frac12)$, independent of $Y$. Then $Y_N$ has the law of $X^J_{2n}$ and $d(Y_n,Y_N)\le|N-n|$. Hence in $L^k$
$$\|d(x,Y_n)\|_k\le\|d(x,X^J_{2n})\|_k+\|N-n\|_k\le\|d(x,X_{2n}^J)\|_k+C_k\sqrt n$$
at every $x$. This transfers the moment bounds in A, C, D and in the quasi-transitive case. For $k=2$ in Theorem B it gives $\mathbb E_xd(x,Y_n)^2\le(\sqrt{80dn}+\sqrt{n/2})^2\le94\,dn$. For simple random walk use $N$ binomial with parameters $(4n,\frac14)$.

For the order in $d$: on $\mathbb Z^{d/2}$ each coordinate of $X_n$ has standard deviation $\sqrt{n/d}$ and is asymptotically Gaussian, so $\mathbb E|X_n|_1\sim\frac d2\sqrt{2n/(\pi d)}=\sqrt{dn/2\pi}$. $\square$

## Where the argument stops

The sum over starting points cannot be dropped. For the walk on $\mathbb Z$ with $P(x,x)=\frac12$, $P(x,x\pm1)=\frac14(1\pm\delta)$, every ingredient of Sections 1 and 2 holds with uniform constants, yet $\mathbb E_xd(x,X_n)\geq\delta n/2$ for every $x$. It is reversible for a measure growing exponentially, so Theorem C fails for lack of the sets $W_j$. A pointwise theorem must therefore use that all edge conductances are equal, which is not used here beyond boundedness and the polynomial growth theorem.

## Checks

`python3 check.py` (numpy, scipy, networkx; floating point, not part of the proof) computes $W_1$ on every edge of nine finite graphs, five of them irregular and six of them with triangles, and tests for $0\le t\le400$ the exchange identity, the increment inequality, (1.1), (3.2) and Lemma 5. The test of Lemma 5 is weak, since its right side is very large at these sizes. Lemma 2 is only evaluated on one long strip, where the normalized sums for $q=1,2,3$ stay below one for $t\le1024$. Expected last line: `all assertions passed`.
