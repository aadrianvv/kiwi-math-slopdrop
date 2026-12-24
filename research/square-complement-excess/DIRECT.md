# A projection bound for the representation excess of square complements

Research draft.

Let $B\subseteq\mathbb Z_{\ge0}$ be an additive complement of the positive squares: all sufficiently large integers are sums of an element of $B$ and a positive square. Put
$$
 f(n)=\#\{(b,i)\in B\times\mathbb Z_{\ge1}: n=b+i^2\}.
$$

**Theorem.** For all sufficiently large $N$ (depending on $B$),
$$
 \boxed{\quad\sum_{n=1}^N f(n)-N\gg N^{11/14}.\quad} \tag{1}
$$
This holds also if nonnegative squares are used throughout.

[**Ding, Krause, Sándor, Sun and Zhang**, *Cross representations of additive complements of $r$-th powers*, arXiv:2512.15407v6, Theorem 2 and Corollary 2, pp. 3–4](https://arxiv.org/pdf/2512.15407v6#page=3) gave $N^{3/4}/\sqrt{\max_{h\le N}\tau(h)}$, hence $N^{3/4-o(1)}$. The improvement here comes from forcing several simultaneous square factorizations with a prescribed family of root differences, and applying an arithmetic projection estimate separately at each summand. It concerns **excess**, not the exact optimal counting constant in [Erdős #33](https://www.erdosproblems.com/33).

## 1. The projection input

We recall the [Katz–Tao $7/4$ argument, §4](https://arxiv.org/pdf/math/9906097#page=5). Suppose $G$ is a finite set of pairs $(u,v)$ of integers such that $u,v,u+v,u+2v$ each take at most $M$ values on $G$, and $u-v$ is injective on $G$. Then
$$
 |G|\le M^{7/4}. \tag{2}
$$

Indeed form $V=\{(u,v,w):(u,v),(u,w)\in G\}$. By Cauchy–Schwarz, $|V|\ge |G|^2/M$. The number of ordered pairs of triples $(u_0,v_0,w),(u_1,v_1,w)$ in $V$ with $u_0+2v_0=u_1+2v_1$ is at least $|V|^2/M^2$, by counting equal images under $(u,v,w)\mapsto(u+2v,w)$. Record the three data
$$
 u_0+v_0,\qquad u_0+w,\qquad v_1.
$$
They determine $u_1-w=2(u_0+v_0)-(u_0+w)-2v_1$. Since $(u_1,w)\in G$, injectivity determines $u_1,w$ and then $u_0,v_0$. Thus the number of pairs of triples is at most $M^3$. Combining gives (2).

## 2. Selecting differences at each summand

Write $Q=\sqrt N$ and let
$$
 \Lambda=\{47,23,37,33\},\qquad H=\operatorname{lcm}\{\lambda:\lambda\in\Lambda\}.
$$
Fix an absolute constant $\epsilon>0$ sufficiently small in terms of these data. Since all but a fixed number of the positive integers through $\epsilon N$ are covered, using at most $\sqrt{\epsilon}Q+1$ possible squares per summand, for all large $N$ we can choose
$$
 \mathcal A\subseteq B\cap[0,\epsilon N],\qquad
 |\mathcal A|=\lfloor\sqrt{\epsilon}Q/2\rfloor.
$$

For every integer $d\in[\epsilon^{3/4}Q,2\epsilon^{3/4}Q]$ partition $\mathcal A$ by residue modulo $4H^2d$. For every $a$ with more than four **larger** elements of $\mathcal A$ in its class, select one such element $b$ so that
$$
 r=\frac{b-a}{4H^2 d}\notin\{\lambda^2 d:\lambda\in\Lambda\}.
$$
This is possible since the positive integer $r$ is distinct for distinct $b$ at fixed $a,d$. At most $5\cdot4H^2d$ choices of $a$ are ineligible, less than $|\mathcal A|/2$ for sufficiently small $\epsilon$ and large $N$. We have selected $\gg Q^2$ records $(a,b,d)$, with **at most one per pair $(a,d)$**. Since the number of $d$ is $O(Q)$ and $|\mathcal A|\le Q$, at least $\gg Q$ different $a$ have $\gg Q$ distinct selected $d$.

For each record and $\lambda\in\Lambda$ put
$$
 i_\lambda=H(r/\lambda+\lambda d),\qquad
 j_\lambda=H(r/\lambda-\lambda d).
$$
They are nonzero integers by construction, with $i_\lambda>0$ and
$$
 i_\lambda^2-j_\lambda^2=4H^2rd=b-a,\qquad
 n_\lambda:=a+i_\lambda^2=b+j_\lambda^2. \tag{3}
$$
All $n_\lambda$ lie in $[1,N]$: indeed $r\le\epsilon^{1/4}Q/(4H^2)$ and $d\le2\epsilon^{3/4}Q$, so $\epsilon$ can be chosen to make $i_\lambda<Q/2$ simultaneously. At each height the two representations with positive roots $i_\lambda,|j_\lambda|$ are distinct because $a\ne b$.

## 3. Applying the projection estimate

For $a\in\mathcal A$ put
$$
 J_a=\{i\in\mathbb Z_{\ge1}:a+i^2\le N,\ f(a+i^2)\ge2\}.
$$
By (3), all four $i_\lambda$ belong to $J_a$. For fixed $a$, form the set $G_a$ of pairs
$$
 u=r+47^2 d,\qquad v=r+23^2 d
$$
over its selected records. The difference $(47^2-23^2)d$ is injective by the one-record condition. Moreover
$$
 47^2+23^2=2\cdot37^2,\qquad
 47^2+2\cdot23^2=3\cdot33^2.
$$
Consequently $u,v,u+v,u+2v$ are fixed nonzero scalar multiples of $i_{47},i_{23},i_{37},i_{33}$ respectively. Applying (2) with $M=|J_a|$ gives
$$
 \#\{\text{records at }a\}=|G_a|\le |J_a|^{7/4}.
$$
For $\gg Q$ summands this forces $|J_a|\gg Q^{4/7}$. Finally
$$
 Q^{11/7}\ll\sum_{a\in\mathcal A}|J_a|
 \le\sum_{\substack{1\le n\le N\\f(n)\ge2}} f(n)
 \le 2\sum_{n=1}^N(f(n)-1)_+.
$$
The last positive excess differs from $\sum f(n)-N$ by at most the fixed number of uncovered integers. This proves (1).

In fact the positive-excess estimate needs only $\lfloor\sqrt{\epsilon}Q/2\rfloor$ elements in $[0,\epsilon N]$, without a covering hypothesis. The same proof works with any finite rational-square slope set for which an arithmetic projection inequality is available, clearing denominators in (3).

