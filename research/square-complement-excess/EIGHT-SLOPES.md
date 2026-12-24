# Eight square slopes and the excess of representations by squares

Research draft. All implied constants are absolute. The accompanying [exact-arithmetic check](check-eight-slopes.py) verifies the finite identities; the proof does not depend on running it.

Let $B\subseteq\mathbb Z_{\ge0}$ be an additive complement of the positive squares: all sufficiently large integers are sums of an element of $B$ and a positive square. Put
$$
 f(n)=\#\{(b,i)\in B\times\mathbb Z_{\ge1}: n=b+i^2\}.
$$

**Theorem.** For all sufficiently large $N$ (depending on $B$),
$$
 \boxed{\quad\sum_{n=1}^N f(n)-N\gg N^{15/19}.\quad} \tag{1}
$$
This holds also if nonnegative squares are used throughout.

[**Ding, Krause, Sándor, Sun and Zhang**, *Cross representations of additive complements of $r$-th powers*, arXiv:2512.15407v6, Theorem 2 and Corollary 2, pp. 3–4](https://arxiv.org/pdf/2512.15407v6#page=3) gave $N^{3/4}/\sqrt{\max_{h\le N}\tau(h)}$, hence $N^{3/4-o(1)}$. This improvement concerns **excess**, not the exact optimal counting constant in [Erdős #33](https://www.erdosproblems.com/33).

We force several simultaneous square factorizations with prescribed differences. At each summand they produce a set of small arithmetic projections along rational-square slopes. The exponent in (1) comes from choosing eight such slopes compatible with one step of the Katz–Tao iteration. This is not a new general arithmetic Kakeya record.

## 1. Three equally spaced projections

We include the [Katz–Tao $11/6$ argument, §3](https://arxiv.org/pdf/math/9906097#page=4). Suppose $G$ is a finite set of pairs $(u,v)$ of rationals such that $u,v,u+v$ each take at most $M$ values on $G$, and $u-v$ is injective on $G$. Then
$$
 |G|\ll M^{11/6}. \tag{2}
$$

Form $V=\{(u,v,w):(u,v),(u,w)\in G\}$. By Cauchy–Schwarz, $|V|\ge |G|^2/M$. On $V$ take the three maps
$$
 F_1=(u+v,u+w),\qquad F_2=(v,w),\qquad F_3=(u+v,w).
$$
Each has at most $M^2$ images. There are $\gg |V|^4/M^6$ paths of four triples $z_0,z_1,z_2,z_3$ such that $F_i(z_{i-1})=F_i(z_i)$ for $1\le i\le3$. Indeed, assuming $V$ nonempty, repeatedly remove a nonempty fiber of any map within the remaining set if its size is below $|V|/(6M^2)$. Each map-image pair is charged at most once, so at least $|V|/2$ triples survive, and at each of the three steps at least $|V|/(6M^2)$ choices remain.

Write $z_i=(u_i,v_i,w_i)$. A path is determined by $z_0,u_2,v_3$. In fact
$$
 u_3-w_3=u_2-v_3+v_0-w_0
$$
since $v_0-w_0=v_1-w_1=v_2-w_2$, $w_2=w_3$, and $u_2+v_2=u_3+v_3$. Injectivity on $(u_3,w_3)\in G$ recovers $u_3,w_3$, and the three equalities of images now recover all remaining entries backwards. This proves $|V|^4/M^6\ll |V|M^2$, hence (2).

For $\pi_t(r,d)=r+td$, (2) applies to any three equally spaced distinct slopes $t_1,t_2,t_3$ when $d$ is injective. Just take $u=\pi_{t_1}$ and $v=\pi_{t_3}$, so $u+v=2\pi_{t_2}$ and $u-v=(t_1-t_3)d$.

## 2. A square-slope iteration

Let
$$
 I=\{1/16,25/16,49/16\},\qquad
 T(t)=1+\frac{105}{4}\frac{t-1}{t-1/4}.
$$
The three values of $T$, in order, are $529/4,49/4,81/4$. Thus
$$
 \mathcal S=\{1,1/4\}\cup I\cup T(I)
$$
consists of eight positive rational squares.

**Projection lemma.** Let $G$ be a finite set of rational pairs $(r,d)$ with distinct $d$-coordinates. If $|\pi_s(G)|\le M$ for every $s\in\mathcal S$, then
$$
 |G|\ll M^{19/11}. \tag{3}
$$

We use the vertical-pair method of [Katz and Tao, *Recent progress on the Kakeya conjecture*, §3](https://arxiv.org/pdf/math/0010069#page=10), with the precise slopes just given. Put
$$
 V=\{(g,h)\in G^2:\pi_1(g)=\pi_1(h)\},\qquad |V|\ge |G|^2/M.
$$
Assume $G$ nonempty. For $g=(r,d),h=(s,e)$ in such a pair define
$$
 \nu(g,h)=d+\frac4{105}\pi_{1/4}(h).
$$
Each fiber $V_\nu$ of this map has at most $M$ elements: knowing $\pi_{1/4}(h)$ recovers $d$ and hence $g$, then $\pi_1(h)=\pi_1(g)$ and $\pi_{1/4}(h)$ recover $h$. In particular the map to $h$ alone is injective on each fiber.

For each $t\in I$ we have on $V$
$$
 \nu(g,h)=\frac{\pi_{T(t)}(g)}{T(t)-1}
          -\frac{3\pi_t(h)}{105(t-1)}. \tag{4}
$$
Indeed writing $X=\pi_1(g)=\pi_1(h)$ leaves coefficients $4/105,1,-3/105$ on $X,d,e$, respectively. The map $(g,h)\mapsto(\pi_{T(t)}(g),\pi_t(h))$ has at most $M^2$ images, and by (4) its fibers are contained in single $\nu$-fibers.

For each of the three $t$, mark the map fibers of size less than $|V|/(6M^2)$. Their union over all $t$ contains at most half of $V$. Pick a nonempty $V_\nu$ of size $k$ having at least half its elements unmarked, and project these unmarked elements onto their second entries $h$ to obtain $G'\subseteq G$ with $|G'|\ge k/2$. For each $t\in I$,
$$
 |\pi_t(G')|\le 6M^2 k/|V|,
$$
since each represented map fiber has size at least $|V|/(6M^2)$ and lies entirely inside $V_\nu$. Distinct projection values require disjoint map fibers. The slopes in $I$ are equally spaced and the second coordinates in $G'$ are distinct. Hence by (2),
$$
 k/2\ll (M^2 k/|V|)^{11/6},\qquad
 |V|\ll M^2 k^{5/11}\le M^{27/11}.
$$
Together with $|G|^2\le M|V|$ this proves (3).

## 3. Simultaneous square factorizations

Write $Q=\sqrt N$ and let
$$
 \Lambda=\{1,1/2,1/4,5/4,7/4,23/2,7/2,9/2\},\qquad
 H=28980,\qquad \epsilon=2^{-160}.
$$
Here $\{\lambda^2:\lambda\in\Lambda\}=\mathcal S$, and both $H\lambda$ and $H/\lambda$ are integers for each $\lambda$. Since all but a fixed number of the positive integers through $\epsilon N$ are covered, using at most $\sqrt{\epsilon}Q+1$ possible squares per summand, for all large $N$ we can choose
$$
 \mathcal A\subseteq B\cap[0,\epsilon N],\qquad
 |\mathcal A|=\lfloor\sqrt{\epsilon}Q/2\rfloor.
$$

For every integer $d\in[\epsilon^{3/4}Q,2\epsilon^{3/4}Q]$ partition $\mathcal A$ by residue modulo $4H^2d$. For every $a$ with more than eight **larger** elements of $\mathcal A$ in its class, select one such element $b$ so that
$$
 r=\frac{b-a}{4H^2 d}\notin\{\lambda^2 d:\lambda\in\Lambda\}.
$$
This is possible since the positive integer $r$ is distinct for distinct $b$ at fixed $a,d$. At most $9\cdot4H^2d$ choices of $a$ are ineligible, less than $|\mathcal A|/2$ for large $N$ since $72H^2\epsilon^{1/4}<1/5$. We have selected $\gg Q^2$ records $(a,b,d)$, with **at most one per pair $(a,d)$**. In fact at least $|\mathcal A|/3$ summands $a$ have records for at least one quarter of the possible $d$: otherwise the total would be below half the Cartesian product. Both counts are $\gg Q$.

For each record and $\lambda\in\Lambda$ put
$$
 i_\lambda=H(r/\lambda+\lambda d),\qquad
 j_\lambda=H(r/\lambda-\lambda d).
$$
They are nonzero integers by construction, with $i_\lambda>0$ and
$$
 i_\lambda^2-j_\lambda^2=4H^2rd=b-a,\qquad
 n_\lambda:=a+i_\lambda^2=b+j_\lambda^2. \tag{5}
$$
All $n_\lambda$ lie in $[1,N]$: indeed $r\le\epsilon^{1/4}Q/(4H^2)$, so
$$
 i_\lambda\le (\epsilon^{1/4}/H+23H\epsilon^{3/4})Q<Q/2.
$$
At each height the two representations with positive roots $i_\lambda,|j_\lambda|$ are distinct because $a\ne b$.

## 4. Counting the excess

For $a\in\mathcal A$ put
$$
 J_a=\{i\in\mathbb Z_{\ge1}:a+i^2\le N,\ f(a+i^2)\ge2\}.
$$
For fixed $a$ let $G_a$ consist of the pairs $(r,d)$ from its records. They have distinct $d$-coordinates. For every $\lambda\in\Lambda$,
$$
 \pi_{\lambda^2}(r,d)=r+\lambda^2d=\frac{\lambda}{H}i_\lambda
 \in\frac{\lambda}{H}J_a
$$
by (5), where the last set denotes scalar dilation. By (3), $|G_a|\ll |J_a|^{19/11}$. For $\gg Q$ summands we have $|G_a|\gg Q$, forcing $|J_a|\gg Q^{11/19}$. Finally
$$
 Q^{30/19}\ll\sum_{a\in\mathcal A}|J_a|
 \le\sum_{\substack{1\le n\le N\\f(n)\ge2}} f(n)
 \le 2\sum_{n=1}^N(f(n)-1)_+.
$$
The positive excess differs from $\sum f(n)-N$ by at most the fixed number of uncovered integers. This proves (1).

In fact the positive-excess estimate needs only $\lfloor\sqrt{\epsilon}Q/2\rfloor$ elements in $[0,\epsilon N]$, without a covering hypothesis.
