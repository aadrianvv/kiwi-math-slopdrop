# Ten square slopes and the excess of representations by squares

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

All implied constants are absolute. The accompanying [exact-arithmetic check](check-ten-slopes.py) verifies the finite identities; the proof does not depend on running it.

Let $B\subseteq\mathbb Z_{\ge0}$ be an additive complement of the positive squares: all sufficiently large integers are sums of an element of $B$ and a positive square. Put
$$
 f(n)=\#\{(b,i)\in B\times\mathbb Z_{\ge1}: n=b+i^2\}.
$$

**Theorem.** For all sufficiently large $N$ (depending on $B$),
$$
 \boxed{\quad\sum_{n=1}^N f(n)-N\gg N^{19/24}.\quad} \tag{1}
$$
This holds also if nonnegative squares are used throughout.

[**Ding, Krause, Sándor, Sun and Zhang**, *Cross representations of additive complements of $r$-th powers*, arXiv:2512.15407v6, Theorem 2 and Corollary 2, pp. 3–4](https://arxiv.org/pdf/2512.15407v6#page=3) gave $N^{3/4}/\sqrt{\max_{h\le N}\tau(h)}$, hence $N^{3/4-o(1)}$. This improvement concerns **excess**, not the exact optimal counting constant in [Erdős #33](https://www.erdosproblems.com/33).

We force several simultaneous square factorizations with prescribed differences. At each summand they produce a set of small arithmetic projections along rational-square slopes. The exponent in (1) comes from choosing ten such slopes compatible with one step of the Katz–Tao iteration. This is not a new general arithmetic Kakeya record.

## 1. Four projections

For a rational pair $g=(r,d)$ write $\pi_t(g)=r+td$. Set
$$
 I=\{1089,529,81,729\}=\{33^2,23^2,9^2,27^2\}.
$$
Suppose $G$ is a finite set of rational pairs with distinct $d$-coordinates, and $|\pi_t(G)|\le M$ for every $t\in I$. We claim that
$$
 |G|\le M^{7/4}. \tag{2}
$$
This is a variant of the [Katz–Tao $7/4$ argument, §4](https://arxiv.org/pdf/math/9906097#page=5), with coefficients chosen for the square slopes used in §2.

Form pairs $(g,h)\in G^2$ with the same value $X=\pi_{1089}(g)=\pi_{1089}(h)$. Identify such a pair with the triple $z=(X,d,e)$ where $d,e$ are the respective second coordinates. The set $V$ of these triples has size at least $|G|^2/M$ by Cauchy–Schwarz. On a triple, the four projections of $g$ are
$$
 X,\quad X-560d,\quad X-1008d,\quad X-360d,
$$
and similarly for $h$ with $e$ in place of $d$.

Count ordered pairs $z=(X,d,e),z'=(X',d',e')$ of triples of $V$ satisfying
$$
 X-560d=X'-560d',\qquad X-1008e=X'-1008e'. \tag{3}
$$
There are at least $|V|^2/M^2$ such pairs, again by Cauchy–Schwarz. Record just
$$
 A=X-1008d,\qquad B=X-560e,\qquad C=X'-360d'.
$$
The first equality of (3) gives $4X+5X'=14C-5A$, and the second gives
$$
 5040e'=4X+5X'-9B=14C-5A-9B.
$$
Hence $e'$ is known. Injectivity of the second coordinate on $G$ recovers $h'$ and thus $X'$. The first identity now recovers $X$, and the recorded data recover $d,e,d'$. So the count is at most $M^3$. Together the bounds give $|G|^4\le M^7$, proving (2).

## 2. A square-slope iteration

Define
$$
 T(t)=1+4\frac{t-1}{t-441}.
$$
The values of $T$ at $1089,529,81,729$ respectively are $625/81,25,1/9,100/9$. Thus
$$
 \mathcal S=\{1,441\}\cup I\cup T(I)
$$
consists of ten positive rational squares.

**Projection lemma.** Let $G$ be a finite set of rational pairs $(r,d)$ with distinct $d$-coordinates. If $|\pi_s(G)|\le M$ for every $s\in\mathcal S$, then
$$
 |G|\ll M^{12/7}. \tag{4}
$$

We use the vertical-pair method of [Katz and Tao, *Recent progress on the Kakeya conjecture*, §3](https://arxiv.org/pdf/math/0010069#page=10), with the precise slopes just given. Put
$$
 V=\{(g,h)\in G^2:\pi_1(g)=\pi_1(h)\},\qquad |V|\ge |G|^2/M.
$$
Assume $G$ nonempty. For $g=(r,d),h=(s,e)$ in such a pair define
$$
 \nu(g,h)=d+\frac14\pi_{441}(h).
$$
Each fiber $V_\nu$ of this map has at most $M$ elements: knowing $\pi_{441}(h)$ recovers $d$ and hence $g$, then $\pi_1(h)=\pi_1(g)$ and $\pi_{441}(h)$ recover $h$. In particular the map to $h$ alone is injective on each fiber.

For each $t\in I$ we have on $V$
$$
 \nu(g,h)=\frac{\pi_{T(t)}(g)}{T(t)-1}
          +\frac{110\pi_t(h)}{t-1}. \tag{5}
$$
Indeed writing $X=\pi_1(g)=\pi_1(h)$ leaves coefficients $1/4,1,110$ on $X,d,e$, respectively. The map $(g,h)\mapsto(\pi_{T(t)}(g),\pi_t(h))$ has at most $M^2$ images, and by (5) its fibers are contained in single $\nu$-fibers.

For each of the four $t$, mark the map fibers of size less than $|V|/(8M^2)$. Their union over all $t$ contains at most half of $V$. Pick a nonempty $V_\nu$ of size $k$ having at least half its elements unmarked, and project these unmarked elements onto their second entries $h$ to obtain $G'\subseteq G$ with $|G'|\ge k/2$. For each $t\in I$,
$$
 |\pi_t(G')|\le 8M^2 k/|V|,
$$
since each represented map fiber has size at least $|V|/(8M^2)$ and lies entirely inside $V_\nu$. Distinct projection values require disjoint map fibers. The second coordinates in $G'$ are distinct. Hence by (2),
$$
 k/2\ll (M^2 k/|V|)^{7/4},\qquad
 |V|\ll M^2 k^{3/7}\le M^{17/7}.
$$
Together with $|G|^2\le M|V|$ this proves (4).

## 3. Simultaneous square factorizations

Write $Q=\sqrt N$ and let
$$
 \Lambda=\{1,21,33,23,9,27,25/9,5,1/3,10/3\},\qquad
 H=2390850,\qquad \epsilon=2^{-240}.
$$
Here $\{\lambda^2:\lambda\in\Lambda\}=\mathcal S$, and both $H\lambda$ and $H/\lambda$ are integers for each $\lambda$. Since all but a fixed number of the positive integers through $\epsilon N$ are covered, using at most $\sqrt{\epsilon}Q+1$ possible squares per summand, for all large $N$ we can choose
$$
 \mathcal A\subseteq B\cap[0,\epsilon N],\qquad
 |\mathcal A|=\lfloor\sqrt{\epsilon}Q/2\rfloor.
$$

For every integer $d\in[\epsilon^{3/4}Q,2\epsilon^{3/4}Q]$ partition $\mathcal A$ by residue modulo $4H^2d$. For every $a$ with more than ten **larger** elements of $\mathcal A$ in its class, select one such element $b$ so that
$$
 r=\frac{b-a}{4H^2 d}\notin\{\lambda^2 d:\lambda\in\Lambda\}.
$$
This is possible since the positive integer $r$ is distinct for distinct $b$ at fixed $a,d$. At most $11\cdot4H^2d$ choices of $a$ are ineligible, less than $|\mathcal A|/2$ for large $N$ since $88H^2\epsilon^{1/4}<1/5$. We have selected $\gg Q^2$ records $(a,b,d)$, with **at most one per pair $(a,d)$**. In fact at least $|\mathcal A|/3$ summands $a$ have records for at least one quarter of the possible $d$: otherwise the total would be below half the Cartesian product. Both counts are $\gg Q$.

For each record and $\lambda\in\Lambda$ put
$$
 i_\lambda=H(r/\lambda+\lambda d),\qquad
 j_\lambda=H(r/\lambda-\lambda d).
$$
They are nonzero integers by construction, with $i_\lambda>0$ and
$$
 i_\lambda^2-j_\lambda^2=4H^2rd=b-a,\qquad
 n_\lambda:=a+i_\lambda^2=b+j_\lambda^2. \tag{6}
$$
All $n_\lambda$ lie in $[1,N]$: indeed $r\le\epsilon^{1/4}Q/(4H^2)$, so
$$
 i_\lambda\le (\epsilon^{1/4}/H+66H\epsilon^{3/4})Q<Q/2.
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
by (6), where the last set denotes scalar dilation. By (4), $|G_a|\ll |J_a|^{12/7}$. For $\gg Q$ summands we have $|G_a|\gg Q$, forcing $|J_a|\gg Q^{7/12}$. Finally
$$
 Q^{19/12}\ll\sum_{a\in\mathcal A}|J_a|
 \le\sum_{\substack{1\le n\le N\\f(n)\ge2}} f(n)
 \le 2\sum_{n=1}^N(f(n)-1)_+.
$$
The positive excess differs from $\sum f(n)-N$ by at most the fixed number of uncovered integers. This proves (1).

In fact the positive-excess estimate needs only $\lfloor\sqrt{\epsilon}Q/2\rfloor$ elements in $[0,\epsilon N]$, without a covering hypothesis.

**Companion:** [Counting consequence](COUNTING-TEN.md).
