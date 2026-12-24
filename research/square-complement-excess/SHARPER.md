# A power gain for the representation excess of square complements

Research draft. All implied constants are absolute unless indicated.

Let $B\subseteq\mathbb Z_{\ge0}$ be an additive complement of the positive squares: all sufficiently large integers are sums of an element of $B$ and a positive square. Put
$$
 f(n)=\#\{(b,i)\in B\times\mathbb Z_{\ge1}: n=b+i^2\},\qquad
 T(N)=\max_{1\le h\le N}\tau(h),
$$
where $\tau(h)$ is the number of positive divisors.

**Theorem.** For all sufficiently large $N$ (depending on $B$),
$$
 \boxed{\quad\sum_{n=1}^N f(n)-N\gg
 \frac{N^{79/105}}{T(N)^{1/15}}.\quad} \tag{1}
$$
This holds also if nonnegative squares are used throughout. Since $T(N)=N^{o(1)}$, the exponent is $3/4+1/420-o(1)$.

[**Ding, Krause, Sándor, Sun and Zhang**, *Cross representations of additive complements of $r$-th powers*, arXiv:2512.15407v6, Theorem 2 and Corollary 2, pp. 3–4](https://arxiv.org/pdf/2512.15407v6#page=3) gave $N^{3/4}/T(N)^{1/2}$, hence $N^{3/4-o(1)}$. As there, a common square height for two summands has multiplicity controlled by a divisor bound. Here we also force many differences with several simultaneous square factorizations. A Katz–Tao projection argument first at individual summands and then globally prevents too much concentration at heights with many representations.

This is an estimate on **excess**. It does not determine the minimum possible counting constant for square complements in [Erdős #33](https://www.erdosproblems.com/33).

## 1. A weighted projection inequality

Here is the form of the [Katz–Tao $7/4$ argument, §4](https://arxiv.org/pdf/math/9906097#page=5) we need, with the fiber multiplicity and coefficients explicit.

Let $G$ be a finite set of ordered pairs $(u,v)$ of rationals. Suppose each of
$$
 u,\quad v,\quad u+A v,\quad u+B'v,\quad u+C v
$$
takes at most $M$ values on $G$, where $A,B'$ are nonzero rationals and
$C=A(1+1/B')$. Suppose also that $u-v$ takes each value at most $D$ times. Then
$$
 |G|^4\le M^7 D. \tag{2}
$$

Indeed form $V=\{(u,v,w):(u,v),(u,w)\in G\}$. By Cauchy–Schwarz, $|V|\ge |G|^2/M$. The number of ordered pairs of triples $(u_0,v_0,w),(u_1,v_1,w)$ in $V$ with $u_0+C v_0=u_1+C v_1$ is at least $|V|^2/M^2$, by counting equal images under $(u,v,w)\mapsto (u+C v,w)$. Record
$$
 u_0+A v_0,\qquad u_0+B'w,\qquad v_1.
$$
These data determine
$$
 u_1-w=\frac CA (u_0+A v_0)-\frac1{B'}(u_0+B'w)-C v_1.
$$
There are at most $D$ possibilities for $(u_1,w)\in G$, then at most one for $u_0,v_0$. This gives the upper bound $M^3D$ and proves (2).

## 2. Selecting pairs with many factorizations

Write
$$
 Q=\sqrt N,\qquad L=T(N),\qquad E=\sum_{n=1}^N (f(n)-1)_+.
$$
Take the fixed sets of positive rationals
$$
 \Lambda=\{47,23,37,33\},\qquad
 \mathcal R=\{1/2,1,2/3,1/3,4\},\qquad
 \mathcal T=\{\lambda q:\lambda\in\Lambda,\ q\in\mathcal R\}.
$$
Choose a fixed positive integer $H$ such that $Ht,H/t$ are integers for every $t\in\mathcal T$. Take an absolute constant $\epsilon>0$ small enough in terms of these fixed data. Since all but a fixed number of the positive integers through $\epsilon N$ are covered, using at most $\sqrt{\epsilon}Q+1$ possible squares per summand, we can choose
$$
 \mathcal A\subseteq B\cap[0,\epsilon N],\qquad
 |\mathcal A|=\lfloor\sqrt{\epsilon}Q/2\rfloor.
$$

For every integer $d\in[\epsilon^{3/4}Q,2\epsilon^{3/4}Q]$ partition $\mathcal A$ by residue modulo $4H^2d$. For every $b$ with more than $|\mathcal T|$ smaller elements in its class, select **one** such element $a$ so that
$$
 r=\frac{b-a}{4H^2 d}\notin\{t^2d:t\in\mathcal T\}.
$$
This is possible since $r$ is distinct for distinct $a$ at fixed $b,d$. At most $(|\mathcal T|+1)4H^2d$ choices of $b$ are ineligible, less than $|\mathcal A|/2$ for sufficiently small $\epsilon$ and large $N$. We have thus selected $\gg Q^2$ records $(a,b,d)$, with at most $Q$ per $d$ and $O(Q)$ per $b$.

For each record and $t\in\mathcal T$ put
$$
 i_t=H(r/t+td),\qquad j_t=H(r/t-td).
$$
They are signed nonzero integers by construction, with
$$
 i_t^2-j_t^2=4H^2rd=b-a,\qquad
 n_t:=a+i_t^2=b+j_t^2. \tag{3}
$$
All $n_t$ lie in $[1,N]$: indeed $r\le\epsilon^{1/4}Q/(4H^2)$ and $d\le2\epsilon^{3/4}Q$, so $\epsilon$ can be chosen to make $|i_t|,|j_t|<Q/2$ simultaneously. At each height the two representations using the absolute values of the roots are distinct because $a\ne b$. For any fixed $t$, the ordered pair $(i_t,j_t)$ determines $r,d$.

For $c\in\mathcal A$ set
$$
 J_c=\{i\in\mathbb Z\setminus\{0\}: c+i^2\le N,\ f(c+i^2)\ge2\}.
$$
Both signs are allowed to simplify the linear projections. We have
$$
 i_t\in J_a,\qquad j_t\in J_b,\qquad \sum_{c\in\mathcal A}|J_c|\le4E, \tag{4}
$$
since $2 f(n)\le4(f(n)-1)$ when $f(n)\ge2$. In particular $E>0$. For distinct $b,b'$ the equation $b+j^2=b'+(j')^2$ has at most $2L$ ordered signed solutions, by factoring $(j-j')(j+j')=b'-b$.

## 3. Local projection at the right summand

Discard records at right summands $b$ with
$$
 |J_b|> M:=C_0 E/Q,
$$
where $C_0$ is an absolute constant large enough. This costs $O(Q^2/C_0)$ records by (4) and the $O(Q)$ bound per $b$. There are still $\gg Q^2$ records.

Fix $b$ and $\lambda\in\Lambda$. For $q\in\mathcal R$ use the linear forms
$$
 P_q=\frac{r-\lambda^2 q^2 d}{1+q^2}
     =\frac{\lambda q}{H(1+q^2)}j_{\lambda q}.
$$
Each takes at most $M$ values at this $b$. Put $u=P_{1/2}, v=P_1$. These determine $r,d$ and hence $a$ at the fixed $b$, so the records correspond injectively to pairs $(u,v)$. We have
$$
 u-v=\tfrac3{10}(r+\lambda^2 d)
     =\tfrac{3\lambda}{10H} i_\lambda.
$$
Moreover $u+A v,\ u+B'v,\ u+C v$ are nonzero scalar multiples of $P_{2/3},P_{1/3},P_4$, respectively, for
$$
 A=14/25,\qquad B'=-1/4,\qquad C=-42/25=A(1+1/B').
$$
For instance, writing $s_q=1/(1+q^2)$ gives $P_q=s_q(r+\lambda^2d)-\lambda^2d$; the coefficient of $v$ for a given $q$ is $(s_q-s_{1/2})/(s_1-s_q)$.

Define
$$
 D=c_1 Q^4/M^7
$$
with $c_1>0$ a sufficiently small absolute constant. For this $b,\lambda$ mark as rare those records whose $i_\lambda$ occurs at most $D$ times among the records at $b$. Apply (2) to that subset of pairs: the number of rare records is at most $(M^7 D)^{1/4}=c_1^{1/4}Q$. If $D<1$ the subset is empty. Remove the union of the rare records over all $b,\lambda$, measuring rarity **before** the removal. At least $c_2 Q^2$ records remain, for some absolute $c_2>0$.

## 4. A common small set of values for each projection

Fix $\lambda\in\Lambda$. For each integer $i$, let $m_i$ count those right summands $b$ where $i_\lambda=i$ occurred more than $D$ times before the rare-record removal. Thus
$$
 \sum_i m_i\ll Q^2/D. \tag{5}
$$
For the remaining records let $e(n,i)$ count those with $n_\lambda=n,\ i_\lambda=i$. There are at most $4E$ occupied pairs $(n,i)$ by (4): each one determines $a=n-i^2$. Also
$$
 \sum_n e(n,i)^2\le2\sum_n e(n,i)+2L m_i^2. \tag{6}
$$
In fact, at fixed $n,i,b$ at most two records are possible, as the sign of $j_\lambda$ completes the data. Two records with different right summands $b,b'$ use members of the $m_i$ choices and give signed solutions of $b+j^2=b'+(j')^2$. Each such solution, with $i$ fixed, determines both records. This proves (6).

Put $P=c_3Q^2D/(L E)$ for a small constant $c_3>0$. Call $i$ light if $m_i<P$. By Cauchy–Schwarz over the occupied pairs, (5) and (6), the number of remaining records having light $i_\lambda$ is
$$
 \ll \sqrt{E\left(Q^2+L P Q^2/D\right)}
 \ll Q\sqrt E + \sqrt{c_3}\,Q^2.
$$
If $E\ge c_4 Q^2$ for a sufficiently small fixed $c_4>0$, the theorem is immediate. Otherwise choose $c_4,c_3$ small enough in terms of $c_2$ and the absolute constants that, after removing these light values for all four $\lambda$ simultaneously, $\gg Q^2$ records still remain. For each $\lambda$, (5) implies that the number of different surviving $i_\lambda$ is
$$
 \ll\frac{Q^2}{DP}
 \ll\frac{L E}{D^2}
 \ll\frac{L(E/Q)^{15}}{Q^7}. \tag{7}
$$

## 5. The global projection

There are $\gg Q$ distinct $d$ still present, by the original cap of $Q$ records per $d$. Take one surviving record for each such $d$ and form the pairs
$$
 u=r+47^2 d,\qquad v=r+23^2 d.
$$
Each value of $u-v=(47^2-23^2)d$ occurs once. Since
$$
 47^2+23^2=2\cdot37^2,\qquad
 47^2+2\cdot23^2=3\cdot33^2,
$$
the forms $u,v,u+v,u+2v$ are scalar multiples of $i_{47},i_{23},i_{37},i_{33}$ respectively. Apply (2) again, now with $A=B'=1,\ C=2$ and difference multiplicity one. By (7) we get
$$
 Q^{4/7}\ll \frac{L(E/Q)^{15}}{Q^7}.
$$
Rearranging gives $E\gg Q^{158/105}/L^{1/15}$. Since $\sum f(n)-N$ differs from $E$ by only the fixed number of uncovered integers for large $N$, this proves (1).

In fact the positive-excess bound above needed only $|\mathcal A|\ge\lfloor\sqrt\epsilon Q/2\rfloor$ elements in $[0,\epsilon N]$ for the fixed small $\epsilon$ in §2. Finally $\tau(h)\ll_\gamma h^\gamma$ for every $\gamma>0$: $k+1\le p^{\gamma k}$ holds on all sufficiently large primes, while for each smaller prime the ratio is uniformly bounded in $k$. This gives the stated $T(N)=N^{o(1)}$.

