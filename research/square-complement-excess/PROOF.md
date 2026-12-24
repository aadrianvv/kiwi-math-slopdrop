# A power gain in the representation excess of square complements

Research draft. The positive gain below is not optimized.

Let $B$ be an additive complement of the positive squares: all sufficiently large integers are sums of an element of $B\subset\mathbb Z_{\ge0}$ and a positive square. Put
$$
 f(n)=\#\{(b,i)\in B\times\mathbb Z_{\ge1}:n=b+i^2\}.
$$

**Theorem.** For all sufficiently large $N$,
$$
 \sum_{n\le N}f(n)-N\gg N^{3/4+1/2000000}. \tag{1}
$$
This also holds if the complementary property and the representation count use nonnegative squares throughout.

[Ding, Krause, Sándor, Sun and Zhang, *Cross representations of additive complements of $r$-th powers*, arXiv:2512.15407v6, Theorem 2 and Corollary 2, pp. 3–4](https://arxiv.org/pdf/2512.15407v6#page=3) gave $N^{3/4}/\sqrt{\max_{h\le N}\tau(h)}$, hence $N^{3/4-o(1)}$. Our argument, like theirs, uses square-difference incidences and the divisor bound. The extra ingredients are simultaneous factorizations of a difference of squares and a restriction on how the resulting additive structure can be distributed among many summands. This concerns the **excess**, not the exact optimal counting constant in [Erdős #33](https://www.erdosproblems.com/33).

## 1. An edge-retaining form of additive structure

We record the polynomial Balog–Szemerédi–Gowers argument used here, including its proof. For sets $D,E$ in the rationals, $D\pm E$ denotes a sum or difference set, $kD$ a repeated sumset, and $c\cdot D$ scalar dilation.

**Lemma.** Let $X,Y,C$ each have at most $M$ elements, and let $G\subseteq X\times Y$ consist of at least $\rho M^2$ edges, $0<\rho\le1$, with $u+v\in C$ on every edge $(u,v)$. One can retain at least $\rho^2M^2/32$ original edges and find a set $V$ such that
$$
 |V|,\ |V-V|\ll M\rho^{-832},\qquad
 \frac25(u+v),\ \frac23(v-u)\in V
$$
on every retained edge.

First delete the left vertices of degree below $\rho M/2$, retaining at least $\rho M^2/2$ edges. At least $\rho M/4$ right vertices have degree at least $\rho M/4$ in this graph. Call an ordered pair of surviving left vertices bad if it has fewer than $\rho^4M/4096$ common neighbors. The sum, over right vertices, of the number of bad pairs in their neighborhoods is at most $\rho^4M^3/4096$. Hence one right vertex of degree at least $\rho M/4$ has a neighborhood $X_0$ with at most $\rho^3 M^2/1024\le \rho |X_0|^2/64$ bad ordered pairs.

Remove from $X_0$ those vertices having more than $\rho |X_0|/8$ bad partners within $X_0$. The remaining $X'$ has size at least $7|X_0|/8$. Keep those $v\in Y$ with at least $\rho|X'|/4$ neighbors in $X'$, forming $Y'$. The edges in $X'\times Y'$ number at least $\rho M|X'|/4\ge\rho^2 M^2/32$. For any $u\in X',v\in Y'$, adjacent or not, there are at least $\rho |X_0|/16\ge\rho^2 M/64$ neighbors $u'$ of $v$ forming a nonbad pair with $u$. Each gives at least $\rho^4 M/4096$ three-edge walks $u,v',u',v$. For one chosen representation of every sum in $X'+Y'$, the triples
$$
 (u+v',u'+v',u'+v)\in C^3
$$
are all distinct across these walks: the alternating sum recovers $u+v$, hence the chosen endpoints, and then the intermediate vertices. Thus
$$
 |X'+Y'|\le 2^{18}\rho^{-6} M.
$$

We include the short sumset estimates for precision. The triangle inequality $|A-B||D|\le |A-D||D-B|$ follows by choosing a representation of each difference and sending it together with $d\in D$ to the two consecutive differences through $d$. In particular $|X'-X'|\le |X'+Y'|^2/|Y'|$. Since $|X'|,|Y'|\ge\rho^2 M/32$, for $D=X'\cup(-Y')\cup\{0\}$ we have
$$
 |X'-D|\le |X'-X'|+|X'+Y'|+|X'|\ll \rho^{-16}|X'|.
$$
Write $L$ for this ratio $|X'-D|/|X'|$. Choose nonempty $P\subseteq X'$ minimizing $\lambda=|P-D|/|P|\le L$. Then $|P-D+F|\le\lambda|P+F|$ for finite $F$: add the translates indexed by $F$ one at a time. If $P_0\subseteq P$ consists of points already covered after translation by the new index, then the new contribution on the left is at most $|P-D|-|P_0-D|\le\lambda(|P|-|P_0|)$. Iterating gives $|P-26D|\le L^{26}|P|$, whence $|26D-26D|\le L^{52}|P|$ by the triangle inequality. This is the elementary minimum-growth proof of the required Plünnecke bound.

On the retained edges, $6(u+v)\in 6D-6D$ and $10(v-u)\in-20D$, so take $V=(1/15)\cdot(6D-20D)$. Since $0\in D$, both $V$ and $V-V$ have size at most $|26D-26D|\ll M\rho^{-832}$. This proves the lemma.

## 2. Many different root differences

Use
$$
 Q=\sqrt N,\qquad K=Q^{1/2},\qquad \Delta=Q^{1/1000000}.
$$
Suppose for contradiction that
$$
 E:=\sum_{n\le N}(f(n)-1)_+\le QK\Delta. \tag{2}
$$
Here and below $N$ is sufficiently large, and $n$ ranges over positive integers. Since all but a fixed number of integers through $2^{-48}N$ must be covered, using at most $2^{-24}Q+1$ squares each, we can choose
$$
 A\subseteq B\cap[0,2^{-48}N],\qquad |A|=\lfloor2^{-25}Q\rfloor.
$$
For $a\in A$ let
$$
 J_a=\{i\in\mathbb Z\setminus\{0\}: a+i^2\le N,\ f(a+i^2)\ge2\}.
$$
Using both signs merely doubles the number of positive-root incidences. Thus
$$
 \sum_{a\in A}|J_a|\le4E.
$$
For any two distinct summands $a,b$, the number of solutions of $a+i^2=b+j^2$ with signed integer roots is at most $2\tau(|b-a|)\le\Delta$ for large $N$, by factoring $(i-j)(i+j)$. The last bound is elementary: for fixed $\gamma>0$, $e+1\le p^{\gamma e}$ for all sufficiently large primes, while for each smaller prime the ratio is bounded uniformly in $e$. Hence $\tau(h)\ll_\gamma h^\gamma$; take $\gamma<1/2000000$.

For every even integer $d\in[2^{-36}Q,2^{-35}Q]$ take pairs $a<b$ from $A$ congruent modulo $32d$. By Cauchy–Schwarz their number is at least
$$
 \frac{|A|}{2}\left(\frac{|A|}{32d}-1\right).
$$
Here $|A|/(32d)\ge 30$ for large $N$. Put $r=(b-a)/(32d)$ and exclude $r=d/2,d/8,2d$, at cost at most $3|A|$ pairs. From the remainder keep exactly $|A|$ pairs for this $d$. With each keep the signed roots
$$
 i=4(r+d/2),\qquad j=4(r-d/2).
$$
They satisfy $i-j=4d$ and $i^2-j^2=b-a$. Both are nonzero multiples of four, with $|i|,|j|<Q/1000$ because $r\le 2^{-17}Q$. For both signs we have further integral roots
$$
 i_\pm=(5i\pm3j)/4,\qquad j_\pm=(5j\pm3i)/4,\qquad
 i_\pm^2-j_\pm^2=b-a. \tag{3}
$$
The excluded ratios ensure $j,j_\pm\ne0$, and $i>|j|$ ensures $i_\pm\ne0$. All these squares plus their respective summands are below $N$. At each of the three heights the two representations are genuinely distinct because $a\ne b$. Consequently $i,i_-,i_+\in J_a$ and $j,j_-,j_+\in J_b$.

Call each selected record $(a,b,i,j)$ an edge. There are $\gg Q^2$ edges, and **at most $Q$ per value of $i-j$**. An edge determines its $d$, so none were duplicated. Discard edges with either endpoint $a$ or $b$ having $|J|>M:=K\Delta^3$. At most $4Q\Delta^{-2}$ vertices are so discarded by (2). Since each vertex is incident to at most $Q\Delta$ edges by the divisor bound, this costs $O(Q^2/\Delta)$.

## 3. Local structure at both summands

We now keep a subcollection $\mathcal E$ of at least $Q^2\Delta^{-37}$ original edges and assign sets $V_a$ to left summands and $W_b$ to right summands, with
$$
 i,j\in V_a\cap W_b\quad ((a,b,i,j)\in\mathcal E),\qquad
 |V_a|,\ |V_a-V_a|,\ |W_b|,\ |W_b-W_b|\le K\Delta^{13316}. \tag{4}
$$
Missing sets can be taken empty. The two passes are as follows.

* First drop left summands with fewer than $Q\Delta^{-1}$ edges, losing at most $Q^2\Delta^{-1}$. On each remaining left summand $a$, form the graph of $(u,v)=(i_-,i_+)$ with $X=Y=J_a$ and $C=(5/2)\cdot J_a$. The identities $i=2(u+v)/5$, $j=2(v-u)/3$ show the sum condition and injectivity: the roots also determine $b=a+i^2-j^2$. The graph has at least $M^2\Delta^{-7}$ edges. Apply the lemma with $\rho=e/M^2$ for the current number $e$ of edges, keeping the original edges corresponding to its retained graph and taking its $V$ as $V_a$. The retained proportion is at least $\Delta^{-7}/32$: the lemma can be applied with the actual density $e/M^2\ge\Delta^{-7}$, giving at least $e(e/M^2)/32$ of the $e$ edges. In particular at least $Q^2\Delta^{-9}$ edges survive globally for large $N$.
* Next drop right summands with fewer than $Q\Delta^{-10}$ surviving edges, losing at most $Q^2\Delta^{-10}$. For each other $b$, use $(u,v)=(j_-,j_+)$, $X=Y=J_b$ and $C=(5/2)\cdot J_b$. Here $j=2(u+v)/5$, $i=2(v-u)/3$, again with injectivity. The density relative to $M^2$ is at least $\Delta^{-16}$. The lemma retains at least the fraction $\Delta^{-16}/32$ when used with the actual density, certainly leaving at least $Q^2\Delta^{-37}$ edges. Put $W_b=V$ from this pass.

The bounds in (4) follow from $M\Delta^{16\cdot832}=K\Delta^{13315}$, absorbing the absolute constant. No original left membership is lost on retained edges.

## 4. Concentrating the roots on few carriers

For a signed root $j$ put $m_j=\#\{a:j\in V_a\}$ and call it light if $m_j<Q\Delta^{-14000}$. Let $e(n,j)$ count edges of $\mathcal E$ with the indicated $j$ and height $n=a+i^2=b+j^2$. The number of occupied $(n,j)$ is at most $\sum_b|J_b|\le4QK\Delta$ since $b$ is determined. Also
$$
 \sum_n e(n,j)^2\le 2\sum_n e(n,j)+\Delta m_j^2. \tag{5}
$$
Indeed, pairs arising from the same $a$ have at most two choices of $i$ once $n,a$ are fixed. Two distinct $a,a'$ must both carry $j$ by (4), and have at most $\Delta$ common signed square incidences, each of which determines $n$ and $b$.

From (4), $\sum_j m_j\le QK\Delta^{13316}$. Therefore
$$
 \sum_{j\ {\rm light},\,n} e(n,j)^2
 \ll Q^2+Q^2K\Delta^{-683}.
$$
Here $|\mathcal E|\ll Q^2$ by the original selection. Cauchy–Schwarz with the occupied-pair bound shows that the number of edges at light $j$ is
$$
 \ll Q^{7/4}\Delta^{1/2}+Q^2\Delta^{-341}
 =o(Q^2\Delta^{-37}).
$$
Exactly the same argument for $i$ counts memberships in the $W_b$ and uses the occupied $(n,i)$ bound. Thus at least $\tfrac12 Q^2\Delta^{-37}$ edges remain after both deletions.

Sample $\lceil\Delta^{14001}\rceil$ left sets uniformly with replacement from the list indexed by $A$, including any empty ones. Each remaining $j$ is missed with probability at most $\exp(-\Delta)$ since $|A|\le Q$. There are at most $2Q$ possible signed roots, so some such sample covers all remaining $j$. Likewise the same number of right sets suffice to cover all remaining $i$. Assign each surviving edge to one pair of covering sets. For some fixed pair $P,R$, with $i\in P,\ j\in R$, we obtain at least
$$
 Q^2\Delta^{-28040} \tag{6}
$$
edges for all large $N$.

## 5. Contradiction from the root differences

Some one left summand $a$ has at least $Q\Delta^{-28040}$ of the edges in (6). At a fixed $a$, the ordered pair $(i,j)$ determines the edge, so
$$
 |P\cap V_a|\ |R\cap V_a|\ge Q\Delta^{-28040}.
$$
Two applications of the triangle inequality for finite sets, through $P\cap V_a$ and $R\cap V_a$, give
$$
 |P-R|\le
 \frac{|P-P|\,|V_a-V_a|\,|R-R|}{|P\cap V_a|\,|R\cap V_a|}
 \le K\Delta^{67988}.
$$
In the last exponent we used $3\cdot13316+28040=67988$. This bounds the number of possible differences for **all** the edges in (6), not only those at the chosen $a$. Since we originally kept at most $Q$ edges per difference, (6) implies
$$
 Q^2\Delta^{-28040}\le QK\Delta^{67988}.
$$
This is impossible for $\Delta=Q^{1/1000000}$, $K=Q^{1/2}$ and large $N$. Thus (2) fails. The difference between $\sum_{n\le N} f(n)-N$ and the positive excess is bounded by the fixed number of uncovered integers, proving (1).

