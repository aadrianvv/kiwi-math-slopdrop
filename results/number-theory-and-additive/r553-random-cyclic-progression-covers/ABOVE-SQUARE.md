# A quantitative covering gap beyond the square-root scale in fixed Latin squares

This manuscript proves a fixed quantitative inefficiency for all fixed Latin squares in the range below, extending the prior sparse range. The prime square-root endpoint itself is prior and is not claimed as new.

## 1. Result and reduction

Fix any constant $c>0$. Let $k\to\infty$ and let the integers $n=n(k)$ satisfy
\[
                c k^2\le n\le \frac{k^{17/8}}{(\log k)^4}.
\tag{1}
\]
All logarithms are natural. Let $L$ be any **fixed** Latin square of order $n$, allowed to vary with $k$. Denote its row, column and symbol sets by $\mathcal I,\mathcal C,\mathcal Y$. For a uniformly chosen $k$-element row set $S$, define
\[
 \kappa_L(S)=\frac{k}{n}\min\{|T|:T\subseteq\mathcal C,\ L(S,T)=\mathcal Y\},
 \qquad
 L(S,T)=\{L(i,x):i\in S,\ x\in T\}.
\]
Efficiency is $1/\kappa_L(S)$.

**Theorem.** With $\epsilon=0.0101$, under (1) we have
\[
                 \Pr\{\kappa_L(S)>1+\epsilon\}\longrightarrow 1.
\tag{2}
\]
The convergence is uniform over the fixed squares and the orders in (1) for each fixed $c$. This is not a simultaneous claim over squares chosen after observing $S$.

In particular, take $L(i,x)=i+x$ modulo $n$. Then with high probability a uniform $k$-subset of the cyclic group has unrestricted covering efficiency below $1/(1+\epsilon)$, including composite orders. The multiplication table $L(i,x)=ix$ gives the same result for $ST=G$ in any finite group. Inversion gives the left-translate version.

**Scope relative to prior work.** For any fixed $8/17<\theta<1/2$ and prime $p$, the choice $k=\lfloor p^\theta\rfloor$ meets (1) with $p/k^2\to\infty$. The result rules out the fixed covering cost $1.0101$ in the normalization $k|T|/p$ in this strictly super-square regime. It does not rule out all fixed costs there, nor resolve the threshold in [Bollobás–Janson–Riordan Question 7.4](https://arxiv.org/pdf/0910.3815#page=21). Their Remark 4.3 credits D. J. Newman's read-degree bound. The [earlier Latin-square comparison in the sparse regime](LATIN.md) covers $n=o(k^2)$ rather than (1).

At the prime square-root endpoint, the [factor 100 case in Green's Problem 39](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=20) was resolved negatively by [Jordan, September 2026](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632). [Burntgogi's independently formalized November 2026 proof](https://github.com/lefttosolve2/open-math-agents/pull/13768) treats the factor $1.01$ by a different method. [The December 2026 all-fixed-constants proof](https://github.com/lefttosolve2/open-math-agents/pull/205595) builds on Jordan and gives probability tending to zero at the same prime endpoint for every fixed cost. The earlier proofs use abelian ingredients, and the proof of the $1.01$ bound also extends to nearly square abelian groups. Neither the prime endpoint nor such a composite-order adaptation is counted here. The present extension is the explicit super-square range and its uniformity over arbitrary fixed Latin squares, including noncommutative group tables.

Put $m=n/k$. We first sample an ordered list of $k$ independent uniform rows, then condition on distinctness. That event has probability bounded away from zero depending on $c$, since $k^2/n\le1/c$ and $k/n=o(1)$. Write $B$ for the first $b=\lfloor 0.60 k\rfloor$ positions, and $R$ for the remaining $r=k-b$, independent of $B$. Repeated values in a list always count with their position multiplicities.

For a list $A$ let $M_A$ be the symbol-by-column matrix summing the permutation matrices of its rows. For $T\subseteq\mathcal C$ write $f_{A,T}=M_A1_T$ and
\[
 \mathcal L(A,T)=\sum_{y\in\mathcal Y}(f_{A,T}(y)-1)_+
                 =|A|\,|T|-|L(A,T)|.
\]
This loss is nondecreasing on adding positions or columns. A cover with $|T|\le(1+\epsilon)m$ has $|T|\ge m$ and loss at most $\epsilon n$ on **every** subrectangle, including those using only $B$ or only $R$.

Here are the two steps.

* Given $B$ distinct and typical, every such $T$ has at least $0.375m$ columns in one of $\exp(o(k))$ containers $D$ determined before $R$ is seen. Each $D$ has size at most
\[
                   m\, k^{1/4}/(\log k)^{5/2}.
\tag{3}
\]
* For any fixed $D$ in (3), except with probability $\exp(-\Omega(k))$ over $R$, every $H\subseteq D$ with $0.375m\le |H|\le 2m$ has $\mathcal L(R,H)\ge 0.0102 n$.

A union bound and conditioning on distinctness will prove (2). The issue in the second step is that even inside a single container there may be far too many subsets for a direct union bound. We first control their second and third factorial moments in expectation, using a six-index matrix estimate. We then concentrate the **minimum loss**, not the moment estimates.

## 2. Matrix sign estimate

We recall the standard iterated noncommutative Khintchine bound; compare [Bandeira, Lucca, Nizić-Nikolac and van Handel, *Matrix Chaos Inequalities and Chaos of Combinatorial Type*, Theorem 2.4](https://web.math.princeton.edu/~rvan/chaosconf241224.pdf#page=5). For fixed $j$, suppose $A_{i_1,\ldots,i_j}$ are deterministic real rectangular matrices whose dimensions and index ranges are bounded by fixed powers of $k$. Let each family $(\varepsilon^{a}_i)_i$ consist of independent fair signs and take the $j$ families independent. Then
\[
 \mathbb E\left\|\sum_{i_1,\ldots,i_j}\prod_{a=1}^j\varepsilon^a_{i_a}\,
                 A_{i_1,\ldots,i_j}\right\|
 \ll_j (\log k)^{j/2}\max_F \|F\|.
\tag{4}
\]
Here $\|\cdot\|$ is Euclidean operator norm; the constants also allow the fixed dimension exponents. A flattening $F$ attaches each of the $j$ label indices either to the matrix row index or to its column index, with the entries unchanged. We bound nonnegative flattenings by the square root of the product of maximum row sum and maximum column sum, by Cauchy–Schwarz.

For completeness, for $j=1$ dilate $A_i$ to the symmetric matrix $H_i$ with zero diagonal blocks and off-diagonal blocks $A_i,A_i^{\mathsf T}$. The sign norm in expectation is at most $\sqrt{\pi/2}$ times the corresponding Gaussian expectation by conditioning independent standard normals on their signs and using Jensen. Put $X=\sum g_i H_i$ for these normals. Gaussian integration by parts gives, for an integer $p\ge1$,
\[
 \mathbb E\operatorname{tr} X^{2p}
  =\sum_i\sum_{a=0}^{2p-2}
     \mathbb E\operatorname{tr} H_i X^a H_i X^{2p-2-a}
  \le (2p-1)\left\|\sum_i H_i^2\right\|\mathbb E\operatorname{tr} X^{2p-2}.
\]
In an eigenbasis of $X$, each mixed trace is at most $\operatorname{tr}H_i^2 X^{2p-2}$ by taking absolute eigenvalues, weighted AM–GM and symmetry of the squared entries of $H_i$ (the $p=1$ case is direct). Iteration and $p=\lceil\log(2N)\rceil$ for dilation dimension $N$ give the one-family bound since $\|\sum H_i^2\|^{1/2}$ is the larger of the two concatenation norms. For multiple independent families, condition on all but one family, bound the maximum of two concatenation norms by the sum, and repeat. All intermediate dimensions are polynomial in $k$.

## 3. A short description from the first sample of rows

Write $J$ for the all-ones matrix and take
\[
            \tau=k^{-1/8}(\log k)^2,\qquad \delta=0.11.
\]
Eventually $0<\tau<1/2$. Except on an event of probability $o(1)$, if $B$ is distinct it has both properties
\[
 \|M_B-bJ/n\|\ll\sqrt{k\log n},
 \qquad
 d(x,x'):=|L(B,\{x\})\cap L(B,\{x'\})|\le(\log k)^2
                         \quad(x\ne x').
\tag{5}
\]
For the first assertion with independent rows, symmetrization by a second sample and random pair exchanges gives an expected norm at most twice the expected signed norm. Apply (4) to the permutation matrices, whose concatenation norms are $\sqrt b$. Changing one sample changes the norm by at most two, so the bounded-differences inequality gives the claimed high probability. For the second assertion conditional on distinctness, for each pair of columns the correspondence between rows with the same symbol defines a permutation without fixed points. Its directed cycles can be partitioned into at most three matchings of arcs with disjoint endpoints (including two-cycles). For any such matching of at most $n$ arcs the probability at least $a$ arcs have both endpoints in $B$ is at most
\[
 \binom na(b/n)^{2a}\le(e b^2/(na))^a .
\]
Taking $a=\lceil(\log k)^2/3\rceil$ and a union bound over the columns proves (5).

Fix any such $B$. Suppose $m\le |T|\le 1.0101m$ and $\mathcal L(B,T)\le0.0101 n$. Discard every column sharing more than $\delta b$ of its symbols on $B$ with other columns of $T$. Since $\sum_{f_{B,T}\ge2} f_{B,T}\le2\mathcal L(B,T)$ and $B$ has distinct rows, the number discarded is at most
\[
 \frac{2\epsilon n}{\delta b}=\left(\frac{0.0202}{0.11\cdot 0.60}+o(1)\right)m<0.307m.
\]
Call the remainder $T'$, of size at least $0.693m$. For $x\in V\subseteq T'$ put $d_x(V)=\sum_{t\in V\setminus\{x\}}d(x,t)$. Every such $x$ has at most $0.11b$ symbols witnessed also on another column of $V$.

### 3.1. One seed for all high columns

Call $x\in T'$ high if $d_x(T')\ge0.62 b$. Sample each column of $T'$ independently with probability $\tau$ into a seed $U_1$. With probability tending to one,
\[
 |U_1|\le1.012\tau m,\qquad
 \sum_{t\in U_1\setminus\{x\}}d(x,t)\ge0.615\tau b
 \quad\text{for every high }x.
\]
The size bound follows from binomial concentration and $|T'|\le1.0101m$. For each high $x$ the sum has mean $\mu=\tau d_x(T')\ge0.62\tau b$ and consists of independent variables between zero and $(\log k)^2$ by (5). Dividing by this upper bound and applying the multiplicative lower-tail bound at ratio $0.615/0.62$ gives failure probability $\exp(-\Omega(\tau b/(\log k)^2))$, enough for a union bound over $n$ columns.

Fix such a seed and set
\[
 D_1=\{x:(M_B^{\mathsf T}M_B1_{U_1})(x)-b^2|U_1|/n\ge0.005\tau b\}.
\]
The baseline is at most $0.60\cdot1.012\tau b=0.6072\tau b$. The diagonal term when $x\in U_1$ is nonnegative, so $D_1$ contains all the high columns. By the row and column sums,
\[
 M_B^{\mathsf T}M_B-b^2J/n=(M_B-bJ/n)^{\mathsf T}(M_B-bJ/n).
\]
Consequently (5) gives $|D_1|\ll m(\log n)^2/\tau$ by applying this operator to $1_{U_1}$ and bounding its squared norm. If the high columns number at least $0.38m$, use $D=D_1$. Otherwise keep $D_1$ and proceed to a second seed.

### 3.2. A second seed for the remaining columns

Let $V$ consist of the low columns of $T'$. Write $u=|V|/m$, so $0.313\le u\le1.0101$ and $d_x(V)\le0.62 b$ on $V$. Independently sample each column of $V$ with probability $\tau$ into a second seed $U_2$. Let $W_1,W_2$ consist of the symbols with exactly one and at least two witnesses respectively in $B\times U_2$. With probability bounded away from zero, simultaneously,
\[
 |U_2|\le1.012\tau m,\qquad
 0.595u\tau n\le |W_1|\le 2\tau n,\qquad |W_2|\le0.19u\tau^2 n .
 \tag{6}
\]
In fact, $|U_2|=(1+o(1))\tau |V|$ with high probability. For $f=f_{B,U_2}$, since the entries in one column are distinct on $B$,
\[
 \mathbb E\sum_y f(y)(f(y)-1)
   =\tau^2\sum_{x\in V}d_x(V)
   \le0.62 b u m\tau^2\le0.372u\tau^2 n.
\]
Hence $\mathbb E|W_2|\le0.186u\tau^2 n$. The upper bound on $|W_2|$ holds with probability at least $1-0.186/0.19>0$. Also $0\le b|U_2|-|W_1|\le \sum_y f(y)(f(y)-1)=o(u\tau n)$ with high probability by Markov's inequality, proving (6).

Fix $x\in V$, conditioning on $x\notin U_2$. At each $y\in L(B,\{x\})$, let $h_y$ be the number of other columns of $V$ witnessing $y$ on $B$. The number sampled has law $\operatorname{Bin}(h_y,\tau)$. Write $p_1(y),p_2(y)$ for the probabilities of exactly one and at least two successes, and $P_i=\sum_y p_i(y)$ over these $b$ symbols. We have
\[
                  p_2(y)\ge \tfrac12(p_1(y)^2-\tau p_1(y)).
\tag{7}
\]
For $h_y\ge2$ the probability of exactly two equals $(h_y-1)\tau p_1(y)/(2(1-\tau))$ and $p_1(y)\le h_y\tau$; smaller values are immediate. At most $0.11b$ sites have $h_y>0$. By (7) and Cauchy–Schwarz, if $P_1\ge0.59u\tau b$, then
\[
 P_2\ge \frac{P_1^2}{0.22 b}-\frac{\tau P_1}{2}
 \ge u\tau^2 b\left(\frac{0.59^2u}{0.22}-0.295\right)>0.20u\tau^2 b.
 \tag{8}
\]
Indeed the quadratic is increasing beyond $0.055\tau b$, and the parenthesis is at least $0.200251\ldots$ at $u=0.313$.

For $i=1,2$ the actual count $|L(B,\{x\})\cap W_i|$ differs from $P_i$ by at most $0.0005\tau^2 b$ with conditional probability $1-o(k^{-4})$. Changing the decision on another column $t$ affects the count by at most $d(x,t)$, and the sum of squared sensitivities is at most $0.62 b(\log k)^2$ by (5). The bounded-differences inequality applies since $\tau^4 b/(\log k)^2\gg\log k$. A union bound gives this simultaneously for all unsampled $x\in V$ with probability tending to one; we can therefore choose a seed satisfying this and (6).

Take $D_2$ to be all columns satisfying at least one test
\[
 \left|(M_B^{\mathsf T}1_{W_i})(x)-b|W_i|/n\right|\ge0.001\tau^i b,
 \qquad i=1,2 .
\]
If $P_1<0.59u\tau b$, the gap to the first baseline after allowing for error is at least $(0.005u-0.0005\tau)\tau b>0.001\tau b$. Otherwise (8) gives a second gap of at least $(0.01u-0.0005)\tau^2 b>0.001\tau^2 b$. Thus $V\setminus U_2\subseteq D_2$. By (5), the size of the set from test $i$ is $O(k\log n\cdot |W_i|/(\tau^{2i}b^2))=O(m\log n/\tau^i)$. Consequently $|D_2|\ll m\log n/\tau^2$.

### 3.3. Counting the unions

In the two-seed case take $D=D_1\cup D_2$. It contains at least $|T'|-|U_2|\ge(0.693-1.012\tau)m$ columns of $T$, since $D_1$ contains every high column. In both cases $|T\cap D|\ge0.375m$ eventually. By the size bounds just obtained,
\[
 |D|\ll m\left(\frac{(\log n)^2}{\tau}+\frac{\log n}{\tau^2}\right)
 =o\left(m\, k^{1/4}/(\log k)^{5/2}\right).
\]
Keep all containers satisfying (3) obtained from the first rule alone or its union with the second rule, allowing every ordered pair of seeds of sizes at most $1.012\tau m$ in the entire column set. This family depends only on $B$; the preceding probabilistic choices of seeds were for existence for each $T$, not for the enumeration. Its log-count is at most
\[
 \log 2+2\log\sum_{j\le1.012\tau m}\binom nj
 \ll 1+\tau m\log n=O(k/\log k)=o(k)
\]
by (1). There is no dependence on $R$, even if the original translating set $T$ was chosen after seeing all the rows.

## 4. Moments uniformly inside a fixed container

Fix $D$ satisfying (3), independently of $R$. Denote the falling factorial by $(a)_j=a(a-1)\cdots(a-j+1)$. We will prove for $j=2,3$
\[
 \mathbb E_R\sup_{\substack{H\subseteq D\\ t=|H|\le2m}}
 \left|\sum_y(f_{R,H}(y))_j-\frac{(r)_j\,t^j}{n^{j-1}}\right|=o(n)
\tag{9}
\]
uniformly in $D$.

### 4.1. Independent lists and signs

Assign each of the $r$ positions independently to one of $j$ colors with equal probabilities. Given $R$ and $H$, the expected product of the $j$ color counts at a symbol is its $j$th falling factorial count divided by $j^j$, because each contributing ordered tuple must use distinct positions. Likewise the expected product of the list sizes is $(r)_j/j^j$. By the triangle inequality it suffices to bound in expected supremum the difference of the sum of products of color counts and $n\prod_i (r_i t/n)$, for every fixed assignment of positions, where $r_i$ are the color sizes.

The lists are now independent. Expand each count as its mean $r_i t/n\le2$ plus its centered count. Linear terms vanish upon summation over symbols. Thus it suffices to bound by $o(n)$ the expected supremum of the absolute sum of products of two or three centered counts from independent lists, each of length at most $k$.

By symmetrization it suffices to do this for signed, uncentered counts
\[
 g_i(y,H)=\sum_u\varepsilon_{iu}\mathbf1\{y\in L(s_{iu},H)\},
\tag{10}
\]
where $s_{iu}$ are independent uniform row samples and the signs are independent of everything else. Indeed replace each centered count by its difference from an independent copy inside conditional expectation, using independence across lists. Move supremum and absolute value outside this conditional expectation as an upper bound. Independently swapping each sampled row with its copy introduces one sign per position. Expanding the two or three differences and using the triangle inequality costs at most eight times the signed bound.

Set
\[
           \Lambda=\frac{k^{1/4}}{(\log k)^2},\qquad
           P_0=(\log k)^4.
\]
With probability $1-o(k^{-20})$ the row arrays satisfy both of the following facts. Here all counts are counts of **positions**, even for repeated rows.

* For every list, at most $\Lambda$ positions $u$ have $y\in L(s_{iu},D)$ for any fixed symbol $y$. Also, for every column $a$ and arbitrary row $z$, at most $\Lambda$ positions have $L(s_{iu},a)\in L(z,D)$.
* Between any two different lists, for every pair of columns $a,c$, at most $P_0$ ordered pairs of positions $u,w$ have $L(s_{iu},a)=L(s_{i'w},c)$, even if $a=c$.

For the first fact, each test has exactly $|D|$ acceptable rows by the Latin axioms. The mean is at most $k|D|/n\le\Lambda/\sqrt{\log k}$; use a binomial upper tail and a union bound over $O(n^2)$ tests. For the second, with probability $1-o(k^{-30})$ the maximum row multiplicity in each list is at most $(\log k)^2$, by the same tail bound. Conditional on the first list, given $a,c$ the second list has at most $k$ acceptable row values for a hit with any first position. Its expected number of hits is at most $k^2/n=O_c(1)$. With the claimed high probability the hit count is at most $(\log k)^2$ for every such test. Multiplying by the first list's maximum multiplicity proves the fact.

Below, condition on row arrays satisfying these facts. The other arrays contribute $o(n)$ to the first moments of the suprema by the trivial bound $nk^3$ on the signed sums.

### 4.2. Two signed counts

Use labels $u,v,w$ for positions in lists one, two and three. For brevity write $L_1(u,a)=L(s_{1u},a)$ and similarly for the other lists. For $a,b\in D$ define
\[
 C_{ab}=\sum_{u,v}\varepsilon_{1u}\varepsilon_{2v}
             \mathbf1\{L_1(u,a)=L_2(v,b)\}.
\]
For a flattening of its coefficient array, fixing $a$ leaves at most $k\Lambda$ choices of $u,v,b$: choose $u$, then $v$ by the first row-array fact, and $b$ is forced. If $u$ is fixed there are at most $\Lambda$ choices. If $v$ is fixed, there are again at most $\Lambda$ choices by the test $L_1(u,a)\in L(s_{2v},D)$. The same holds with the roles interchanged on the column side. Thus every flattening norm is at most $\sqrt k\,\Lambda$. For $x=1_H$ as a vector indexed by $D$, $\|x\|_2^2=t$, and (4) gives
\[
 \mathbb E_\varepsilon\sup_H\left|\sum_y g_1(y,H)g_2(y,H)\right|
       =\mathbb E_\varepsilon\sup_H|x^{\mathsf T} C x|
       \ll m\sqrt k\,\Lambda\log k=o(n).
\tag{11}
\]

### 4.3. Three signed counts

For $a,b,c'\in D$ define
\[
 T_{abc'}=\sum_{u,v,w}\varepsilon_{1u}\varepsilon_{2v}\varepsilon_{3w}\,
          \mathbf1\{L_1(u,a)=L_2(v,b)=L_3(w,c')\}.
\]
The prime on $c'$ is only to distinguish this column from the constant in (1). Let
\[
 G(H)=\sum_y g_1(y,H)g_2(y,H)g_3(y,H)
     =\sum_{a,b,c'\in H} T_{abc'}.
\]
Cauchy–Schwarz first in $c'$ and then enlarging its sum of squares to $D$ gives
\[
 |G(H)|^2\le t\sum_{c'\in D}\left(\sum_{a,b\in H}T_{abc'}\right)^2
              =t (x\otimes x)^{\mathsf T} K(x\otimes x),
\quad
 K_{(a,\tilde a),(b,\tilde b)}
          =\sum_{c'\in D}T_{abc'}T_{\tilde a\tilde b c'}.
\tag{12}
\]
Expand into two label triples $(u,v,w),(\tilde u,\tilde v,\tilde w)$.

**Coincident labels.** Terms with $u=\tilde u$ or $v=\tilde v$ or $w=\tilde w$ have absolute total contribution to the contraction in (12), **before** its leading $t$, at most
\[
                              3 k t \Lambda^4.
\tag{13}
\]
In the first triple the number of choices of $a,b\in H,c'\in D,u,v,w$ with equal symbol is at most $kt\Lambda^2$: choose $a,u$ first, then at most $\Lambda$ choices each of $v,w$, with $b,c'$ forced. This uses $a\in H$, not just $a\in D$. For the second triple the column $c'$ is already fixed. If $\tilde w=w$, the symbol is known and there are at most $\Lambda^2$ choices for the two remaining labels with their columns. If $\tilde u=u$, choose $\tilde w$ subject to $L_3(\tilde w,c')\in L(s_{1u},D)$, giving at most $\Lambda$ choices. Its symbol determines $\tilde a$ and allows at most $\Lambda$ choices of $\tilde v$ with $\tilde b$ forced. The case $\tilde v=v$ is identical with the list roles exchanged. These are bounds on absolute counts, so multiple coincidences cause no problem. Only the Latin row and column properties were used.

**The remaining matrix.** Write $K_*$ for the sum of terms having all three corresponding labels different. Independently split the positions of each list into two random parts by fair coins; retain only terms whose first and second triples use the first and second parts, respectively. Each term of $K_*$ survives with probability $4^{-3}$, and no other term survives. For fixed signs, $K_*$ is thus $4^3$ times the mean of the retained matrix. For any fixed split the six sign groups in that matrix are independent. We can apply (4) with six indices, using the following bounds on its deterministic nonnegative coefficient flattenings.

In a flattened row $a,\tilde a$ are fixed. With no further labels fixed, the first triple has at most $k\Lambda^2$ choices of $u,v,w,b,c'$, just as in (13). If **any one** of $u,v,w$ is fixed, this bound improves to $\Lambda^2$. For instance, if $v$ is fixed we first require $L_1(u,a)\in L(s_{2v},D)$, determining $b$ once $u$ is chosen, then choose $w$ and the forced $c'$. If $u$ is fixed the symbol is already known. The third case is symmetric.

Now $c'$ is known, and the second triple has at most $P_0\Lambda$ choices: its labels $\tilde u,\tilde w$ must give equal symbols on the fixed columns $\tilde a,c'$ of two different lists, then $\tilde v$ has at most $\Lambda$ choices and $\tilde b$ is forced. If a row-fixed label belongs to the second triple instead, process that triple first. In summary, row sums are at most $k\Lambda^3P_0$, improved to $\Lambda^3P_0$ if any label is assigned to the row side. When **all six** labels are assigned to that side, the bound is one since $a,\tilde a$ determine both symbols and hence all remaining columns. The column sum bounds are identical with lists one and two interchanged.

Thus the two all-on-one-side flattenings have norm at most $\sqrt{k\Lambda^3P_0}$, and every mixed flattening has norm at most $\Lambda^3P_0$. Applying (4) and averaging the split yields
\[
 \mathbb E_\varepsilon\|K_*\|\ll
 (\log k)^3\left(\sqrt{k\Lambda^3P_0}+\Lambda^3P_0\right)
 \ll k^{7/8}(\log k)^2 .
\tag{14}
\]
Since $\|x\otimes x\|_2=t$, (12)–(14) imply
\[
 \mathbb E_\varepsilon\sup_H |G(H)|^2
 \ll k m^2\Lambda^4 + m^3 k^{7/8}(\log k)^2=o(n^2).
\]
After division by $n^2$ the terms are $O((\log k)^{-8})$ and $O((\log k)^{-2})$ by (1). Taking square roots and combining with (11) and §4.1 proves (9).

## 5. Uniform loss and conclusion

For eligible $H\subseteq D$ with $t=|H|\in[0.375m,2m]$, put $a=rt/n$, $f=f_{R,H}$ and $N_j=\sum_y (f(y))_j$. Since $r\ge0.40k$, we have $0.15\le a\le2$. By (9), Markov's inequality and $(r)_j/r^j=1+O(1/k)$, with probability tending to one,
\[
 N_2/n=a^2+o(1),\qquad N_3/n=a^3+o(1)
\]
simultaneously over all eligible $H$, with errors uniform in the fixed container $D$. Cauchy–Schwarz yields
\[
 N_2^2=\left(\sum_{f\ge2} f(f-1)\right)^2
 \le\mathcal L(R,H)\sum_{f\ge2} f^2(f-1)
 =\mathcal L(R,H)(N_3+2N_2).
\]
As the limiting denominator after normalization is bounded away from zero on this interval, simultaneously
\[
 \frac{\mathcal L(R,H)}n\ge \frac{a^2}{2+a}-o(1)
 \ge\frac{0.15^2}{2.15}-o(1)=0.010465116\ldots-o(1).
\]

If eligible $H$ exist, their minimum loss $Z_D$ is thus at least $0.0104n$ with probability tending to one. Since $Z_D$ is nonnegative, $\mathbb E Z_D\ge0.0103n$ eventually, uniformly in $D$. Replacing one sampled row changes the covered size for any such $H$ by at most $t\le2m$, and thus changes $Z_D$ by at most $2m$. Bounded differences give
\[
 \Pr(Z_D<0.0102n)\le
 \exp\!\left(-\frac{2(0.0001n)^2}{4rm^2}\right)
 \le \exp(-5\cdot10^{-9}k).
\]
If no eligible $H$ exists the conclusion is vacuous.

Condition on a distinct $B$ satisfying (5). The family in §3 has log-count $o(k)$ and $R$ is still independent. A union bound shows that with probability $1-o(1)$ every container has loss at least $0.0102n$ on every eligible $H$. A cover by $|T|\le1.0101m$ columns would have loss at most $0.0101n$ on $B\times T$ and every subrectangle. By §3 it has $H=T\cap D$ of eligible size for some container, contradicting the loss on $R\times H$. Since failure of (5) with distinct $B$ has probability $o(1)$, the probability of such a cover together with distinctness of all sampled rows is $o(1)$. Conditioning on that distinctness proves (2). $\square$
