# Regular variation and finite pressure estimates for harmonic LCM avoidance

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

**Problem.** For $k\ge3$, let $f_k(N)$ be the largest harmonic sum $\sum_{n\in A}1/n$ of a subset of $[1,N]\cap\mathbb Z$ containing no $k$ distinct members with all pairwise least common multiples equal. This is [Erdős Problem 856](https://www.erdosproblems.com/856), posed in [P. Erdős, *Some Extremal Problems in Combinatorial Number Theory* (1970), p. 127](https://users.renyi.hu/~p_erdos/1970-21.pdf#page=5). It is the full equal-LCM question, not just equation (20) concerning prime multipliers on the same page.

**Prior work and scope.** See [Q. Tang and S. Zhang](https://arxiv.org/abs/2512.20055), [Chojecki's weighted-pressure note](https://aixiv.online/abs/2609.00405), and [Y. Luo, R. Yang and K. Zhu, Theorem 1.1](https://arxiv.org/abs/2609.07268). In particular, the logarithmic exponent and the finite-block characterization below are prior results. We give an independent route to that exponent as part of the proof. Our conclusions concern multiplicative ratios, a relative-error finite model, and upper bounds on the remaining factor. They do not evaluate the capacity numerically or claim a closed leading constant.

An admissible set family has no $k$ distinct sets with all pairwise unions equal (a $k$-cosunflower). Write
$$
C_k(n;z)=\max_{\mathcal F\subseteq 2^{[n]}\ {\rm admissible}}\sum_{E\in\mathcal F}z^{|E|},\qquad
M_k(n,r)=\max_{\mathcal F\subseteq\binom{[n]}r\ {\rm admissible}}|\mathcal F|.
$$
Put
$$
L=\log\log N,\qquad
\gamma_k=\sup_{1\le r\le n}\frac{r}{en} M_k(n,r)^{1/r}.
$$

**Theorem.** For each fixed $k\ge3$ and fixed $u>0$,
$$
\boxed{\displaystyle\lim_{N\to\infty}\frac{f_k(N^u)}{f_k(N)}=u^{\gamma_k}.} \tag{1}
$$
In particular $f_k(N)=(\log N)^{\gamma_k}\ell_k(\log N)$ with $\ell_k$ slowly varying. The earlier conclusion $\log f_k(N)\sim\gamma_k L$ would not by itself imply (1).

Uniformly in $k\ge3$, with $m=\lceil L^2\rceil$,
$$
f_k(N)\asymp C_k(m;L/m)\ll(\log N)^{\gamma_k}\sqrt L. \tag{2}
$$
A sharper estimate for triples is
$$
f_3(N)\le(\log N)^{\gamma_3}\exp\left(O\left(\frac{\log L}{\log\log L}\right)\right). \tag{3}
$$
We also give an explicit weighted finite model $Q_k(L)$, defined in §4 using $O(L^3)$ coordinates and no primes greater than $L$, for which, uniformly in $k\ge3$,
$$
\boxed{\displaystyle f_k(N)=(1+O(1/L))Q_k(L).} \tag{4}
$$
Thus the factor in (1) can be retained to relative error without extrapolating the exponential rate of uniform set families. This is a finite extremal formula, not a polynomial-time algorithm.

## 1. Weighted families and transport

For $t>0$ let $P_k(t)$ be the supremum of
$$
\sum_{E\in\mathcal F}w_E,\qquad w_E=\prod_{i\in E}w_i,
$$
over finite admissible families and nonnegative vertex weights of sum $t$. Write $P=P_k$ and $\gamma=\gamma_k$ when $k$ is fixed. Certainly $1\le P(t)\le e^t$.

We record two elementary operations, including their versions with auxiliary coordinates. A configuration $(d,E)$ may carry a mark $d$ from a fixed partially ordered set with a join $\vee$ (in our application a small-prime integer with join LCM). Its weight is $b_d w_E$, $b_d\ge0$. Admissibility forbids $k$ distinct configurations with all pairwise joins $(d_i\vee d_j,E_i\cup E_j)$ equal.

* **Links.** For a fixed label set $J$, retain configurations containing $J$ and delete $J$ from each. The new family is admissible: reattaching $J$ preserves every forbidden equality, with distinctness. It also satisfies any upper cost constraint with nonnegative additive label costs that the old family satisfied. If the maximum weight for the original problem is $F$, the configurations containing $J$ therefore have total weight at most $w_J F$.
* **Cloning.** Give each target vertex $y$ a source label $x$ or leave it unused. Lift each selected $(d,E)$ by choosing precisely one target vertex per label of $E$. This preserves admissibility when $k\ge3$. Indeed every vertex of a common union of $k$ sets occurs in at least $k-1$ of them. Two different vertices with the same label would have to occur together in some set since $2(k-1)>k$. Thus on a putative forbidden union the labeling is injective, giving a forbidden tuple downstairs, including its distinctness. This is valid for different set sizes and for repeated marks.

For a quantitative lifting, let target weights be $v_y>0$, and choose nonnegative transports $a_{xy}$ with $\sum_x a_{xy}\le v_y$. Label $y$ independently by $x$ with probability $a_{xy}/v_y$, leaving any remainder unused. In the expected lifted weight a source term $b_d w_E$ becomes
$$
b_d\sum_{\psi:E\hookrightarrow\{y\}}\prod_{x\in E}a_{x,\psi(x)}.
$$
Suppose $\sum_y a_{xy}=\rho_x w_x$ on the retained source labels. Without injectivity this is $b_dw_E\prod_{x\in E}\rho_x$. If all retained sets have size at most $R$ and $B=\max(1,\max_x\rho_x)$, the total loss from collisions is at most
$$
\frac12 B^R F\sum_y v_y^2. \tag{5}
$$
Indeed, charge a collision to two distinct source labels $x,x'$ sent to $y$. For fixed $x,x'$ the sum over the remaining factors is at most $B^R F$ by the link bound. Sum $a_{xy}a_{x'y}$ over unordered pairs and $y$. If $\rho_x=1$ throughout, no degree restriction is needed in (5).

Splitting labels into arbitrarily many clones with the same total weight preserves the weighted sum exactly. Splitting at a boundary if necessary, one may therefore separate a weight $t+h$ into groups of masses $t,h$. Fixing the chosen portion of a set in the second group gives an admissible family in the first. Consequently
$$
P(t)\le P(t+h)\le e^h P(t)\quad(h\ge0).
$$
Also
$$
(1-t^2/(2m))P(t)\le C_k(m;t/m)\le P(t), \tag{6}
$$
by (5) with $m$ target vertices, $a_{xy}=w_x/m$, $v_y=t/m$, $\rho_x=1$.

## 2. Bounded-factor comparison and exponent

We use
$$
\sum_{p\le x}\frac{\log p}{p}=\log x+O(1),\qquad
\sum_{p\le x}\frac1p=\log\log x+B_1+O(1/\log x), \tag{7}
$$
where $B_1$ is the prime Mertens constant. The first follows by expanding $\log(\lfloor x\rfloor!)$ into prime powers, using $\sum_{p\le x}\log p=O(x)$ for the floor errors and $\sum_p(\log p)/(p(p-1))<\infty$ for higher powers. Partial summation gives the second.

Encode $n\le N$ by the set of exact positive prime powers $p^{v_p(n)}$ for $p\mid n$, one vertex per prime present. Equal pairwise unions of these sets imply equal pairwise LCMs by taking the LCM of the union. Thus an admissible arithmetic family gives an admissible set family. We use only this implication; the converse for this encoding is not required. The weights $1/p^a$ of the available vertices have sum at most $\sum_{p\le N}1/(p-1)=L+O(1)$, so $f_k(N)\ll P(L)$.

For the converse, use as targets all primes $p\le N^{1/10}$ with weights $1/p$, of total mass $t=L+O(1)$. Choose source weights summing to $t$ and transport $a_{xp}=w_x/(pt)$. Lifts are squarefree products, for which unions encode LCMs in both directions. The expected collision loss is at most $\frac12\sum_p p^{-2}P(t)<P(t)/3$, by (5) and $\sum_{n\ge2}n^{-2}<2/3$. The expected weight of products larger than $N$ is at most
$$
\frac{P(t)}{\log N}\sum_{p\le N^{1/10}}\frac{\log p}{p}=(1/10+o(1))P(t).
$$
Indeed charge each product the sum of its prime log costs divided by $\log N$; for each target $p$ and each assigned source label $x$, the expected remaining sum ignoring collisions is bounded by the source link bound $P(t)$, with the factor $a_{xp}$ for $p$. Taking the supremum yields $f_k(N)\gg P(L)$. This and (6) prove the comparison in (2), with absolute constants.

For any weighted family of total vertex mass $t$, the homogeneous contribution $A_r=\sum_{|E|=r}w_E$ for $r\ge1$ satisfies
$$
A_r\le(e\gamma t/r)^r. \tag{8}
$$
Independently label $n$ target vertices with probabilities $w_i/t$; their expected number of lifted $r$-sets is $(n)_r A_r/t^r$ where $(n)_r$ is a falling factorial. Apply the definition of $\gamma$ to $M_k(n,r)$ and let $n\to\infty$. We have $1/e\le\gamma\le1$ by singletons and the binomial bound. Summing (8) gives
$$
P(t)\ll \sqrt{1+t}\,e^{\gamma t}, \tag{9}
$$
since $r(1+\log(\beta/r))\le\beta-(r-\beta)^2/(2\max(r,\beta))$ for $\beta=\gamma t$, by Taylor's formula. This proves the upper estimate in (2).

To recall the reverse exponential rate, fix an admissible uniform family with $M=M_k(n,r)$ members and put $\gamma_0=r M^{1/r}/(en)$. Its product on $b$ disjoint blocks is admissible: in any block of a forbidden tuple a repeated projected set would contain every projected set, hence they would all coincide by uniformity; otherwise one has a forbidden tuple in that block. With vertex weights $t/(bn)$ and $b\sim\gamma_0 t/r$, the log of the resulting sum is $br\log(e\gamma_0t/(br))\sim\gamma_0t$. Letting the fixed block vary gives
$$
\log P(t)=\gamma t+o(t),\qquad \log f_k(N)=\gamma L+o(L). \tag{10}
$$

## 3. A rank-tensor improvement for triples

Here $k=3$. Take any weighted admissible family of total vertex mass $t$, restrict to sizes at most $10t$, and denote its resulting sum by $W$. The discarded weight is $O(\exp(-ct))$ by $\sum_{r>10t}t^r/r!$. Take $b$ disjoint copies; select a common total rank $R$ carrying product weight at least $W^b/(10bt+1)$. We next thin the rank vectors $v=(|E_1|,\ldots,|E_b|)$ in this slice.

For each ordered disjoint pair $I,J\subseteq[b]$, use the projection
$$
\lambda_{I,J}(v)=\sum_{i\in I}v_i-\sum_{i\in J}v_i.
$$
Restrict each projection independently to a random translate of a three-term-progression-free set modulo $m=\lceil100bt\rceil$, of relative size $\ge\exp(-C\sqrt{\log m})$. For completeness, take $d=\lfloor\sqrt{\log m}\rfloor$, $a=\lfloor(m/4)^{1/d}/2\rfloor$, and numbers in base $2a$ with $d$ digits from $0,\ldots,a-1$ on a common squared-norm layer. Some layer has at least $a^d/(da^2+1)$ members, giving that density for large $m$. Its numbers are below $m/4$, so there is no wraparound or digit carry in a progression, and equal squared norms exclude distinct endpoints and their midpoint. There are at most $3^b$ projections; in expectation the weight retained is at least
$$
\frac{W^b}{10bt+1}\exp(-C3^b\sqrt{\log m}).
$$

This restriction makes the family admissible. In a forbidden triple, the projections onto each block have a common pairwise union, so at least two of the three sets in the block coincide by admissibility of the original family. These two equal their common union, while the third is contained in it. Thus the three rank vectors have the form $z-u,z-v,z-w$, where $z$ is the vector of block union sizes, and the nonnegative deficit vectors $u,v,w$ have pairwise disjoint supports. They have the same total $D=\sum z_i-R$, strictly positive as otherwise all three product sets coincide. Taking $I=\mathrm{supp}(u)$ and $J=\mathrm{supp}(v)$ gives projection values $\lambda(z)-D,\lambda(z)+D,\lambda(z)$, a nontrivial progression since $D\le10bt<m$. This is impossible.

The resulting family is uniform of rank $R$ and total vertex mass $bt$, hence has weight at most $e^{\gamma bt}$ by (8), also true at $R=0$. Consequently
$$
\log W\le\gamma t+\frac{\log(10bt+1)+C3^b\sqrt{\log m}}b
$$
when $W>0$. Take $b=\lfloor(\log\log t)/(4\log 3)\rfloor$ for sufficiently large $t$. Restoring the negligible tail, taking the supremum and using the comparison from §2 proves (3).

## 4. A relative-error model in $O(L^3)$ coordinates

Set
$$
A=\lceil3\log_2 L\rceil,\quad X=L+B_1-\sum_{p\le L}1/p,\quad
m=\lceil L^3\rceil,\quad w=X/m.
$$
For each prime $p\le L$ allow a coordinate $a_p\in\{0,\ldots,A\}$ and encode these coordinates by $d=\prod_{p\le L}p^{a_p}$. Use $m$ further binary coordinates, encoded by a set $E\subseteq\{1,\ldots,m\}$. Define $Q_k(L)$ as the maximum of
$$
\sum_{(d,E)}\frac{w^{|E|}}d
$$
over families with no $k$ distinct configurations having equal pairwise joins $(\mathrm{lcm}(d_i,d_j),E_i\cup E_j)$ and satisfying, for every member,
$$
\sum_{j\in E}\exp(-(j-1)w)\le1. \tag{11}
$$
Equivalently the join is coordinatewise maximum. All parameters are explicit, with no numerical choice of $\gamma_k$.

First restrict the arithmetic problem to exponents $\le A$ on $p\le L$ and squarefree outside. This loses $O(f_k(N)/L)$: if a common divisor $b$ is fixed, dividing the multiples of $b$ by $b$ preserves admissibility, so these members have total weight at most $f_k(N)/b$. Sum over $p^{A+1}$ for $p\le L$ and over $p^2$ for $p>L$. In the restricted problem the large primes are vertices of weight $1/p$, and the mark is $d$ with weight $1/d$. Joins are exactly as in the model. The cost bound is
$$
\frac{\log d}{\log N}+\sum_{p\in E}\frac{\log p}{\log N}\le1,\qquad \log d\le A L\log L.
$$

Represent both kinds of vertices by intervals of their weights, in order of decreasing cost. The grid intervals are $[(j-1)w,jw)$ in $[0,X)$. For the primes use consecutive intervals $J_p$ of lengths $1/p$ in decreasing order $N\ge p>L$, covering $[0,S)$ with $S=X+O(e^{-L})$. For every $s\in J_p$,
$$
\log p/\log N=e^{-s}+O(e^{-L}). \tag{12}
$$
Indeed $s=L-\log\log p+O(1/\log p)$ by (7), including the interval length. The absolute error after exponentiation is $O((\log p)e^{-L}/\log p)$. On a grid interval the assigned cost lies between $e^{-s}$ and $e^w e^{-s}$.

For either problem we may discard members with more than $10L$ unmarked vertices at absolute cost $O(e^{-cL})$, since their unrestricted total is at most
$$
\prod_{p\le L}(1-1/p)^{-1}\sum_{r>10L}\frac{(L+O(1))^r}{r!}.
$$
Both maxima are at least one. Transfer in either direction by mapping source positions $s$ to $s+\delta$, $\delta=1/L$, and let $a_{xy}$ be the length of overlap of the shifted source interval with the target interval. Discard source labels whose shifted intervals extend past the target range. Their total width is $O(1/L)$ since the full lengths differ by $O(e^{-L})$ and the largest interval is $O(1/L)$. The link bound shows that the weight lost is $O(1/L)$ times the source optimum.

Every remaining source interval maps with $\rho_x=1$. Each target cost in an allowed assignment is at most $e^{w-\delta}$ times its source cost plus $O(e^{-L})$ by (12) and the grid bounds. The assigned costs therefore sum to at most $e^{w-\delta}+O(Le^{-L})$. As $w=O(L^{-2})$, this leaves enough slack for the mark cost even if that cost was ignored at source. Thus every lift fits the target cutoff. Finally $\sum_y v_y^2\ll 1/L$ for either target, since $mw^2=O(1/L)$ and $\sum_{p>L}p^{-2}\ll1/L$. Equation (5) now gives a feasible target family of weight at least $1-O(1/L)$ times the source optimum in each direction. This proves (4).

## 5. Multiplicative ratios by transport

Fix $k$ and $u>0$, and put $\lambda=\log u$, so the target logarithmic parameter is $L'=L+\lambda$. Use arithmetic source and target throughout with the same small primes $p\le L$ and same cap $A$ as in §4. As before we may restrict the source to an admissible family of weight $(1-o(1))f_k(N)$ with these caps, squarefree outside, and with at most $10L$ large primes in each member. For $p>L$ use again prime intervals in decreasing order. Their source and target lengths are $S$ and $S'=S+\lambda+O_u(e^{-L})$, by (7); (12) holds in both, with error $O_u(e^{-L})$ in each problem's own normalized log cost.

Under harmonic weighting in this restricted source family, the number $r$ of large prime labels satisfies $r/L\to\gamma$ in probability. For a fixed mark $d$, the layer weight ignoring $1/d$ is at most $(e\gamma S/r)^r$ by (8). Summing over marks costs $O(\log L)$ by (7). For $|r-\gamma L|>\epsilon L$ the resulting total is exponentially smaller than $f_k(N)$ by the strict maximum in the estimate following (8) and (10); the layer $r=0$ is harmless. This proves concentration without any assumption that a maximizing family varies smoothly.

Set $Y=4\log L$ and discard the one source label, if any, straddling $Y$, costing at most $f_k(N)/L$ by links. The number of selected labels in $[0,Y)$ is $o(L)$ in probability. Indeed their total available weight is at most $Y$, and an exponential tilt $e^\theta$ per such label bounds the weight of members with at least $\epsilon L$ of them by
$$
O(\log L)\exp(S+(e^\theta-1)Y-\theta\epsilon L),
$$
using unrestricted products and the mark sum. For fixed $\epsilon$ choose $\theta>2/\epsilon$ and apply (10). Thus the number $r_*$ in $[Y,S)$ still satisfies $r_*/L\to\gamma$.

Now use a piecewise linear transport
$$
g(s)=
\begin{cases}
s+\delta,&0\le s\le Y,\\
Y+\delta+\rho(s-Y),&Y<s\le S,
\end{cases}
\qquad
\delta=1/L,\quad \rho=\frac{S'-Y-\delta}{S-Y}
=1+\frac{\lambda}{L}+o(1/L).
$$
It is increasing, with $g(S)=S'$. Use lengths of overlaps of the **images** of source intervals with target intervals as $a_{xy}$ in §1. The row multipliers are $1$ on the first piece and $\rho$ on the second. All lifts fit the cutoff: first-piece costs after transfer sum to at most $e^{-\delta}+O_u(Le^{-L})$, while each second-piece target cost is at most $e^{-Y}+O_u(e^{-L})$. The total of the latter is $O_u(L^{-3})$ and the small-prime mark costs $O_u(A L\log L\,e^{-L})$, both within the slack.

The expected weight before the collision correction is therefore the source sum weighted by $\rho^{r_*}$. This multiplier is bounded by $O_u(1)$ because $r_*\le10L$, and tends to $e^{\lambda\gamma}=u^\gamma$ in probability. Equation (5) costs $O_u(f_k(N)/L)$ since $B^{10L}=O_u(1)$ there. Hence
$$
f_k(N^u)\ge (u^\gamma-o(1))f_k(N).
$$
Apply the same inequality at $N^u$ with factor $1/u$ for the reverse bound. This proves (1). The argument permits real cutoffs, interpreted by their integer parts.
