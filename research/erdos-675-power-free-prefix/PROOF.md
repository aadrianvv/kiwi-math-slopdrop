# Frequencies of returns to the squarefree prefix and the uniform length of power-free tuples

Research draft. Proposed proof, pending specialist review. Let $k\ge2$ be fixed, and write $f_k(a)$ for the indicator that the positive integer $a$ is divisible by no prime $k$th power. Define
$$
 R_k(N,X)=\#\{1\le t\le X:\ f_k(t+a)=f_k(a)\text{ for every }1\le a\le N\},
 \qquad T_k(N)=\min\{t\ge1:\ R_k(N,t)>0\}.
$$

**Theorem 1.** Put $Y=N^{1/k}$. There is a constant $C_k>0$ such that, uniformly for $X\ge\exp(C_kY)$,
$$
 \log\frac{R_k(N,X)}X=-\big(k-1+2^{-1/k}+o(1)\big)Y
 \qquad (N\longrightarrow\infty).
$$
In particular $\log T_2(N)\ll\sqrt N$, and the natural density of returns to the first $N$ squarefree indicators has logarithm
$$
 -\big(1+1/\sqrt2+o(1)\big)\sqrt N.
$$

[Erdős, *Some unconventional problems in number theory*, Math. Mag. 52 (1979), item 5, p. 69](https://www.renyi.hu/~p_erdos/1979-22.pdf#page=3), asks about the first return, in particular an exponential lower bound; see [Erdős #675](https://www.erdosproblems.com/675). The updated note [*Squarefree translates and Erdős problem #675*](https://boonsuan.github.io/erdos675_squarefree.pdf), hosted by B. S. Ho as a rewrite of the April 2026 note, gives in Theorem 1.1 and Proposition 1.3 the lower bound $\log T_2(N)>N^c$ eventually for each $c<25/72$ and records the upper bound $O(N/\log N)$. We improve the upper side. Our exact constant concerns frequency, **not** the least shift. We do not settle the order of the least shift or the sums-of-two-squares question.

The proof has two parts. A sieve covers all required positive indicators even when there are on the order of $(\log X)^k$ of them. The zeros require a separate calculation: primes $q$ up to $Y/2^{1/k}$ have two distinct witnesses $q^k,2q^k$, whereas larger primes have just one. In the latter range it is exponentially more efficient to assign new primes to the zeros than to insist that $q^k$ divide the shift.

## 1. Uniform tuples

For a set $\mathcal H\subseteq [0,X]\cap\mathbb Z$ of $r$ shifts, write $\nu_p$ for the number of residues occupied modulo $p^k$. Call $\mathcal H$ admissible if $\nu_p<p^k$ for every prime. Put $\mathfrak S(\mathcal H)=\prod_p(1-\nu_p/p^k)$.

**Theorem 2.** There are positive constants $a_k,b_k$ such that, uniformly over admissible $\mathcal H$ with $r\le a_k(\log X)^k$,
$$
 \sum_{1\le t\le X}\prod_{h\in\mathcal H} f_k(t+h)
 = X\mathfrak S(\mathcal H)
 \left(1+O_k\left(\exp\left(-b_k\frac{\log X}{\log\log X}\right)\right)\right).
$$
The order of the uniform length cannot be increased: for each $\varepsilon>0$ and all sufficiently large $X$ there exists an admissible set of at most $(k^{-k}+\varepsilon)(\log X)^k$ distinct shifts in $[1,X]$ with no solution $1\le t\le X$. No sharp threshold constant is claimed.

This trades strength of the error term for a longer uniform range. Compare [Tsang (1985)](https://doi.org/10.1112/S0025579300011049) for squarefree tuples (the range and formula are reproduced in [Tolev, §1](https://arxiv.org/pdf/math/0505326#page=2)), and [Zhang and Liu (2014), Theorem 2, equation (12)](https://doi.org/10.1155/2014/537606) for $k$-free tuples, with $r\le (\log X)/(5(2k+1)\log\log X)$. [Reuss, Theorem 3 and the remark following it](https://arxiv.org/pdf/1212.3150#page=4), gives a strong error bound for fixed linear forms; the dependence on the forms is material here.

### Sieve with arbitrary small-prime restrictions

Set $\delta=1/(100k)$, $z=\delta\log X$, $D=X^\delta$ and $M=\prod_{p\le z}p^k\le X^{2k\delta}$ by the prime number theorem. For each $p\le z$ allow any nonempty collection of residues for $t$ modulo $p^k$; denote by $V_0$ the product of their proportions. For $p>z$ exclude the $\nu_p$ residues $-\mathcal H\bmod p^k$. We prove the same asymptotic formula with main factor $V_0\prod_{p>z}(1-\nu_p/p^k)$ for these conditions.

Write $\rho(p)=\nu_p/p^k$ for $p>z$ and extend multiplicatively on squarefree products of these primes. Choose $a_k$ so small that $\rho(p)\le1/2$ and, with $\sigma=1/\log z$,
$$
 \sum_{p>z}\rho(p)p^\sigma
 \le r\sum_{p>z} p^{-k+\sigma}
 \ll_k \frac{r z^{1-k}}{\log z}
 \le \frac{z}{10\log z}. \tag{1}
$$
The upper estimate follows by summing on dyadic blocks using $\pi(u)\ll u/\log u$ and $z^\sigma=e$. In particular the large-prime product is at least $\exp(-z/(5\log z))$.

First impose only $z<p\le D$ beyond the small-prime restrictions. For squarefree $d$ composed of these primes, the count meeting the small-prime conditions and hitting an excluded residue at each $p\mid d$ is
$$
 X V_0\rho(d)\big(1+O(Md^k/X)\big). \tag{2}
$$
This follows by counting complete periods modulo $Md^k$ and bounding the error by one full period's count.

Expand the product of the factors $1-{\bf1}_{\rm excluded}$ in increasing prime order, stopping a branch as soon as the product $d$ of its chosen primes exceeds $D$. Every term with $d\le D$ is thereby included with its ordinary inclusion-exclusion sign. Each stopped branch is bounded in absolute value by the indicator of hitting all the chosen primes: the as yet unexpanded factors lie in $[0,1]$. Stopped products are distinct, since their primes determine the choices through the last chosen prime, and they satisfy $D<d\le D^2$. Apply the identical expansion to $\prod(1-\rho(p))$. By (1),
$$
 \sum_{d>D}\rho(d)\le D^{-\sigma}\prod_{z<p\le D}(1+p^\sigma\rho(p))
 \le \exp\big(-9z/(10\log z)\big),
$$
with $d$ ranging over squarefree products from this band. Also $\sum_d\rho(d)\le\exp(z/(10\log z))$. Applying (2), after division by $XV_0$ the error from the period counts is at most
$$
 O\left(X^{4k\delta-1}\exp(z/(10\log z))\right),
$$
and the stopped branches cost $O(\exp(-9z/(10\log z)))$.

Finally any prime $p>D$ causing an exclusion is at most $(2X)^{1/k}$. By the union bound, using (2) for the single prime with the small-prime restrictions but ignoring the middle band, its total cost after division by $XV_0$ is at most
$$
 O_k\big(r D^{1-k}+r M X^{1/k-1}\big).
$$
The infinite product tail changes the predicted proportion by at most $O_k(rD^{1-k})$. Both estimates are power savings in $X$. Dividing all errors by the stated lower bound for the large-prime product proves the sieve assertion and the positive half of Theorem 2.

### Obstruction to longer uniformity

Fix a small $\xi>0$, set $y=(1+\xi)\log X/k$ and split the primes up to $y$ into two blocks $p\le 2\xi y$ and $2\xi y<p\le y$. By the prime number theorem each block modulus (product of its $p^k$) is at most $X^{1-c_\xi}$ for some $c_\xi>0$, but the combined modulus exceeds $X$.

For a block with upper endpoint $u$ use $\lfloor u^k\rfloor$ rows. In each prime column of that block prescribe all nonzero residues modulo $p^k$ somewhere among the rows, repeating nonzero residues as needed. The Chinese remainder theorem specifies each row's shift modulo the block modulus. Choose a representative in $[1,X]$ not divisible by $p^k$ for any prime outside its block up to $2y$. Indeed there are $\gg X^{c_\xi}$ choices initially, and the proportion excluded is at most
$$
 \sum_{n\ge2}n^{-k}+O(yX^{-c_\xi})<1.
$$
This uses coprimality with the block modulus and the elementary inequality $\sum_{n\ge2}n^{-2}<1$.

Take the union of the shifts, discarding duplicates. It is admissible: zero is missed at the primes up to $2y$, while larger prime powers exceed the number of shifts. For $t$ to avoid every forbidden class at a prime $p\le y$, it must be zero modulo $p^k$, by the prescribed rows. Thus no $1\le t\le X$ works. The number of shifts is at most $(1+(2\xi)^k)y^k$; take $\xi$ sufficiently small in terms of $\varepsilon,k$. This completes Theorem 2.

## 2. Lower bound for return frequency

Put $\beta=2^{-1/k}$, $Y=N^{1/k}$ and $\mathcal H=\{a\in[1,N]: f_k(a)=1\}$. Take $C_k$ in Theorem 1 large enough that for $X\ge\exp(C_kY)$ we have $z\ge4Y$, $N\le a_k(\log X)^k$, and the size requirements in §4 below. All conditions here are on residues of $t$.

For $p\le\beta Y$ insist on $t\equiv0\bmod p^k$. This has proportion $\exp(-(k\beta+o(1))Y)$ by the prime number theorem. It preserves all the original zeros except possibly
$$
 \mathcal L=\{q^k:\ \beta Y<q\le Y,\ q\text{ prime}\}.
$$
Indeed $q^k>N/2$ in this range. Put $l=|\mathcal L|\sim (1-\beta)Y/\log Y$.

For $\beta Y<p\le Y$ allow residues that do not destroy any original one. Their proportion is bounded below by a positive constant depending on $k$: take $t\equiv-b\bmod p^k$, where $1\le b\le p^k$, $2^k\mid b$ and $3^k\mid b+p^k$. These two congruences on $b$ have density $6^{-k}$ in the interval up to an $O(1)$ error in the count. The only possible positive representatives of $b\bmod p^k$ up to $N$ are $b,b+p^k$, neither $k$-free.

Assign the $l$ positions in $\mathcal L$ injectively to primes $2Y<p\le 4Y$. At a prime assigned position $a$ insist on $t\equiv-a\bmod p^k$, of cost $p^{-k}$. No other position is affected. At every **unassigned** prime $Y<p\le4Y$ forbid all residues $-a$ with $a\in\mathcal H\cup\mathcal L$. This leaves a proportion bounded below in terms of $k$, since $|\mathcal H|\le (1-2^{-k})N+1$ and $l=o(N)$. Restrictions for different injections are disjoint: at a prime used in only one injection its assigned position is forbidden in the other, and a prime assigned two different positions requires distinct residues.

At all primes above $4Y$ just avoid $-\mathcal H$, including in the small-prime portion up to $z$. The product of these last proportions is $\exp(-O_k(Y/\log Y))$ or larger, since $\sum_{p>4Y}N/p^k\ll_k Y/\log Y$. The other positive-constant proportions above also cost only $\exp(-O_k(Y/\log Y))$ in total. Apply the sieve of §1 to each injection, with uniform relative error $o(1)$. Every resulting shift preserves all zeros and all ones.

There are $\exp(l\log Y+o(Y))$ injections, by the prime number theorem since the receiving primes number $(2+o(1))Y/\log Y$. The proportion for all specified assigned residues in one injection is $\exp(-kl\log Y+o(Y))$. Thus
$$
 \log\frac{R_k(N,X)}X\ge
 -k\beta Y-(k-1)l\log Y+o(Y)
 =-(k-1+\beta+o(1))Y.
$$

## 3. Multiplicities of the required zero witnesses

Fix $0<\epsilon<\beta/2$. Consider the positions
$$
 q^k \quad(\epsilon Y<q\le Y),\qquad
 2q^k\quad(\epsilon Y<q\le\beta Y)
 \tag{3}
$$
where $q$ is prime. All are distinct original zeros. A prime $p$ **hits** a position $a$ if $p^k\mid t+a$. Every return requires a hit at every position in (3).

Small primes $p\le Y^{1/k}$ must have $p^k\mid t$. Otherwise the nonzero class $-t\bmod p^k$ contains at least $N/p^k-1$ positive integers up to $N$. The number of these not $k$-free is at most
$$
 \frac{N}{p^k}\sum_{d\ge2}d^{-k}+\pi(Y),
$$
by counting multiples of other prime powers. This is strictly smaller, since $N/p^k\ge Y^{k-1}$, $\pi(Y)=o(Y)$ and $\sum_{d\ge2}d^{-k}<1$. So some original one would be destroyed. These small primes hit no positions in (3).

Each prime $Y^{1/k}<p\le\epsilon Y$ can hit at most $2k$ positions: for either coefficient $1$ or $2$ the corresponding congruence in $q$ has at most $k$ roots modulo $p^k$, since $q$ is a unit and $p>k$ for large $Y$. This follows by the degree bound modulo $p$ and unique lifting of simple roots. Also $p^k>Y$. Thus we may discard at most $O_k(\epsilon Y/\log Y)$ witnesses and assume all remaining ones have hits at $p>\epsilon Y$.

We bound the total **weight** of ways to hit a given remaining subset with such primes. A specification uses distinct primes, assigning to each a nonempty group of positions in a single residue class modulo $p^k$, and partitions the retained positions into these groups. Its weight is the product of $p^{-k}$ over the assigned primes. For a return one can choose one hitting prime for each position, then group equal primes. For any one position the sum of weights of possible single hits is at most $\sum_{p>\epsilon Y}p^{-k}\ll_{k,\epsilon}Y^{1-k}$.

### Squarefree case

When $k=2$, $p>\epsilon Y$ cannot hit two distinct positions of the same type. Indeed for two primes $q,q'\le Y$, the congruence $q^2\equiv(q')^2\bmod p^2$ implies equality or $p^2\mid q+q'$ or $p^2\mid q-q'$ if both are units, and in the remaining case $q=q'=p$. For large $Y$, $p^2>2Y$.

For any specified witness, the number of possibilities for both a second distinct witness and a prime $p>\epsilon Y$ hitting the two is $O_\epsilon(1)$. To prove it, write
$$
 a q^2-b r^2=j p^2,\qquad
 \{a,b\}=\{1,2\},\quad 0<|j|\le\epsilon^{-2},
$$
where $a q^2$ is fixed. Here $p\le Y$. If $p=q$, then $r=q$. Otherwise $r/p$ modulo $q^2$ must be a root of $b x^2\equiv-j\bmod q^2$, at most two possibilities for each fixed $j$ since $q$ is large. For one root all the vectors $(p,r)$ lie on a common congruence line, so the determinant of any two is divisible by $q^2$. Distinct vectors in this class cannot be proportional: the equation $b r^2+j p^2=a q^2$ fixes their scale. Thus their mutual angular separation is bounded below in terms of $\epsilon$ by $q^2/(2Y^2)\ge\epsilon^2/2$ using the sine formula. This proves the bound.

Order the retained witnesses and take the first not yet assigned. A singleton costs $O_\epsilon(Y^{-1})$ in summed weight, and a doubleton costs $O_\epsilon(Y^{-2})$ including the choice of its partner. Iterating and dropping any distinctness restrictions when upper bounding each step, the total weight for $s$ retained positions is at most $(C_\epsilon/Y)^s$ for a fixed sufficiently large $C_\epsilon$. This follows also by induction using the two possible group sizes. The number retained is at least
$$
 (1+\beta-O(\epsilon)+o(1))Y/\log Y.
$$

### Higher powers

For $k\ge3$, discard a further $o_{k,\epsilon}(Y/\log Y)$ positions to ensure that no prime $p>\epsilon Y$ can hit positions associated to two distinct primes $q,r$ in (3). Here and below a subscript on $o$ keeps those parameters fixed. We supply the justification.

A collision of that kind requires
$$
 a q^k-b r^k=j p^k,\qquad
 a,b\in\{1,2\},\quad 0<|j|\le\epsilon^{-k},\quad
 \epsilon Y<p\le Y.
$$
For each fixed $a,b,j$ there are only $O_{k,\epsilon}(Y^{4/5})$ triples of this kind. Indeed the points $(x,y)=(q/p,r/p)$ lie on $a x^k-b y^k=j$ in $[\epsilon,1/\epsilon]^2$, and the triple is uniquely determined by the point since $q,r$ are distinct primes. On this compact arc the function $y$ of $x$ has bounded derivatives through order five, in terms of $k,\epsilon$. The arc is a graph on an interval by positivity and monotonicity.

Divide the $x$ interval into subintervals of length at most $\lambda Y^{-4/5}$, with $\lambda>0$ sufficiently small in terms of $k,\epsilon$. For any six points in one subinterval the determinant on the columns $1,x,y,x^2,xy,y^2$ has absolute value $O_{k,\epsilon}((\lambda Y^{-4/5})^{15})$. Indeed replacing rows of values by successive divided differences divides the determinant by the Vandermonde product of the six abscissae, and those divided differences are bounded by the derivative bounds. Each row becomes integral after multiplication by the square of its denominator $p\le Y$. A nonzero determinant therefore has absolute value at least $Y^{-12}$, so the determinant vanishes. All points in this subinterval lie on a nonzero polynomial of degree at most two. The projective curve $a x^k-b y^k=j z^k$ is smooth over $\mathbb C$, hence irreducible by Bézout's theorem, and by the same theorem it has at most $2k$ intersections with that polynomial. This proves the count and the asserted discard.

Now the only possible joint hits concern the two positions of the same $q$, and a prime hitting both must equal $q$. Each such full pair has summed weight at most
$$
 q^{-k}+O_{k,\epsilon}(Y^{2-2k})=O_{k,\epsilon}(Y^{-k}),
$$
including the possibility of two separate primes. A remaining single witness costs $O_{k,\epsilon}(Y^{1-k})$. Before discards there were $(\beta-\epsilon+o(1))Y/\log Y$ full pairs and $(1-\beta+o(1))Y/\log Y$ single witnesses. Discards lose at most $O_k(\epsilon Y/\log Y)+o_{k,\epsilon}(Y/\log Y)$ pairs or singles.

In both cases, the total weight is bounded above by
$$
 \exp\left(-(k-1+\beta-O_k(\epsilon)-o_{k,\epsilon}(1))Y\right). \tag{4}
$$
This includes a union over all possible sets of discarded witnesses: there are at most $2^{O_k(Y/\log Y)}=\exp(o(Y))$ choices.

## 4. Converting the weight bound to actual frequencies

A direct use of the Chinese remainder theorem on very large products of hit primes need not have an acceptable error. Let $B=4k$, $P=\exp(BY)$ and $D=X^{1/(4k)}$. Enlarge $C_k$ so that $P\le D$ and $C_k/(8k)>2k$. We use proportions with denominator $X$.

The proportion for which any position in (3) has a hitting prime $p>P$ is at most
$$
 O_k\big(Y(P^{1-k}+X^{1/k-1})\big),
$$
by the union bound and $p^k\le X+N\le 2X$. This is negligible compared with (4).

If the product of the distinct primes in a chosen specification is at most $D$, the prescribed congruences pick one residue modulo the $k$th power of that product. Its proportion is at most twice its weight. Thus (4) applies.

Otherwise, since the primes are at most $P$, a subcollection has product $d$ between $D$ and $DP\le D^2$. For each of these primes keep just one hit position. Again $d^k\le X^{1/2}$ and the proportion is at most $2d^{-k}$. Summing over such products and at most $O(Y/\log Y)$ possible positions per prime bounds this contribution by
$$
 2D^{-1/2}\prod_{p>\epsilon Y}
 \left(1+O_k(Y/\log Y)\,p^{-k+1/2}\right)
 \le X^{-1/(8k)}\exp(o_{k,\epsilon}(Y)).
$$
The last inequality follows by comparison of the prime tail with the convergent integer sum. This too is negligible. We have therefore proved the upper bound corresponding to (4) uniformly in the stated range of $X$. Taking $\epsilon\downarrow0$ gives Theorem 1.

For fixed $N$, existence of the natural density used in the statement follows by truncating the test for the $N$ shifted indicators at primes $p\le U$. The resulting condition is periodic, and the upper density of disagreement is $O_k(N U^{1-k})$ by the large-prime union bound. Let $U\to\infty$ and then apply the uniform result. $\square$
