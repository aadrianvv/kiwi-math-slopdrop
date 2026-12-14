# A fixed-factor improvement in the many-part integer Tverberg bound

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This is an asymptotic refinement of the known upper bound, not a determination of the integer Tverberg number. For $r\ge2$, write $T(\mathbb Z^d,r)$ for the least $N$ such that any multiset of $N$ points of $\mathbb Z^d$ can be partitioned into $r$ groups whose real convex hulls have a common lattice point. Occurrences are labeled throughout.

**Theorem 1.** For every sufficiently large fixed $d$,
$$
 \limsup_{r\to\infty}
 \frac{T(\mathbb Z^d,r)}{2^d(r-1)}\le \frac{250}{251}(d+1).
 \tag{1}
$$
In particular,
$$
 \boxed{\displaystyle
 \limsup_{d\to\infty}\ \limsup_{r\to\infty}
 \frac{T(\mathbb Z^d,r)}{d\,2^d(r-1)}
 \ \le\ \frac{250}{251}<1 .}
$$
This is a small absolute saving in the leading factor, not a change in the order of the known upper bound. The order of limits matters: this does not yield an improvement for the integer Radon number ($r=2$), nor is it uniform over joint growth of $d,r$.

For background, [De Loera–Hogan–Meunier–Mustafa, *Tverberg theorems over discrete sets of points*, (2) and Lemma 1](https://arxiv.org/pdf/1803.01816#page=4) record the general bounds
$$
 2^d(r-1)+1\le T(\mathbb Z^d,r)\le d\,2^d(r-1)+1
$$
and the integer depth lemma used below. The gap to the lower bound is still large.

The improvement comes from the following Euclidean depth statement. For $N$ points in $\mathbb R^d$ and any $p\in\mathbb R^d$, let $\tau$ be the minimum number of labels in a closed halfspace containing $p$ (Tukey depth), and $\nu$ the largest number of disjoint sublists whose convex hulls each contain $p$ (Tverberg depth).

**Theorem 2.** For every sufficiently large fixed $d$ and every fixed $\gamma>0$, uniformly when $\tau\ge\gamma N$,
$$
 \nu\ \ge\ \left(\frac{251}{250}-o_{d,\gamma}(1)\right)
 \frac{\tau}{d+1}\qquad (N\to\infty).
 \tag{2}
$$
No general position is required.

Indeed the integer depth lemma gives $\tau\ge\lceil N/2^d\rceil$ at some lattice point $p$: intersect the convex hulls obtained by deleting fewer than $\lceil N/2^d\rceil$ labels. Every $2^d$ of them share a label, so Doignon's theorem yields the point. Taking $\gamma=2^{-d}$ in (2) proves (1), since for any fixed $c>250/251$, $N=\lceil c (d+1)2^d r\rceil$ suffices for all sufficiently large $r$, and leftover labels can be added to the groups. The same argument replaces $2^d$ in (1) by any finite Helly number $H(S)$ for a set $S\subset\mathbb R^d$, with all labels and the common point required to lie in $S$.

## 1. Few strict sign patterns with a prescribed small number of positives

We need only the following elementary consequence of the upper bound theorem and random sampling. Set
$$
 M=48d,\qquad m=\lfloor19d/20\rfloor,\qquad h=\lfloor(d-1)/2\rfloor .
$$
For a list of $M$ vectors in $\mathbb R^d$ let $P_m$ count subsets of precisely $m$ labels which are the positive set of some linear functional **strictly negative** on all remaining labels. Then
$$
 P_m\le U_d:= 2^{d+1-h+m}(3/2)^{d-1}\binom{M}{h}.
 \tag{3}
$$

To prove this we can assume every $d$ vectors are linearly independent: choose one witness per realized strict sign pattern and perturb all vectors slightly, preserving those finitely many strict inequalities. In the dual, every chamber of the central hyperplane arrangement has a full-dimensional pointed closure, so contains an extreme ray in its closure. Each oriented ray then has exactly $d-1$ zero evaluations. Let $R_j$ count such rays with exactly $j$ positives. Each one is incident to at most $\binom{d-1}{m-j}$ chambers with $m$ positives, since all nonzero signs persist there.

Select each vector independently with probability $1/2$. For a ray with $j\le m$, retain all $d-1$ zero labels, none of its positive labels, and at least one negative label. This event has probability at least $2^{-d-j}$ since a negative label exists. The retained vectors generate a full-dimensional pointed cone with a facet normal on this ray. Indeed the $d-1$ independent zero vectors span the supporting hyperplane, a negative label gives full dimension, and the functional can be perturbed to make all retained signs strictly negative. Different successful oriented rays give different facets.

With $s$ labels retained, a full-dimensional pointed cone has at most $2\binom{s}{h}$ facets: take a compact $(d-1)$-dimensional cross-section with at most $s$ vertices and use [McMullen's upper bound theorem](https://doi.org/10.1112/S0025579300002850) and the cyclic polytope facet count. Count zero on outcomes without a full-dimensional pointed cone. Taking expectations,
$$
 \sum_{j=0}^m 2^{-j}R_j\le 2^{d+1-h}\binom{M}{h}.
$$
Now use $2^j\binom{d-1}{m-j}\le 2^m(3/2)^{d-1}$ and sum over rays to obtain (3).

Write $\alpha=0.0085$. For all sufficiently large $d$,
$$
 U_d<\tfrac12\binom{M}{m}(1-\alpha)^{M-m}.
 \tag{4}
$$
For clarity, the $d$-th root of the left side has limsup at most
$2^{1+19/20}(3/2)\sqrt{48e}<67$
by $\binom Mh\le(eM/h)^h$. On the right the liminf of the $d$-th root is at least
$(47e/(19/20))^{19/20}(1-\alpha)^{48}>69$
by $\binom Mm\ge(47d)^m/m!$ and Stirling's formula. The numerical inequalities can also be checked by raising to the 20th power with $2.718<e<2.719$.

## 2. The fractional packing with pair bounds

Translate $p$ to zero and write $v_i$ for the vectors. A circuit will mean an inclusion-minimal nonempty set $C$ of labels for which $0\in\operatorname{conv}\{v_i:i\in C\}$. Its size is at most $D=d+1$. The circuit hypergraph has matching number $\nu$. A sublist contains no circuit precisely if some linear functional is strictly positive on all of it, by strict separation. Also every linear functional has at least $\tau$ nonpositive labels.

Set $\rho=N^{-1/4}$. Let $W$ be the maximum total weight of a nonnegative fractional matching on the circuit hypergraph, with total weight through each label at most one and through each unordered pair of distinct labels at most $\rho$. We prove for sufficiently large fixed $d$ and then all sufficiently large $N$ that
$$
 DW\ge 1.004\,\tau .
 \tag{5}
$$

Suppose instead that $DW<1.004\,\tau$. By finite linear programming duality, there are nonnegative costs $a_i,b_{ij}$ on vertices and unordered pairs, with
$$
 \sum_i a_i+\rho\sum_{i<j}b_{ij}=W,\qquad
 \sum_{i\in C}a_i+\sum_{\{i,j\}\subseteq C}b_{ij}\ge1
 \quad\text{for every circuit } C.
 \tag{6}
$$
Put $\eta=10^{-5}$ and $u_i=D a_i$. Call a pair bad if $b_{ij}>\eta/D^2$. There are $O_d(N^{5/4})$ bad pairs by (6) and the assumed bound on $W$. Thus on any circuit without a bad pair,
$$
 \sum_{i\in C} u_i\ \ge\ (1-\eta/2)D .
 \tag{7}
$$
A zero vector has $u_i\ge D$ from its singleton circuit.

We will use a test sample $S$ of $\lceil N^{1/4}\rceil$ independent uniform draws from the $N$ labels, ignoring repetitions when treating it as a set. For any prescribed label set $J$, with probability $1-o_{d,\gamma}(1)$ both of the following hold:

* No pair in $S$ is bad.
* Every linear functional strictly positive on $S\cap J$ is nonpositive on at most $\eta\tau$ labels of $J$.

For the first assertion the union bound is $O_d(N^{1/2}N^{5/4}/N^2)=o(1)$. For the second, the nonpositive sets in $J$ have only $O_d((N+1)^d)$ possibilities by the hyperplane arrangement bound, including faces with ties. For instance, choose a basis of the vanishing vectors, say of size $k$, then count strict sign regions of the remaining nonvanishing forms in the $(d-k)$-dimensional annihilator, giving $O_d((N+1)^k(N+1)^{d-k})$ in each rank. The probability of missing a fixed set of more than $\eta\tau$ labels is at most $\exp(-\eta\gamma\lceil N^{1/4}\rceil)$. This proves the assertions. All small errors below tend to zero with $N$ at fixed $d,\gamma$.

## 3. Where almost all the cost must be

Define
$$
 T=\{i:u_i\ge1-\eta\},\quad
 H=\{i:1-\eta\le u_i\le1.02\},\quad
 G=T\setminus H,\quad
 L=\{i:u_i\le0.60\},\quad
 J_0=\{1,\ldots,N\}\setminus(T\cup L).
$$
Use a successful test sample for $J=T^c$. No circuit lies in $S\cap T^c$, by (7) since every cost there is less than $1-\eta$. A separating functional and the second test property yield $|T|\ge(1-\eta)\tau$.

On the other hand
$$
 (1-\eta)|T|+0.02|G|+0.60|J_0|
 \le \sum_i u_i\le DW<1.004\,\tau.
 \tag{8}
$$
In particular $0.02|G|<(0.004+2\eta)\tau$, giving $|H|\ge0.798\,\tau$. Also
$$
 |T|-\tau+|J_0|\le\frac{0.004+2\eta}{0.60}\tau
$$
by subtracting $(1-\eta-0.60)|T|$ in (8) and using the lower bound on $|T|$.

Use a fresh test sample for $J=L$. Whenever it is successful, every functional strictly positive on $S\cap L$ has at most
$$
 |T|-\tau+|J_0|+\eta\tau
 \le 0.00671\,\tau <\alpha |H|
 \tag{9}
$$
positive labels in $H$: at least $\tau$ labels are nonpositive in total, and at most $\eta\tau$ of those are in $L$.

## 4. Contradiction by isolating prescribed subsets

Independently of the last test sample $S$, take $M$ independent uniform labels from $H$, with replacement, in labeled positions. Fix any $m$ of the positions. With probability $1-o_{d,\gamma}(1)$, $S$ is successful for $L$ and the union of $S\cap L$ with the labels in these $m$ positions has no bad pair. Indeed $|H|\ge0.798\gamma N$, so the same pair union bound applies to this enlarged sample. No conditions have been imposed on the remaining $M-m$ draws.

On this event the union contains no circuit. Otherwise the sum in (7) on that circuit would be at most
$$
 0.60D+(1.02-0.60)m
 \le 0.60D+0.399d
 < (1-\eta/2)D.
$$
Here there are at most $m$ distinct labels from $H$, even if some positions repeat. Choose a functional strictly positive on this union, using only $S$ and those $m$ draws. It can be chosen nonvanishing on all of $H$, by a small perturbation preserving the strict inequalities; $H$ contains no zero vector. By (9) the remaining independent draws are all strictly negative for this functional with conditional probability at least $(1-\alpha)^{M-m}$.

Thus the expected number of realized strict sign patterns with exactly $m$ positives among the $M$ sampled positions is at least
$$
 (1-o_{d,\gamma}(1))\binom{M}{m}(1-\alpha)^{M-m}.
$$
This contradicts (3) and (4) when $d$ is sufficiently large and fixed, then $N$ sufficiently large. This proves (5).

## 5. Passing to disjoint circuits

We use [Kahn's fractional matching theorem, *A linear programming perspective on the Frankl–Rödl–Pippenger theorem*](https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291098-2418%28199603%298%3A2%3C149%3A%3AAID-RSA5%3E3.0.CO%3B2-Y) with constant edge objective one. For bounded edge size, a fractional matching of total weight tending to infinity and maximum total weight through a pair tending to zero gives a matching of size at least $(1-o(1))$ times that weight. Here the rank is at most $d+1$ for fixed $d$, the maximum pair weight is at most $\rho\to0$, and $W\to\infty$ by (5) and $\tau\ge\gamma N$ (the constant-objective second-moment condition is $W=o(W^2)$). It follows that $\nu\ge(1-o_{d,\gamma}(1))W$, which proves (2). The uniformity follows equally by applying the argument along any putative exceptional sequence at fixed $d,\gamma$.
