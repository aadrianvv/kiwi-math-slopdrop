# The minimum number of Eulerian orientations up to a constant factor

**Research draft, 12 December 2026.** Proposed proof, unrefereed. This answers the first question in §7 of Srimani, Verstraëte and Yang, [*Counting Eulerian Orientations in Regular Graphs*, arXiv:2611.29726v1](https://arxiv.org/abs/2611.29726v1) (SVY). The sharp constant in their Conjecture A remains open.

**Theorem.** Fix an even integer $d\ge4$. For every $d$-regular pseudograph $G$ on $n\ge2$ vertices, with edge copies distinguished and two directions for a loop,
$$
\varepsilon(G)\ \ge\ c_d\sqrt{\frac{n}{\log_{d-1}n}}\,
\left(2^{-d/2}\binom d{d/2}\right)^n
$$
for some $c_d>0$ depending only on $d$. Here $\varepsilon(G)$ counts orientations with equal in- and out-degree at every vertex. Together with SVY Corollary 1.3 this determines the order of the minimum over pseudographs. We use natural logarithms except where a base is displayed.

SVY prove a correction $n^{\lambda/4+o(1)}$ for simple graphs, where $\lambda=(d-1)\log(1+1/(d-1))$, by counting simple cycles. They also show a limitation of that method on random regular graphs. Our proof counts collections of disjoint cycles across several scales. The important point is to retain a sum over short cycles in the induction hypothesis. Restarting a cycle estimate from scratch after each reduction would lose a factor involving $\log n$ at each step.

## 1. Pairings and a quantity to retain

Put $q=d-1$. At each vertex pair its incidences uniformly and independently. The pairs link the edges into circuits, with the cyclic order retained. Write $X$ for their number and
$$
Z(G)=\mathbb E 2^X=\frac{\varepsilon(G)}{(2^{-d/2}\binom d{d/2})^n}.
$$
This is the classical circuit-partition identity, SVY (2.2). Indeed each pairing admits $2^X$ compatible orientations, and each balanced orientation admits $((d/2)!)^n$ compatible pairings.

Put $K_n=2\lceil 2\log_q n\rceil+1$ and $U_n=\lfloor n^{1/5}\rfloor$. For a collection $F$ of vertex-disjoint simple cycles let $v(F)$ be the sum of their lengths, and write
$$
P(G)=\sum_F q^{-v(F)}
$$
over collections of total length at most $U_n$ with every length at most $K_n$, including the empty collection. A simple cycle may have length one (a loop) or two (two distinct parallel copies), and cycles are unoriented. Since the probability of realizing a given collection as circuits is $q^{-v(F)}$, $P(G)$ is the expected number of such marked subsets of the random circuits. In particular $1\le P(G)\le Z(G)$.

We prove the stronger bound
$$
Z(G)\ge c'_d \sqrt{n/K_n}\,P(G).
\tag{1}
$$
This is immediate for sufficiently large $n$ if $\log Z(G)\ge n^{1/4}$, since $\log P(G)=O_d(U_n\log n)$ by encoding each collection as a list of at most $U_n$ directed edges with separators. In all other large cases we have
$$
\ell(G):=\sum_{C\text{ simple cycle}} q^{-|C|}\le (\log 2)^{-1} n^{1/4}.
\tag{2}
$$
Indeed $\ell(G)\le\mathbb E X\le \log Z(G)/\log 2$.

For the reduction set
$$
m=\lfloor n^{4/5}\rfloor,\qquad p=m/n,\qquad
\eta=(\log n)^{-1/4},
$$
and let $L$ be the largest odd integer at most $(1-\eta)K_m/p$. For large $n$ we have $K_n<L=O_d(n^{1/5}\log n)$.

## 2. A supply of cycles avoiding previously selected vertices

Suppose (2) holds. For **any** forbidden set $S$ of size at most $n^{1/4}$ we claim
$$
\sum_{\substack{C\subseteq G-S\text{ simple cycle}\\ K_n<|C|\le L}}
q^{-|C|}
\ \ge\ a_n:=\tfrac12\log(L/K_n)-O_d(1/\log n).
\tag{3}
$$
Here and below the error in the definition of $a_n$ may be taken to be a fixed sufficiently large positive constant divided by $\log n$.

The proof adapts SVY §§3–4 to a prescribed interval of lengths. Start with $G-S$ and successively delete any vertex for which the current sum of $q^{-|C|}$ over cycles of length at most $L$ containing that vertex exceeds $\delta=n^{-1/3}$. By (2), at most $O(n^{7/12})$ vertices in total have been removed from $G$ when we obtain $H$. Its average degree is at least $d-O_d(n^{-5/12})$ since deleting a vertex costs at most $d$ edges.

Let $B$ be the nonbacktracking matrix of $H$, indexed by directed edge copies, with a transition to each continuation except the inverse edge. Write $w_j=\operatorname{tr}((B/q)^j)$ and $b_j$ for the sum of $q^{-j}$ over simple $j$-cycles of $H$. By SVY Proposition 3.1 and Lemma 3.2,
$$
\sum_{K_n<j\le L}\frac{w_j}{2j}
\ge \sum_{K_n<j\le L}\frac{(1-O_d(n^{-5/12}))^j}{2j}
 -2n\sum_{j>K_n}\frac{q^{-j/2}}{2j}
\ge \tfrac12\log(L/K_n)-O_d(1/\log n).
\tag{4}
$$
Indeed the normalized spectral radius is at least $(\bar d(H)-1)/q$. All other real eigenvalues contribute nonnegatively when consecutive even and odd powers are paired, since $K_n$ and $L$ are odd. The nonreal eigenvalues have modulus at most $q^{-1/2}$ and number at most $2n$ by Ihara–Bass. The two spectral errors are $O_d(L n^{-5/12}+n q^{-K_n/2})$.

For clarity, the walk-to-cycle estimate from SVY (4.2) holds here with parallel edges and loops:
$$
0\le \sum_{j\le L}\big(w_j/(2j)-b_j\big)
\le 3\delta\sum_{i\le L} w_i .
\tag{5}
$$
Each simple cycle has $2j$ rooted directed traversals, also for $j=1,2$. Every other cyclically nonbacktracking closed walk has a shortest positive proper cyclic segment from a vertex back to itself, a simple cycle $D$ (two edges in a segment of length two must be distinct). Removing that segment leaves a nonempty nonbacktracking walk. Strip its mutually inverse initial and terminal edges maximally to leave a cyclically nonbacktracking rooted walk $Q$ of length $i>0$. It cannot vanish, as that would require an immediate reversal. The original walk up to rotation has the form $D R Q R^{-1}$ for a path or walk $R$ of length $t\ge0$. For fixed $Q$ there are at most $d q^{t-1}$ choices for $R$ read backwards when $t>0$, and one when $t=0$. The total weight of directed choices for $D$ at the resulting vertex is at most $2\delta$. There are at most $j$ choices of root. Dividing by $2j$ and summing gives (5), since $1+\sum_{t\ge1}d q^{t-1}q^{-2t}\le3$.

To apply (5) on an interval, one must also bound the contribution from walks shorter than the interval. From (5) and $w_i\ge0$,
$$
(1-6\delta L)\sum_{i\le L} w_i
\le 2\sum_{i\le L} i b_i
\le 2 K_n\ell(G)+2L\sum_{K_n<i\le L} b_i .
$$
Let $B_*=\sum_{K_n<i\le L} b_i$. Since $\delta L=o(1)$, equations (4) and (5) give
$$
(1+O(\delta L))B_*\ge \tfrac12\log(L/K_n)
-O_d(1/\log n)-O(\delta K_n\ell(G)).
$$
Both $\delta L\log n$ and $\delta K_n\ell(G)$ are $o(1/\log n)$ by the chosen powers. This gives (3) since every cycle counted in $H$ avoids $S$.

## 3. Extending and compressing marked collections

Fix any collection $F$ counted by $P(G)$. Append an ordered list of $r\le T=\lceil 10\log n\rceil$ further vertex-disjoint cycles, avoiding $F$, each of length in $(K_n,L]$. At every step the forbidden vertex count is at most $U_n+TL\le n^{1/4}$ for sufficiently large $n$. Applying (3) successively and dividing by $r!$ gives a total weight for unordered extensions, excluding the weight of $F$, at least
$$
\sum_{r=0}^{T}\frac{a_n^r}{r!}
\ge (1-O(n^{-2})) e^{a_n}
\ge (1-O_d(1/\log n))\sqrt{L/K_n}.
\tag{6}
$$
Here $0<a_n\le\log n$ for large $n$, so the Poisson tail is at most $(e/10)^{10\log n}$. The split into old and appended cycles is unique by length.

Independently of all pairings, retain a uniform $m$-element subset $M$ of the vertices. Expose pairings outside $M$. Count the $Y$ circuits entirely outside $M$, and contract each remaining chain of edges linked by exposed pairs to one edge with both ends in $M$. The result $G'$ is a $d$-regular pseudograph on $M$ with distinct edge copies. The unexposed pairings are uniform independent pairings on $G'$. Consequently
$$
Z(G)=\mathbb E[2^Y Z(G')].
\tag{7}
$$
The corresponding identity for marked subsets gives the following inequality:
$$
\mathbb E[2^Y P(G')]\ge
(1-O_d(\eta))\sqrt{\frac{nK_m}{mK_n}}\ P(G).
\tag{8}
$$

To see this, fix a collection $A$ obtained in (6), including its old part $F$. It occurs among the original circuits with probability $q^{-v(A)}$. A selected cycle meeting $M$ projects to a simple cycle of length $|V(C)\cap M|$ in $G'$ and positive-length projections are vertex-disjoint. Those missing $M$ become marked members of the $Y$ closed circuits. For a fixed full pairing and $M$, different occurring collections give different markings, since every edge of $G'$ remembers the entire chain defining it. Thus we can count all such $A$ for which the surviving lengths are at most $K_m$ and their sum is at most $U_m$. Conditional on the exposed data, the expected number of all admissible markings, allowing any subset of the $Y$ closed circuits, is precisely $2^Y P(G')$.

The probability over $M$ of violating these restrictions is $o_d(1/\log n)$ uniformly in $A$. In detail:

* The expected total surviving length is at most $p(U_n+TL)=O_d((\log n)^2)$, whereas $U_m$ grows as $n^{4/25}$. Markov's inequality suffices.
* For each of the at most $U_n$ old cycles, the probability of retaining at least $K_m$ of its vertices is at most $2^{K_n}p^{K_m}$ by a union bound over subsets.
* For each of the at most $T$ appended cycles the hypergeometric mean is at most $(1-\eta)K_m$, and the probability of retaining at least $K_m$ vertices is at most $\exp(-\eta^2 K_m/2)$. Indeed for $t>0$ the exponential moment for a cycle of length $j$ is at most $(1+p(e^t-1))^j$ by expanding in subset indicators. Take $e^t=1/(1-\eta)$ and use $\log(1-\eta)+\eta\le-\eta^2/2$. This bound times $T$ is $o_d(1/\log n)$.

Multiplying these probabilities of admissibility by the occurrence weights, summing (6) over $F$, and using $L=(1-O_d(\eta))K_m/p$ proves (8).

## 4. Iteration

Let $f(n)$ be the minimum of $Z(G)/(P(G)\sqrt{n/K_n})$ over $d$-regular pseudographs of order $n\ge2$. The minimum is positive. For all sufficiently large $n$, (7) and (8) and the large-$Z$ case in §1 give
$$
f(n)\ge\min\{1,(1-C_d(\log n)^{-1/4}) f(\lfloor n^{4/5}\rfloor)\}.
$$
Fix a cutoff $N_d$ large enough that the recurrence holds and its multiplicative factor is at least $1/2$ above the cutoff. On every chain $n_{i+1}=\lfloor n_i^{4/5}\rfloor$ stopped on first reaching $n_i<N_d$, the sum of $(\log n_i)^{-1/4}$ over preceding indices is bounded by
$$
(\log N_d)^{-1/4}\sum_{j\ge0}(4/5)^{j/4},
$$
by reading the chain backwards. The product of factors therefore has a positive uniform lower bound. Combining it with the finite initial minimum proves (1), and $P(G)\ge1$ proves the theorem.

**Scope and credit.** The pairing representation, spectral trace bound and deletion argument for separating simple cycles from walks come from the cited works, especially SVY §§2–4. The proposed advance is to extend disjoint collections on a prescribed interval, keep their short projections through random contraction, and iterate with summable relative error. No claim is made here for the explicit leading constant in Conjecture A, the upper bounds in Conjectures B and C, or formal verification.
