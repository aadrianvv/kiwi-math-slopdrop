# The crossover at the cube-root prime count

Write $A=\pi(n^{1/3})$, $S=\pi(\sqrt n)$, $z=t/A$, $t=k-\pi(n)$. Uniformly for $z\to\infty$ with $z\le n^{2/15}$, we obtain
$$
 \boxed{\displaystyle
 S z^{-9/4}\ll f(\pi(n)+t,n)
       \ll S z^{-9/4}(\log z)^{105}.}                             \tag{1}
$$
In particular
$$
 \frac{\log(S/f(\pi(n)+t,n))}{\log(t/A)}\longrightarrow\frac94
$$
in this range, even when $t/A$ diverges arbitrarily slowly. The power 105 is for convenience only. The proof uses the weighted graph lemma in [the threshold argument](threshold.md) and the graph reduction of [the main proof](PROOF.md). The former is essential here because it costs a logarithm of the *ratio of excesses*.

## Lower bound

Use the main chain construction with $P=C n^{1/3} z$. The private prime pool in $(P/2,P]$ is large enough by the prime number theorem for a fixed sufficiently large $C$. The pool of primes below $\sqrt{n/P}$ has size $N\asymp A z^{-1/2}$, and $m=N+t\asymp Az$. In particular $P=o(\sqrt n)$, $N^3/m\gg (Az^{-5/4})^2\to\infty$, and the main union bound yields a family requiring $\gg(N^3/m)^{1/2}$ complete chains for positive excess. Each chain has $\asymp S/m$ private internal vertices, giving the first inequality of (1).

## Thinning with a moving cutoff

Put
$$
 D=\log z,\qquad \eta=\log D/D,\qquad
 \rho=\log_z(n^{1/3})\ge5/2,\qquad
 X=n^{1/3}z D^{-20}.
$$
All arguments below are for sufficiently large $z$. We measure the size of a prime $p$ by $a=\log_z(p/n^{1/3})$. For $-5/4\le a\le1$, the number of primes up to $n^{1/3}z^a$ is $\asymp Az^a$ uniformly. Define
$$
 b_0=-1+100\eta,\qquad b_1=-5/4+100\eta,\qquad M_i=Az^{b_i}.
$$
Consider $\gg t$ labels (sets of primes, repetitions allowed between labels) whose primes are all at most $X$, in either of these two situations.

* In case 0 each label has prime product at most $n$.
* In case 1 each label is a union of two sets, each having prime product at most $n/X$.

In case $i$ we claim there are $O(M_iD)$ labels with excess at least $M_i$ over the size of their prime union.

Put $b=b_i$, $M=M_i$. Include all primes of size at most $b$ in a reservoir. On each label sort the remaining sizes $a_1\ge\dots\ge a_r$, padding the first two entries by $b$ if needed. There are at most eight entries since the cutoff is at least $n^{1/6}$ in prime value and the label product at most $n^{4/3}$. We have
$$
 (a_1+a_2)/2+\sum_{j=3}^r(a_j-b)\le1-20\eta .                    \tag{2}
$$
For $r\le2$ this follows from $p\le X$. For case 0 and $r\ge3$ the left side is at most
$$
 (1-1/r)(3-r)\rho-(r-2)b_0
$$
by averaging. This is at most $1-100\eta$, using $\rho\ge5/2$ and $(1-1/r)\rho\ge1$. For case 1 and $r\ge4$ the same method gives
$$
 (1-1/r)((4-r)\rho-2+40\eta)-(r-2)b_1.
$$
This decreases from $1-170\eta$ at four since $(1-1/r)\rho>5/4$. For three entries some two lie in the same constituent set, so $a_2+a_3\le-1+20\eta$. Thus the left side of (2) is at most
$$
 (1-20\eta)/2+3(-1+20\eta)/4-b_1=1-95\eta.
$$

Round sizes up to a common mesh of step at most $1/D$ on $[b,1-20\eta]$, including the endpoints. Pigeonhole $r$ and the rounded profile $a'_j$, retaining $m\gg t/D^8$ labels. Include at each later position $j\ge3$ each prime in the rounded bin independently with probability $z^{b-a'_j}$, adding selected sets to the reservoir. Its size, including two dummy vertices for padding, is $O(M)$ outside probability $\exp(-\Omega(M))$, by Chernoff. A label survives if every such later position is selected, with probability $p=z^{-F}$, $F=\sum_{j\ge3}(a'_j-b)$. By (2) and the rounding error $O(1/D)$,
$$
 mp\gg A z^{(a'_1+a'_2)/2}D^{12},\qquad
 m/(A z^{a'_1})\gg D^{12}.
$$
At least half the labels have degree at their first endpoint $\gg m/(Az^{a'_1})$. Pair survivors disjointly at each first endpoint as in the main Harris argument. The expected number of pairs is at least
$$
 \gg mp\min(1,mp/(Az^{a'_1}))\gg A z^{a'_2}D^{12}.
$$
We may first truncate to $O(t)$ labels, so the exceptional reservoir event costs $o(1)$ pairs in expectation. Hence we obtain this order of edges on $O(Az^{a'_2})$ second endpoints at the stated reservoir cost.

The graph has excess $\gg M D^{12}$, and at most $O(t)$ edges. Prune leaves and isolated vertices and discard pure cycle components. This does not reduce excess, and the remaining number of edges is at most twice the excess for large $z$. Apply the weighted graph lemma with $a=\lceil M\rceil+|\mathrm{reservoir}|$. We get the required excess at a cost $O(M\log(2+t/M))=O(MD)$ edges. Lifting each edge gives two labels for the cost of at most one first endpoint, proving the claim.

## From labels to integers

Call primes above $X$ large. If $t/2$ or more integers have none, case 0 gives the desired witness at cost $O(M_0D)$. Otherwise form the graph on large primes with terminals as in the main proof. Since $X^3>n$ there are at most two large prime factors per integer. The number of ordinary edges plus terminals minus vertices is at least $t/2$. The other prime factors on each ordinary edge are at most
$$
                   n/X^2=n^{1/3} z^{-2}D^{40},
$$
so the total number of possible such primes is $O(Az^{-2}D^{40})=o(M_1)$ by the prime number theorem, as $n/X^2\ge n^{1/15}$.

If the positive ordinary component excesses sum to at least $t/4$, select an ordinary graph of excess $\lfloor t/4\rfloor$ by taking spanning unicyclic subgraphs and adding edges, and prune as in the threshold argument. It has $O(S)$ edges since primes above $\sqrt n$ are independent. The weighted graph lemma with $a=\lceil M_1\rceil$ gives excess at least $M_1$ using $O((S/t) M_1 D)$ integers. The other primes cost $o(M_1)$.

In the remaining case use the terminal decomposition from the main proof. It produces $\gg t$ edge-disjoint objects each costing $O(S/t)$ integers, by counting the primes at most $\sqrt n$ as $S$ in the forest argument. Each object has one more integer than large vertices. The union of the non-large supports on its at most two terminal edges is a label of case 1. Apply that case, lift the objects and include the $o(M_1)$ possible other primes on ordinary edges. This again uses $O((S/t) M_1 D)$ integers with surplus $\gg M_1$.

Here $M_0\ll(S/t)M_1$ since $A z^{5/4}\ll S$. Thus in every case the cost is
$$
 O((S/t) M_1 D)=O(S z^{-9/4}D^{101})
$$
with surplus at least $n^{1/7}$ for large $n$, since $M_1\gg n^{1/6}/\log n$.

## Prescribing a common size

Put $R=\lceil S z^{-9/4}D^{105}\rceil$, which is at least $n^{1/6}$ for large $n$ and $o(S)$. Include all primes up to $n^{1/10}$ in the witness and pad to exactly $R$ primes using occurring primes above $n^{9/10}$ if there are at least $R$ of them. The cofactors are already supported. Otherwise only $o(n/\log n)$ distinct primes above $\sqrt n$ occur. The pairing operation of the main proof at those primes leaves $\gg n/\log n$ disjoint labels of prime product at most $n$, with primes at most $\sqrt n$. Apply the main fixed-exponent thinning lemma repeatedly to unused labels with parameter $\theta=0.95$, $b=0.06>D(0.95)$, where here $D(\theta)$ is the function from the main theorem. Each step obtains $O(n^{0.06}\log n)$ original integers with surplus at least $n^{0.06}$. Stop at the first total exceeding $R$. There is ample supply, and accumulated surplus $\gg R/\log n$ exceeds the overshoot, allowing arbitrary padding to exactly $R$ primes as required.
