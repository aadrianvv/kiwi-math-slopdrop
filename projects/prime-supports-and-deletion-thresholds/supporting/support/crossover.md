# The crossover at the cube-root prime count

Write $A=\pi(n^{1/3})$, $S=\pi(\sqrt n)$, $z=t/A$, $t=k-\pi(n)$. Uniformly for $z\to\infty$ with $z\le n^{2/15}$, we obtain
$$
 \boxed{\displaystyle
 S z^{-9/4}\ll f(\pi(n)+t,n)
       \ll S z^{-9/4}\log z.}                             \tag{1}
$$
In particular
$$
 \frac{\log(S/f(\pi(n)+t,n))}{\log(t/A)}\longrightarrow\frac94
$$
in this range, even when $t/A$ diverges arbitrarily slowly. The proof uses the weighted graph lemma in [the threshold argument](threshold.md) and the graph reduction of [the main proof](../../p16a-prime-supports.md). The former is essential here because it costs a logarithm of the *ratio of excesses*.

## Lower bound

Use the main chain construction with $P=C n^{1/3} z$. The private prime pool in $(P/2,P]$ is large enough by the prime number theorem for a fixed sufficiently large $C$. The pool of primes below $\sqrt{n/P}$ has size $N\asymp A z^{-1/2}$, and $m=N+t\asymp Az$. In particular $P=o(\sqrt n)$, $N^3/m\gg (Az^{-5/4})^2\to\infty$, and the main union bound yields a family requiring $\gg(N^3/m)^{1/2}$ complete chains for positive excess. Each chain has $\asymp S/m$ private internal vertices, giving the first inequality of (1).

## Thinning with a moving cutoff

Put
$$
 D=\log z,\qquad \rho=\log_z(n^{1/3})\ge5/2,\qquad
 X=c n^{1/3}z,\qquad Z=n^{1/3} z^{4/5}.
$$
Here $c>0$ is a sufficiently small absolute constant. Measure a prime by $y=\log(p/n^{1/3})$. For $-5D/4\le y\le D$ the number of primes up to $n^{1/3}e^y$ is $\asymp A e^y$ uniformly. Define
$$
 b_0=-D+B,\qquad b_1=-5D/4+B,\qquad M_i=A e^{b_i}
$$
for a sufficiently large absolute constant $B$, chosen after $c$. All arguments are for sufficiently large $z$.

Consider at least $\nu t$ labels (sets of primes, repetitions between labels allowed) whose primes are all at most $X$, for a small fixed absolute $\nu>0$ specified by the application. In case 0 each label has prime product at most $n$. In case 1 each label is a union of two sets, each having prime product at most $n/X$. In case $i$ we claim there are $O(M_iD)$ labels with excess at least $M_i$ over the size of their prime union.

Put $b=b_i$, $M=M_i$. Reserve all primes of size at most $b$ (that is, primes at most $n^{1/3}e^b$), costing $O(M)$ vertices. If at least $\nu t/2$ labels have at most two nonreserved primes, use these labels directly as ordinary graph edges, with dummy vertices for missing endpoints. There are at most $\pi(X)+2=O(ct)+2$ vertices. Choose $c$ small enough compared with $\nu$ to ensure at least twice as many edges as vertices. The extraction argument at the end of this section handles this case.

### Preliminary pairing at the largest primes

Otherwise consider only labels with at least three nonreserved primes. Each has at most one prime above $Z$. Indeed, in case 0 two such primes and one more nonreserved would have product above $n$. In case 1 each constituent containing a prime above $Z$ can contain no other nonreserved prime, by the bound $n/X$, so again there cannot be two.

We can assume $\gg t$ labels with every prime at most $Z$. To see this, if necessary take at least $\nu t/4$ labels with a prime above $Z$ and pair them disjointly at that prime. This gives $\gg t$ pairs since $\pi(X)=O(ct)$ and $c$ is sufficiently small. Replace each pair by the union of its nonreserved supports after removing the shared prime. In case 1 the result is still the union of two sets each of prime product at most $n/X$. In case 0 the result is now of type $0'$, the union of two sets each of prime product at most $n/Z$, and we still use cutoff $b_0$. Upon lifting, each new label becomes two original labels at a cost of at most one more nonreserved prime. If a positive fraction now has at most two nonreserved primes, use the direct graph argument with $\pi(Z)=o(t)$ vertices. Thus it remains to consider $\gg t$ labels of one fixed type $0,0',1$, with all nonreserved primes at most $Z$, and each with at least three such primes.

### Summing the profiles

For each label put the nonreserved prime sizes in decreasing order and round up to integers $y_1\ge\dots\ge y_r$. There are at most eight entries because the prime cutoff is at least $n^{1/6}$ and the label product at most $n^{4/3}$. Put
$$
 F=\sum_{j=3}^r(y_j-b),\qquad
 E=(y_1+y_2)/2+F-D.
$$
Summing over all possible rounded profiles in the fixed type, we have
$$
                       \sum e^E\ll_c e^{-B}+o(1).                   \tag{2}
$$
Here and below the $o(1)$ is as $z\to\infty$ with constants fixed.

Write $V=\sum y_j$. By averaging,
$$
 E\le (1-1/r)V-(r-2)b-D.
$$
In type 0, $V\le(3-r)\rho D+O(1)$, so this gives $E\le-D/10+O(1)$ for $r\ge4$. In types $0',1$, put $u=4/5,1$, respectively. Then
$$
 V\le ((4-r)\rho-2u)D+O_c(1).
$$
At four entries the averaging bound is at most $-D/5+O_c(1)$ for type $0'$, and at most $O_c(1)-2B$ for type 1. For five or more entries in either type it is at most $-D/10+O_c(1)$ since $\rho\ge5/2$. At three entries in these two types, some two arise from the same constituent, so $y_2+y_3\le-uD+O_c(1)$. Using $y_1\le4D/5+1$ gives
$$
 E\le (2/5-3u/4-1)D-b+O_c(1)\le-D/10+O_c(1).
$$
All terms with this linear saving sum to $o(1)$, since there are $O((1+D)^8)$ profiles.

In the two remaining cases, type 0 at three and type 1 at four, set $V_*=0,-2D$, respectively. Thus $V\le V_*+O_c(1)$. The exact identity
$$
 E=(1-1/r)V-(r-2)b-D-\big((y_1+y_2)/2-V/r\big)
$$
shows
$$
 E\le O_c(1)-B-\tfrac12|V-V_*|-\tfrac16(y_1-y_r).
$$
Indeed the final bracket in the identity is at least one sixth the range for three or four ordered entries. At fixed integer sum and range $j$ the number of profiles is $O((1+j)^4)$, since differences from the minimum determine all entries once the sum is known. Geometric summation proves (2).

### Extraction

By (2), and also
$$
 \sum A e^{y_1}\ll (1+D)^8 A z^{4/5}=o(t),
$$
some profile has multiplicity $m$ satisfying both
$$
 m\ge C_0 A e^{y_1},\qquad m e^{-F}\ge C_0 A e^{(y_1+y_2)/2},
$$
with any desired large absolute $C_0$, by first fixing $B$ sufficiently large. Indeed the sum of the two lower thresholds for $m$ over all profiles is less than the number of labels.

For this profile, at each position $j\ge3$ independently include each prime in its rounded bin with probability $e^{b-y_j}$, adding selected sets to the reservoir. Its size, including the initially reserved primes and dummy vertices, is $O(M)$ except with probability $\exp(-\Omega(M))$, by Chernoff. A label survives if every such later position is selected, with probability $p=e^{-F}$. At least half the labels have degree at their first endpoint $\gg m/(Ae^{y_1})$. Pair survivors disjointly at each first endpoint as in the main Harris argument. The expected number of pairs is at least
$$
 \gg mp\min(1,mp/(Ae^{y_1}))\gg C_0 A e^{y_2}.
$$
There are only $O(Ae^{y_2})$ second endpoints. Thus we obtain a graph with at least twice as many edges as vertices, and with arbitrarily large constant times $M$ edges, since $y_2\ge b$. We may truncate to $O(t)$ labels before grouping, so the exceptional reservoir event costs $o(1)$ edges in expectation.

Here and in the direct graph cases, prune leaves and isolated vertices and discard pure cycle components. This does not reduce excess; the remaining number of edges is at most twice the excess. Apply the weighted graph lemma with $a=\lceil M\rceil+|\mathrm{reservoir}|$, choosing $C_0$ large enough for the required factor of 20. This gives excess at least $a$ at a cost $O(M\log(2+t/M))=O(MD)$ edges. Each pairing lifts one label to two at the cost of at most one nonreserved prime. After paying for the reservoir this proves the claim.

## From labels to integers

Choose the absolute constant $\nu$ small enough for both applications below. The terminal forest gives an absolute positive proportion of $t$ objects independently of $c$, so this can be done before choosing $c$. Call primes above $X$ large. If $t/2$ or more integers have none, case 0 gives the desired witness at cost $O(M_0D)$. Otherwise form the graph on large primes with terminals as in the main proof. Since $X^3>n$ there are at most two large prime factors per integer. The number of ordinary edges plus terminals minus vertices is at least $t/2$. The other prime factors on each ordinary edge are at most
$$
                   n/X^2=c^{-2}n^{1/3} z^{-2},
$$
so the total number of possible such primes is $O(Az^{-2})=o(M_1)$ by the prime number theorem, as $n/X^2\ge n^{1/15}$.

If the positive ordinary component excesses sum to at least $t/4$, select an ordinary graph of excess $\lfloor t/4\rfloor$ by taking spanning unicyclic subgraphs and adding edges, and prune as in the threshold argument. It has $O(S)$ edges since primes above $\sqrt n$ are independent. The weighted graph lemma with $a=\lceil M_1\rceil$ gives excess at least $M_1$ using $O((S/t) M_1 D)$ integers. The other primes cost $o(M_1)$.

In the remaining case use the terminal decomposition from the main proof. It produces $\gg t$ edge-disjoint objects each costing $O(S/t)$ integers, by counting the primes at most $\sqrt n$ as $S$ in the forest argument. Each object has one more integer than large vertices. The union of the non-large supports on its at most two terminal edges is a label of case 1. Apply that case, lift the objects and include the $o(M_1)$ possible other primes on ordinary edges. This again uses $O((S/t) M_1 D)$ integers with surplus $\gg M_1$.

Here $M_0\ll(S/t)M_1$ since $A z^{5/4}\ll S$. Thus in every case the cost is
$$
 O((S/t) M_1 D)=O(S z^{-9/4}D)
$$
with surplus at least $n^{1/7}$ for large $n$, since $M_1\gg n^{1/6}/\log n$.

## Prescribing a common size

Put $R=\lceil C S z^{-9/4}D\rceil$ for a sufficiently large absolute $C$, which is at least $n^{1/6}$ for large $n$ and $o(S)$. Include all primes up to $n^{1/10}$ in the witness and pad to exactly $R$ primes using occurring primes above $n^{9/10}$ if there are at least $R$ of them. The cofactors are already supported. Otherwise only $o(n/\log n)$ distinct primes above $\sqrt n$ occur. The pairing operation of the main proof at those primes leaves $\gg n/\log n$ disjoint labels of prime product at most $n$, with primes at most $\sqrt n$. Apply the main fixed-exponent thinning lemma repeatedly to unused labels with parameter $\theta=0.95$, $b=0.06>D(0.95)$, where here $D(\theta)$ is the function from the main theorem. Each step obtains $O(n^{0.06}\log n)$ original integers with surplus at least $n^{0.06}$. Stop at the first total exceeding $R$. There is ample supply, and accumulated surplus $\gg R/\log n$ exceeds the overshoot, allowing arbitrary padding to exactly $R$ primes as required.
