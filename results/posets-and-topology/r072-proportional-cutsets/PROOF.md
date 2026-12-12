# A proportional cutset with order $1/n$ on every level

Haines and Shahriari, [On the f-vectors of Cutsets in the Boolean Lattice](https://doi.org/10.1006/jcta.2000.3066), [Conjecture 2 in the authors' version](https://pages.pomona.edu/~sshahriari/papers/percent2.ps), ask whether $\alpha(n)=O(1/n)$. Here $\alpha(n)$ is the least $\alpha$ admitting a cutset with at most $\alpha\binom nk$ members of each rank $0<k<n$ and omitting both endpoints. This is equivalent to their prescribed floor sizes by padding. A cutset must meet every maximal chain.

We prove
$$
          \frac1{n-1}\le\alpha(n)\le\frac{18}{n}
$$
for sufficiently large $n$. See also the [limiting constant](constant.md). The lower bound is the union bound on a random chain. For the upper bound we use the same increasing colex initial segments of blocked sets as in the [uniform cutset problem](../r041-boolean-cutset-thresholds/PROOF.md). Here the key point is an additive estimate for a single step on the middle ranks.

Let $n/3\le k<k+1\le2n/3$. Let $B$ be an initial colex segment at rank $k$, and let $B^+$ be all $(k+1)$-sets every one of whose $k$-subsets is in $B$. Then $B^+$ is an initial colex segment, because its membership is tested by deleting the smallest element, giving the last face in colex order. Moreover
$$
        \frac{|B^+|}{\binom n{k+1}}\ge
        \frac{|B|}{\binom nk}-\frac{13}n.
$$
Assume $B$ is nonempty and let $T$ be its last set. Take a uniform $(k+1)$-set $A$ and delete a uniformly chosen member $X$ to get a uniform $k$-set. Compare indicator strings starting with the largest coordinate. The only possible loss occurs if $A\setminus\{X\}\le T$ but $A\setminus\{\min A\}>T$. If $X$ is at string position $i$, all earlier positions agree with $T$ and with $A$, since both deleted sets agree there and lie on opposite sides of the comparison.

Put $b=\lfloor n/12\rfloor$. The probability that the first $j$ positions of $A$ agree with $T$ is at most $(3/4)^j$ for $j\le b$. At each exposure the conditional probability of the specified bit is at most $(2n/3)/(n-b)\le3/4$. Given $A$ the chance that $X$ is at any particular position is at most $1/(k+1)$. Thus the loss is at most
$$
      \frac{1}{k+1}\sum_{i=1}^{b}(3/4)^{i-1}+(3/4)^b\le13/n
$$
for large $n$.

Start at rank $\lceil n/3\rceil$ with no blocked sets, and proceed to rank $\lfloor2n/3\rfloor$. At each rank block the initial segment inherited from the preceding rank by the operation $B\mapsto B^+$, then put the next $\lfloor18\binom nk/n\rfloor$ sets into the cutset, or all remaining sets if fewer. The blocked sets are exactly those with no chain from the starting rank avoiding the cutset. Until an entire rank is blocked the blocked fraction increases by at least $4/n$ per rank, since rounding costs at most $1/n$. There are more than $n/4$ ranks available. Thus an entire rank becomes blocked and the resulting family meets all maximal chains.
