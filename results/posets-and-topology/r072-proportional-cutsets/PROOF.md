# A proportional cutset with order $1/n$ on every level

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r072.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Haines and Shahriari, [On the f-vectors of Cutsets in the Boolean Lattice](https://doi.org/10.1006/jcta.2000.3066), [Conjecture 2 in the authors' version](https://www.academia.edu/101516323/On_the_f_vectors_of_Cutsets_in_the_Boolean_Lattice), ask whether $\alpha(n)=O(1/n)$. Here $\alpha(n)$ is the least $\alpha$ admitting a cutset with at most $\alpha\binom nk$ members of each rank $0<k<n$ and omitting both endpoints. This is equivalent to their prescribed floor sizes by padding. A cutset must meet every maximal chain.

We prove
$$
          \frac1{n-1}\le\alpha(n)\le\frac{18}{n}
$$
for sufficiently large $n$. See also the [limiting constant](constant.md). The lower bound is the union bound on a random chain. For the upper bound we use the same increasing colex initial segments of blocked sets as in the [uniform cutset problem](../r041-boolean-cutset-thresholds/PROOF.md). Here the key point is an additive estimate for a single step on the middle ranks.

## Prior work and scope

[Haines and Shahriari, Theorem 1](https://www.academia.edu/101516323/On_the_f_vectors_of_Cutsets_in_the_Boolean_Lattice) give an upper bound $3/(2\log\lceil n/2\rceil)$. Their Theorem 3 uses full ranks on increasing initial subuniverses. The [canonical colex criterion](https://arxiv.org/pdf/1512.02973#page=3) for a prescribed profile is also earlier work. The argument below controls the loss for arbitrary initial segments; the [companion proof](constant.md) obtains the asymptotic $\alpha(n)\sim c_*/n$ by identifying the drift of that same operation. Only the order bound is asked for in Conjecture 2.

**Priority caveat.** The [publisher abstract of Shahriari's 2002 survey](https://www.sciencedirect.com/science/article/abs/pii/S1571065304001039) mentions cutset rank profiles but states no order estimate. Its full text has not been verified, so priority remains unresolved.

## The middle-rank estimate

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
