# Equality in the order-four Erdős–Lovász maximum

**Theorem (computer-assisted).** Up to relabeling of their supports, exactly two intersecting four-uniform families have size 42 and covering number four. Both live on ten points. On any fixed set of ten labeled points the number is $176400$.

This is a supplement to [*The order-four Erdős–Lovász maximum is 42*](frankl-four.md), using its notation and upper bound. Nonuniqueness is **not** new: the existence of at least two nonisomorphic examples is credited to [Majumder–Mukherjee](https://www.sciencedirect.com/science/article/pii/S0097316518300165) in [Frankl–Tokushige, §7.3](https://www.renyi.hu/~pfrankl/F_T_Invitation.pdf#page=23). The point of the supplement is exhaustiveness.

## 1. Models

* $F$ is the [Frankl–Ota–Tokushige](https://www.renyi.hu/~pfrankl/j79.pdf#page=5) family described in the main proof. Take three triples $A_i$ indexed cyclically with a marked pair $P_i\subset A_i$. Use the six edges $A_i+\{x\}$ with $x\in P_{i+1}$, and all their triple covers extended by a common new point.
* $M$ is [Majumder–Mukherjee, Example 1.3, p. 44](https://doi.org/10.1016/j.jcta.2018.02.001). It uses three disjoint sets $X,Y,Z$ of sizes $3,3,4$ and a marked pair $D\subset Z$. Their $X_0,X_1$ are our $Y,Z$, the two distinguished points of $X_1$ comprise $D$, and their auxiliary triangle is on $X$. Put $B=\{D\}\cup\{\{y,z\}:y\in Y,\ z\in Z\}$. Take all 39 unions of a pair in $X$ and a pair in $B$, plus $Z$ and the two edges $Y+\{d\}$ with $d\in D$. This is intersecting since pairs in $X$ meet, each pair of $B$ hits the three extra edges, and these meet pairwise. The extra edges have no common point, so a three-cover could use at most one point of $X$. It would therefore need to cover $B$, impossible: the only three-cover of its complete bipartite part is $Y$, which misses $D$.

The maximum point degrees are respectively 36 and 26, so the two are nonisomorphic.

## 2. Reduction to complete pair shadow

Every size-42 family in the theorem is saturated by the main upper bound. If a pair does not lie in an edge, identify it as in §1 of the main proof, preserving size and covering number. Repeat until the pair shadow is complete. If the result is isomorphic to $F$ or $M$, no identification could have occurred, for the following reason.

At the last identification, consider the triples obtained by removing the merged vertex from each edge containing it. These fall into two nonempty classes according to the preimage of that vertex. Every triple in one class meets every triple in the other, since the original family was intersecting. But for either model, at **every** vertex, the graph on these triples joining disjoint pairs is connected. The checker verifies this directly by starting at one triple and repeatedly including all neighbors.

## 3. Complete-shadow check

Use the same finite reduction as in the main proof, with target now 42 instead of 43. The point degree lower bound still gives $\Delta\ge12$ since $\binom N2\le6m$ and $(m-1)/4+1=11.25$. The proof that $P\ge4$ is unchanged ($6\cdot42>3\binom{13}2$); the star bound 41 still suffices. For $k=2$ the numerical necessary condition (1) now uses $m=42$.

There is just one extra search at each leaf which has met every positive requirement but is not excluded by the size bound. While an allowed triple $t$ on the first side still has a disjoint opponent on the second, split into the following alternatives:

1. delete $t$;
2. retain $t$ and delete **all** its opponents.

Retained triples have no further conflicts. Thus these alternatives exhaust all possible cross-intersecting selections. They may keep some infeasible possibilities since we do not recheck all constraints. Stop any branch falling below size 42. Each remaining conflict-free branch is checked to have maximum available size exactly 42 and support size ten. Hence any size-42 solution on it must use every remaining triple and all the fixed edges. The checker verifies an explicit isomorphism by searching bijections preserving point degrees and comparing the resulting edge sets. It raises an error on any unrecognized branch.

Running the [equality checker](frankl-four-equality-checker.py) (`python3 frankl-four-equality-checker.py`, Python 3.10 or later) gives the following. After the five columns from the main proof the last four count final searches invoked, total nodes of those searches, and leaves recognized as $F$ and $M$ respectively. These are counts of search paths, not counts of isomorphism types.

```text
4 183 3681 1942 578189 13 863 12 1
3 412 2172105 214363 5019897 13 681 6 7
2 48 857673 1416 180792 0 0 0 0
```

This proves the classification by §2.

## 4. Labels

In $F$ the added point is determined by degree 36. Among the six edges avoiding it, the three size-three pairwise intersections recover the triples $A_i$. Their tails determine the directed three-cycle and the three marked pairs. Thus the automorphism group has order $3\cdot2^3=24$, by rotations and independent swaps within the marked pairs.

In $M$ the degrees are 26 on $X$, 10 on $Z\setminus D$ and 14 elsewhere. The unique edge through both degree-10 points avoiding $X$ is $Z$, so $D$ and $Y$ are recovered. Independent permutations within $X,Y,D,Z\setminus D$ give the entire group of order $(3!)^2(2!)^2=144$. Orbit-stabilizer gives $10!(1/24+1/144)=176400$ labeled systems.
