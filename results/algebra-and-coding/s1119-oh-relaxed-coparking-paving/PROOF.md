# Compatibility of relaxed coparking fibres on paving matroids, and a supersolvable separation

We use [SuHo Oh, *Relaxed coparking functions and Stanley's conjecture for matroid h-vectors*, arXiv:2609.17446v2](https://arxiv.org/pdf/2609.17446v2), especially Definitions 4.1, 4.3, 4.6 and 4.9, and Question 7.3. We answer the latter affirmatively: **every basis of every finite paving matroid carries a fibre system**. In fact *any independent choices* of the required local pure multicomplexes, on the indicated variables, are compatible. That the independence $h$-vector of a paving matroid itself is a pure O-sequence was proved by [Merino–Noble–Ramírez-Ibáñez–Villarroel-Flores, Corollary 3.9](https://arxiv.org/pdf/1008.2031#page=9); we use their theorem for local minors. Our assertion here is the stronger compatibility statement in Oh's model, not a new paving case of Stanley's conjecture.

Conversely, an all-bases certificate is not available even for some highly symmetric supersolvable matroids. **No basis of $\mathrm{PG}(r-1,q)$ carries such a system when $r\ge11$ and $q$ is any prime power.** This uses Oh's own fixed-tree obstruction. It separates [the supersolvable theorem](../s0497-stanley-supersolvable-matroids/PROOF.md) from the direct application of Oh's Theorem 4.10 to the given matroid and any one of its bases, not from all possible reductions to that theorem.

## 1. Notation and compatibility

Fix a basis $B$ of $M$ of rank $r$. For $i\in E\setminus B$ let $C_i$ be its fundamental circuit; it contains $i$ and no other nonbasis point. For a nonempty stratum $\sigma\subseteq E\setminus B$, let $A_\sigma=\bigcup_{i\in\sigma} C_i$, and $U_\sigma$ its unique union (elements occurring in exactly one of these circuits). The baseline is $b_\sigma(i)=|U_\sigma\cap C_i|$. A stratum is dead when $U_\sigma$ is independent, live otherwise. At each dead stratum the desired fibre $\mathcal F(\sigma)$ is a pure multicomplex on the variables indexed by $\sigma$ with degree distribution the independence $h$-vector of $K_\sigma=(M|A_\sigma)/U_\sigma$.

Oh's Definition 4.6(ii) additionally requires: for every exponent vector $m\in\mathcal F(\sigma)$, and each nonempty proper $\tau\subsetneq\sigma$ with $(b_\sigma+m)|_\tau\ge b_\tau$ coordinatewise (it can be fired), the stratum $\tau$ is dead and $m'=(b_\sigma+m)|_\tau-b_\tau$ belongs to $\mathcal F(\tau)$. The whole stratum $\sigma$ fires with offset $m$ itself; no stratum outside it can fire from $b_\sigma+m$ padded by zero, because each $b_\tau(i)\ge1$. The empty set is not a stratum under Definition 4.1; if given the trivial fibre its empty restriction condition is automatic.

## 2. Paving provides all the fibres

Suppose every circuit has size at least $r$. Each $K_\sigma$ is coloopless because its restriction before contraction is a union of circuits and contracting an independent set does not create coloops. It has rank $k_\sigma=r(A_\sigma)-|U_\sigma|$ and corank $|\sigma|$: the basis elements used in $A_\sigma$ form a basis of that restriction, and contraction here is by an independent set. It is paving: any circuit in the contraction together with $U_\sigma$ contains a circuit of $M$, so has size at least $r-|U_\sigma|\ge k_\sigma$. Its $h$-vector has degree $k_\sigma$ by colooplessness (also Oh, Lemma 4.4).

Pure local realizations exist by the paving theorem. Moreover on the $|\sigma|$ indicated variables **each such realization contains every monomial of degree less than $k_\sigma$**. Indeed the numbers of independent sets of sizes less than $k_\sigma$ agree with those of the uniform matroid on $k_\sigma+|\sigma|$ points. Thus those $h$-coefficients agree with the corresponding coefficients of $(1-z)^{-|\sigma|}$ by the usual independence $h$-transform. For $k_\sigma\ge2$ there are exactly $|\sigma|$ degree-one monomials, so the variables can be named as required. For $k_\sigma=1$ the degree-one count is at most $|\sigma|$ even if there are loops; the only lower monomial needed is $1$. For $k_\sigma=0$ take $\{1\}$.

## 3. Automatic strict drop at proper firings

For every nonempty proper $\tau\subsetneq\sigma$ we have
$$
          |U_\sigma\setminus U_\tau|>r(A_\sigma)-r(A_\tau).        \tag{1}
$$
In fact the rank difference counts newly used basis elements. Each $C_i$ contains at least $r-1$ basis elements, so the difference is at most one. All of $\sigma\setminus\tau$ lie in $U_\sigma\setminus U_\tau$. If there is only one new nonbasis point and one new basis element, that basis element occurs in just the one new circuit and contributes an additional element on the left. This proves (1).

Suppose $\tau$ can be fired from $b_\sigma+m$ as above. Summing the baseline differences gives
$$
 \sum_{i\in\tau}(b_\tau(i)-b_\sigma(i))=|U_\tau\setminus U_\sigma|,
$$
since a uniquely owned element of $\sigma$ in a circuit of $\tau$ remains uniquely owned there. The residual degree therefore satisfies
$$
 \begin{aligned}
 |m'|&\le |m|-|U_\tau\setminus U_\sigma|\\
      &\le r(A_\sigma)-|U_\tau|-|U_\sigma\setminus U_\tau|\\
      &< r(A_\tau)-|U_\tau| .
 \end{aligned}
$$
A live $\tau$ would have $|U_\tau|\ge r$ by paving, impossible since $|m'|\ge0$. At a dead $\tau$ the last quantity is precisely $k_\tau$; consequently the residual belongs to every allowed fibre by §2. This verifies all proper firing conditions simultaneously.

The class has nonuniform nongraphic members in unbounded rank: for each $r\ge3$ take all $r$-subsets on $r+3$ points except one as bases. Basis exchange holds because at most one exchange target is excluded, and when there is only one candidate it is the second basis itself. Every smaller set extends, so the matroid is paving. Deleting any point of the excluded set yields $U_{r,r+2}$, which has a $U_{2,4}$ minor and is thus not binary; graphic matroids are binary. This gives the requested scope beyond uniform matroids in [Oh, Question 7.3](https://arxiv.org/pdf/2609.17446v2#page=43).

## 4. Opposite example: all bases fail in large projective geometries

Oh's first paragraph of [§7, pp.42–43](https://arxiv.org/pdf/2609.17446v2#page=42) gives a graph $G_4$ with the following marked spanning tree. The root is joined to three hubs, and eight leaves are attached in order to hubs $1,2,3,1,2,3,1,2$. The seven non-tree edges $e_1,\dots,e_7$ join consecutive leaves. For this tree there is no fibre system. Here is a compact check using the same obstruction.

For the full stratum $S=\{1,\ldots,7\}$ the unique union consists of the seven path edges and the two terminal leaf spokes. It is a forest of size nine; its contraction in the union of the fundamental circuits leaves a rank-two triangle with parallel multiplicities $2,2,1$ and four loops. Thus $h(K_S)=(1,3,4)$ (five nonloops and eight independent pairs). The following live proper strata have baseline excesses as indicated; strings denote subsets of edge indices.
$$
\begin{array}{c|c}
 \tau & \text{monomial of } b_\tau-b_S|_\tau\\ \hline
 234567 & x_2\\
 123 & x_3\\
 567 & x_5\\
 123456 & x_6\\
 14567 & x_1x_4\\
 17 & x_1x_7\\
 12347 & x_4x_7
\end{array}
$$
For verification $C_i$ consists of $e_i$, both leaf spokes at its ends, and the two root-to-hub edges to their respective hubs. In each of the first four rows the selected path has endpoints at leaves of the same hub; its terminal spokes close a cycle. In the last three rows two disjoint paths each have endpoints of hub types 1 and 2, yielding two internally disjoint hub-to-hub paths in the unique union. Counting uniquely owned edges in the listed circuits gives the excess column. Thus no offset divisible by a displayed monomial is allowed at $S$, leaving only $x_1^2,x_4^2,x_7^2$ in degree two instead of the four required.

For any prime power $q$ represent this simple graphic matroid by oriented incidence columns over $\mathbb F_q$ with one row deleted (forest columns are independent by leaf elimination, cycles dependent). Map its tree basis to the first eleven coordinate lines of $\mathbb F_q^r$, padding by zeros for $r>11$. This realizes the marked configuration as a restriction of $\mathrm{PG}(r-1,q)$, with the full coordinate basis extending the tree. Each of the seven marked nonbasis points has the same fundamental circuit relative to the full basis, by uniqueness. For every subset of these seven points its $A_\sigma,U_\sigma,b_\sigma$, live or dead status, and dead node are therefore unchanged. A fibre system for the ambient basis would restrict to one for exactly these strata, contrary to the obstruction; Definition 4.6 uses only sub-strata. All projective bases are equivalent by a linear automorphism. This proves the claimed all-bases failure. Projective geometries are supersolvable since every flat is modular by linear dimension addition.

The use of a marked restriction and projective basis transitivity already occurs for a different obstruction in [Peng–Wu, *Stanley's Pure O-Sequence Conjecture for All Finite Rank-Five Matroids*, §4](https://hexagonmath.org/pdf/2612.01255v1#page=10), which notes the saturation of $\mathrm{PG}(4,2^k)$ via its marked binary $R_8$. Their example extends to higher rank in characteristic two by the same padding. The field-independent separation here instead uses Oh's graphic example. No priority claim is made for marked restrictions, or for nonexistence of a good basis in characteristic two.
