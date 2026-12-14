# Finite-variable minimality is coNP-complete

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Scott Weinstein's first question in §4.1 of the Luminy 1995 list [1] concerns the least size in a finite-variable equivalence class. Write $A\equiv_k B$ if $A,B$ satisfy the same first-order sentences using at most $k$ distinct variable names, with equality and **without counting**. Quantifier depth is unrestricted. A finite structure $A$ is $k$-small if there is no smaller structure $B\equiv_k A$. The competing $B$ need not be a substructure.

**Theorem.** For every fixed $k\ge3$, deciding $k$-smallness is coNP-complete under polynomial-time many-one reductions. Hardness already holds for a fixed finite relational vocabulary of maximum arity $k$, depending only on $k$.

We prove the stronger size identity behind the reduction. From a bounded-degree graph $G$ and any given vertex cover $S$, we produce a structure $A_S$ of size $b(G)+3|S|$. All these structures for the same graph are $k$-variable equivalent, and the least size in their common equivalence class is exactly $b(G)+3\tau(G)$, where $\tau(G)$ is the minimum vertex cover size.

The key is a one-element jump in a cell size. At their baseline sizes two endpoint cells cannot both satisfy opposing density constraints on a binary matrix. Increasing either cell by one makes the constraints feasible. Extra relations of arity $k$ enforce lower bounds on rows and columns. Their complete spectra along every active coordinate let the duplicator conceal the difference between the two sizes. Two clones per element make the spectra possible in the direction opposite to the one being constrained.

## 1. The source problem

It is NP-hard to decide whether a given vertex cover of a graph of maximum degree five admits a strictly smaller cover. Here is a direct reduction from 3-SAT.

Adjoin a variable $u$ to a 3-CNF, append the literal $u$ to each clause, and add the unit clause $\neg u$. Replace each occurrence of a variable by a fresh copy retaining the sign. For the copies $x_1,\ldots,x_t$ of each variable with $t\ge2$ add the cyclic implications $x_i\to x_{i+1}$, with indices modulo $t$. All copies must agree in a satisfying assignment, so satisfiability is unchanged. Each variable now occurs at most three times and clauses have length at most four. The all-true assignment satisfies every clause except the unit clause.

Form a graph on literal occurrences. Join any two in the same clause, and any two that are complementary literals of the same copied variable. The maximum degree is at most $3+2=5$. If there are $m$ clauses then an independent set has size at most $m$, with equality exactly when the formula is satisfiable: a choice of one literal per clause without a complementary pair is consistent with an assignment. The known assignment supplies an independent set of size $m-1$ by choosing a true literal in each satisfied clause. Its complement is the required input cover. This proves the claimed hardness.

## 2. A finite family of balanced matrices

Fix $k\ge3$. Give $G$ a proper vertex coloring using six colors numbered $0,\ldots,5$, and a proper edge coloring using nine colors. Greedy coloring suffices, since an edge meets at most eight others. Let $Q$ be a sufficiently large odd constant and put
$$
 q_i=Q+2\operatorname{color}(i),\qquad M=Q+10.
$$
Here $i$ denotes a graph vertex. Orient each edge $ij$ from the smaller $q_i$ to the larger $q_j$, so $q_i<q_j$. A cover $S$ specifies primary cell sizes
$$
 n_i=q_i+{\bf1}_{i\in S}.
$$
For an oriented edge use an $n_i\times n_j$ zero-one matrix $R_{ij}$. Write
$$
 a=(q_j-1)/2,\qquad b=(q_i+1)/2.
$$
Require at least $a$ ones in every row and at least $b$ zeros in every column. For arbitrary cell sizes $n_i,n_j$ these requirements imply
$$
 \frac{a}{n_j}+\frac{b}{n_i}\le1.
 \tag{1}
$$
With both endpoints at baseline the left side equals $1+1/(2q_i)-1/(2q_j)>1$. If $i\in S$ the term $b/n_i$ equals $1/2$ and $a/n_j<1/2$. If only $j\in S$ the sum is $1+1/(2q_i)-1/(q_j+1)<1$, since $q_j+1<2q_i$.

We need two more properties:

* Every column has at least $a/2$ ones and every row at least $b/2$ zeros.
* **Extension property.** For any cell $i$, take at most $k-1$ distinct primary elements from its neighbors' cells, prescribing one bit for each. At least $k$ elements of cell $i$ have exactly the prescribed incidences in the corresponding edge matrices, reading them in their given orientations.

**Matrix lemma.** For all sufficiently large odd $Q$ the matrices for every graph and cover may be obtained from a single finite table. A table entry depends only on the two endpoint colors, their two cover bits (not both zero), and the edge color.

*Proof.* Prepare one independent, initially fair Bernoulli matrix for each possible table entry. Around a fixed cell, all incident matrices are distinct table entries by the edge coloring. Consider every possible star with distinct incident edge colors and compatible endpoint data. There are boundedly many star types, independently of $Q$. For prescribed distinct neighbor elements and $t\le k-1$ prescribed bits, the number of matching elements in the center cell is binomial with parameters $n_i,2^{-t}$: the trials use disjoint entries even for several specified elements in the same neighboring cell. There are $O_k(Q^{k-1})$ choices across all stars and bit patterns. By elementary binomial concentration and a union bound we can require simultaneously that

1. each row and column has its number of zeros within $Q^{2/3}$ of half its length;
2. every such star pattern has at least $2^{-t-1}Q$ matches.

The failure bounds are polynomial factors times $\exp(-\Omega(Q^{1/3}))$ or $\exp(-\Omega_k(Q))$. In particular two distinct rows in any one matrix have at least $Q/8$ columns of each specified two-bit pattern.

Now correct each matrix separately, keeping $o(Q)$ changed entries per row and per column. Put $L=n_i,H=n_j$. First give each column exactly $b$ zeros. Each column requires $O(Q^{2/3})$ flips; do them greedily avoiding rows already used at least $\lceil Q^{3/4}\rceil$ times. At all times only $O(Q^{5/3-3/4})=o(Q)$ rows are excluded and each required bit is present in $\Omega(Q)$ rows of the column being corrected.

Next prescribe a target number of zeros in each row, each either $\lfloor bH/L\rfloor$ or $\lceil bH/L\rceil$, totaling $bH$. These targets differ from $H/2$ by $O(1)$. Each row has discrepancy $O(Q^{3/4})$. Choose a row with excess zeros and one with a deficit, find a column where the two entries are respectively zero and one, and swap them. The original matrix offered at least $Q/8$ candidate columns. Each of the two rows has had only $O(Q^{3/4})$ changes so far, since every swap reduces its discrepancy if involved. Avoid columns used in at least $\lceil Q^{7/8}\rceil$ swaps: at most $O(Q^{7/4-7/8})=o(Q)$ columns are thus excluded. So the swaps can continue until all targets are met.

The resulting row and column changes are $o(Q)$; any fixed star pattern loses at most $(k-1)o(Q)$ matches, leaving at least $k$. Equation (1) gives $bH/L\le H-a$, hence even the rounded-up row target leaves at least $a$ ones. The columns have exactly $b$ zeros. Their $L-b$ ones are at least $a/2$, and the rows' $\lfloor bH/L\rfloor$ or more zeros are at least $b/2$, for large $Q$. This proves all requirements. $\square$

The table can be fixed effectively: search increasing odd $Q$ satisfying the displayed strict size inequalities and $Q>k$, enumerating the finite candidate tables and checking all the required properties over the finitely many stars. The lemma proves termination. This is a constant depending on $k$, not part of the variable input. In particular no random choices or unproved search outcome enter the reduction.

## 3. The structures

Use disjoint unary sorts for tags $T$, primaries $P$, clones $C$, and $k$ dummy cells $Z_1,\ldots,Z_k$. There is one tag per graph vertex, with a binary strict linear order on the tags fixing the vertex indices. A binary owner relation attaches every primary of cell $P_i$ to tag $i$. There are $n_i$ primaries there. A binary parent relation associates exactly two clones to each primary, with each clone attached to its own unique primary. Write $C_i$ for the clones of $P_i$. The directed binary relation $R$ on primaries has entries $R_{ij}$ for oriented edges and is false elsewhere. Each dummy cell has size $M$.

The additional relations below are four families of $k$-ary predicates; a color from $[r]_0=\{0,\ldots,r-1\}$ means precisely the corresponding predicate of the family is true. Use $M$ predicate names per family, never employing unused colors. On all tuples not specified all predicates of that family are false. Tuple sorts have the exact argument order given. Identify the elements of each dummy cell with $[M]_0$ for the construction only.

**Dummy family.** On $(z_1,\ldots,z_k)\in Z_1\times\cdots\times Z_k$ put color $\sum z_j\bmod M$.

**Baseline family.** On $(z_1,\ldots,z_{k-1},x)$ with $z_j\in Z_j$ and $x\in P_i$, put color
$$
 \left(\sum z_j+\ell_i(x)\right)\bmod q_i,
$$
where $\ell_i:P_i\to[q_i]_0$ is any surjection. In both of these families every permitted color is realized when one coordinate varies in its specified cell and all others are fixed.

**Row family.** For each oriented edge $ij$ make a bipartite graph on $C_i,P_j$, joining a clone $c$ to $y$ when its parent $x$ has $R(x,y)=1$. Every clone has degree at least $a$ and each $y$ has degree at least $2(a/2)=a$. Color these edges with $a$ colors so that every color occurs at every vertex.

**Column family.** Likewise make a bipartite graph on $C_j,P_i$, joining a clone $c$ of $y$ to $x$ when $R(x,y)=0$. Both sides have minimum degree at least $b$ by the matrix lemma and doubling. Give its edges $b$ colors so that every vertex sees every color.

The incidence colorings exist in any bipartite graph of minimum degree at least $r$: split each vertex into blocks of $r$ incident edges and possibly a remainder, retaining one full block at least. The split bipartite graph of maximum degree $r$ has a proper $r$-edge-coloring. Indeed one can pad its two sides with isolated vertices to equal size, fill degree deficits by added edges allowing parallel copies, and repeatedly take a perfect matching of the regular bipartite multigraph by Hall's theorem. Each full block sees all $r$ colors, giving the desired coloring after merging back. This also supplies a finite construction.

In each of the last two families the active tuples are
$$
 (z_1,\ldots,z_{k-2},c,p)
$$
with $z_j\in Z_j$ and $cp$ an edge of the corresponding bipartite graph. Put color $(\sum z_j+\ell(c,p))\bmod r$, using that edge coloring and $r=a$ or $b$ respectively. For any one coordinate, keeping the other coordinates fixed on an active tuple, every permitted color can be obtained by varying that coordinate **in its own cell** and keeping the tuple active. For a dummy this uses $M\ge r$; for either nondummy it uses the incidence coloring. On a given set of $k$ distinct elements at most one family and argument order can be active. In particular the row and column families use opposite directions of the oriented cell edge.

This defines $A_S$ over a fixed finite vocabulary. Its size is
$$
 |A_S|=b(G)+3|S|,\qquad
 b(G)=|V(G)|+kM+3\sum_i q_i.
 \tag{2}
$$

## 4. All covers give equivalent structures

Use the ordinary back-and-forth game with $k$ reusable pebbles, without bijective moves. Between $A_S$ and $A_{S'}$ for any two covers of the same graph, the duplicator maintains:

1. Pebbled elements match in sorts, tag indices and cell indices, preserving equality.
2. Count the underlying primary of a pebbled clone as a represented primary, and a pebbled primary as representing itself. The represented primaries match injectively by cell, with every $R$-bit among them preserved. Clones of the same primary match distinct clones when distinct.
3. All $k$-ary predicate values on pebbled tuples agree.

These conditions imply a partial isomorphism: they preserve the ordered tags, ownership, clone parenthood and $R$ as well as the color predicates. They persist under pebble deletion. After removing the moving pebble at most $k-1$ elements remain.

First consider a move completing an active colored tuple on the source side. It uses $k$ distinct pebbled elements, so every retained pebble occurs in that tuple. Its family and cell indices can be matched on the other side. For the dummy or baseline family use the single-coordinate color property of Section 3; at most one represented primary occurs. For a row or column tuple, if a dummy is moving, the clone and the primary are already represented with the same underlying $R$-bit, so activity holds and all colors are available. If a nondummy moves, the only other nondummy is in a *different* cell. Choose an incident element realizing the requested color in the required cell, possible by the incidence coloring. This supplies exactly the required $R$-bit; no other represented primary needs to be considered. In all cases the moving sort is distinct from the retained sorts, and no competing family or argument order can become active on these same elements.

Otherwise use the first two invariants alone. For a repeated element repeat its mate. A tag has a prescribed mate, and a fresh dummy can avoid all previous choices in its cell since $M>k$. For a primary or clone whose underlying primary is already represented, use its mate or an appropriate clone thereof. Both sides have exactly two clones per primary, so the existing partial matches can always be extended when the move calls for a distinct clone. For a new underlying primary in cell $i$, the other represented primaries specify at most $k-1$ required bits in neighboring cells. By the extension property at least $k$ choices realize them; fewer than $k$ represented primaries must be avoided. All other $R$-bits are identically false by the cell indices. Choose a clone of the new primary if requested. No colored tuple can accidentally become active: the activity of every family on any tuple is determined by the sorts, cells and underlying $R$-bits, which we preserved.

The strategy is symmetric and works for arbitrarily many rounds. This yields $A_S\equiv_k A_{S'}$ by the pebble characterization, or directly by induction on formulas: the atomic step is partial isomorphism and a quantifier is a replacement of one pebble.

## 5. No unintended smaller model

Let $B\equiv_k A_S$ be any finite structure in the vocabulary. We spell out the variable budget because the minimum is over **all** equivalent structures, not only those constructed above.

The disjoint sorts, strict linear order of the tags, unique owner of each primary and unique parent of each clone are inherited by formulas using at most three variables. The same holds for the assertion that each primary has at least two distinct clones. In a finite linear order each position is individually definable with two variable names by testing the existence of descending chains from the given tag of length at least $j$ but not $j+1$, starting positions at zero. Such formulas use recursion with alternating variable names; the maximum available length specifies the position. Thus the exact tag count and all cell predicates $P_i(x),C_i(x)$ are available in the argument. For example $P_i(x)$ tests the owner at that position, and $C_i(x)$ tests for a parent satisfying $P_i$. These are unary formulas, not additional signature symbols.

Inserting a unary test with free variable $x$ into a larger formula only needs the original $k$ names: all its bound names can shadow other outer variables **inside that test**, since their values are not needed in it. The same observation will apply to binary tests on clone and primary using a third bound name.

Each dummy sort is nonempty. For any one coordinate, fix the other $k-1$ dummy arguments by universal quantification. The conjunction, over the $M$ dummy colors, of existence of a completing element of the remaining sort is a $k$-variable assertion true in $A_S$. Color exclusivity is also a $k$-variable assertion. Hence each dummy sort in $B$ has size at least $M$. By the same reasoning with $k-1$ dummy arguments and the baseline family, $N_i:=|P_i^B|\ge q_i$ for every $i$.

Fix an oriented edge $ij$ and its values $a,b$. Universally quantify $k-2$ dummy arguments and a clone in $C_i$. In $A_S$ each of the $a$ row colors then has a completing primary in $P_j$. Each completion uses an $R$-neighbor of the clone's parent. This transfers to $B$: the last condition follows, for each color, from the universal implication on that tuple to
$$
 \exists x\bigl(\operatorname{Parent}(c,x)\land R(x,y)\bigr).
$$
Here $c$ is the clone and $y$ the completing primary. The bound $x$ can reuse a dummy name inside the consequent since $k-2\ge1$. With the cell tests included in the antecedent this is still a $k$-variable sentence. Since a primary has a clone, a clone has a unique parent, and distinct colors require distinct completions for fixed other arguments, every row of $P_i^B\times P_j^B$ has at least $a$ ones.

Likewise the column family for a clone of $y\in P_j^B$ has $b$ distinct completions $x\in P_i^B$, with the implication to
$$
 \exists y\bigl(\operatorname{Parent}(c,y)\land\neg R(x,y)\bigr)
$$
using a shadowed name in the same manner. Hence every column has at least $b$ zeros. Counting the two disjoint kinds of entries gives (1) with $N_i,N_j$. The two endpoints cannot both be at baseline.

It follows that $S_B=\{i:N_i>q_i\}$ is a vertex cover. Counting tags, dummy elements and at least two clones per primary gives
$$
 |B|\ge |V(G)|+kM+3\sum_i N_i
      \ge b(G)+3|S_B|\ge b(G)+3\tau(G).
$$
Conversely Section 4 and (2) realize equality by taking any minimum cover. This proves the size identity without assuming any additional structure on $B$.

## 6. Complexity conclusion

For fixed $k$ the table and vocabulary are constants, and the graph, proper colorings, cells and relations are constructed in polynomial time. By Sections 1 and 5 the output $A_S$ has a strictly smaller equivalent structure if and only if the starting formula is satisfiable. This gives coNP-hardness of $k$-smallness.

Its complement is in NP: guess a strictly smaller structure and check $k$-variable equivalence. For clarity, form all paired partial assignments on subsets of the $k$ names. Keep the partial isomorphisms and repeatedly delete a position if a move in either direction replacing any one name has no reply in the retained positions. For fixed $k$ the number of positions and moves per position is polynomial. The empty position survives precisely for equivalence: survival gives the back-and-forth induction used above, while a deleted position is distinguished by a finite formula. For the latter assertion induct on the deletion round, using an atomic discrepancy at the start; for a failing move conjoin the distinguishing formulas against the finitely many candidate replies, negating as necessary to keep the chosen side true, and quantify the moved name. This uses no additional variable names. Thus the test is polynomial and the theorem follows. $\square$

## Context

1. S. Weinstein, [*Three questions*, Luminy 1995, §4.1(1)](https://logic.rwth-aachen.de/Research/AlMoTh/problems.pdf#page=25), in *Problems in Finite Model Theory*, maintained by D. Berwanger and E. Grädel. The theorem concerns the first question, not the separate categoricity problem.
2. M. Grohe, [*Large finite structures with few $L^k$-types*](https://lics.siglog.org/1997/Grohe-Largefinitestructur.html), LICS 1997. The question of recursively bounding the smallest model from an invariant or the number of types differs from testing minimality of an explicitly supplied finite structure.

The proof uses the standard NP-completeness of 3-SAT, elementary binomial concentration and Hall's matching theorem. The fixed table existence argument is probabilistic but unconditional; no finite empirical search is used as evidence for that existence.
