# Arbitrary computable probability profiles in monadic logic on random regular graphs

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

In §4.8.2(1) of the Luminy 1995 problems [1], J. Lynch asks about monadic second-order convergence for random regular graphs. We take $G_{n,d}$ uniform on labeled simple $d$-regular graphs on $[n]$, with $d$ fixed, $n>d$ and $nd$ even. We use **vertex-set** monadic second-order logic ($\mathrm{MSO}_1$), in the plain adjacency language, without edge variables, order, arithmetic or counting quantifiers.

## 1. Statement

Write $p_n(\phi)=\Pr(G_{n,d}\models\phi)$. An admissible progression means the intersection of an arithmetic progression of positive step with the admissible orders $n$, provided this intersection is infinite.

**Theorem.** For $d=0,1,2$ every $\mathrm{MSO}_1$ sentence has a limiting probability. For each fixed $d\ge3$ the following holds:

* For every computable sequence of rationals $(q_s)_{s\ge1}$ in $[0,1]$ one can effectively construct a single sentence $\phi$ such that
$$
 p_n(\phi)=q_{s(n)}+o(1),
 \tag{1}
$$
where $s(n)$ is an eventually defined nondecreasing integer sequence tending to infinity. Every sufficiently large stage $s$ occurs on an interval of consecutive integer orders whose length tends to infinity, before the admissibility restriction.
* Consequently the possible sets of subsequential limits are **exactly** those of computable rational sequences in $[0,1]$. Each such set is realized by one sentence simultaneously on every admissible progression. In particular one sentence has all of $[0,1]$ as its subsequential limit set on every such progression.
* The possible limits of convergent probability sequences are exactly the limits of computable convergent rational sequences in $[0,1]$, without a required computable modulus. The set of sentences whose probabilities converge is $\Pi^0_3$-complete under computable many-one reductions. The same holds on any fixed admissible progression.

A modular obstruction alone would be easy: on connected graphs of bounded degree, monadic logic can count the order modulo four via an ordered spanning tree. The point here is exact unbounded equicardinality and the resulting freedom to prescribe probabilities, not merely a parity counterexample. There is no assertion that (1) can reproduce arbitrary computable sequences at their original speed.

## 2. Bounded flows define equicardinality

Let $G$ have maximum degree at most $d$ and satisfy, for some fixed $h>0$,
$$
 |\partial U|\ge h\min(|U|,|V(G)\setminus U|) \qquad(U\subseteq V(G)),
 \tag{2}
$$
where $\partial U$ is the edge cut. We first work deterministically. Put $B=\lceil 1/h\rceil$.

**Lemma.** On this class, for arbitrary vertex sets $X,Y$, the test $|X|=|Y|$ is definable even by existential monadic second-order quantifiers followed by a first-order formula.

*Proof.* Require an antisymmetric integer labeling $f(u,v)=-f(v,u)$ of the oriented adjacencies, with values in $[-B,B]$ and
$$
 \sum_{v\sim u} f(u,v)={\bf1}_X(u)-{\bf1}_Y(u)=:b(u).
 \tag{3}
$$
Summing proves necessity. Conversely suppose $|X|=|Y|$. Then
$$
 \left|\sum_{u\in U}b(u)\right|
 \le\min(|U|,|V(G)\setminus U|)\le B|\partial U|.
$$
Replace each edge by two opposite arcs of capacity $B$. Add a source sending a unit-capacity arc to each vertex of $X\setminus Y$ and a sink receiving a unit-capacity arc from each vertex of $Y\setminus X$. A cut with $U$ on the source side among the old vertices has capacity
$$
 |X\setminus Y|-\sum_{u\in U}b(u)+B|\partial U|\ge |X\setminus Y|.
$$
The integral max-flow min-cut theorem gives a flow saturating all source and sink arcs. Subtract the reverse flow on every adjacency to obtain (3).

For the syntax, existentially color the square of $G$ properly using $d^2+1$ vertex sets partitioning the vertices. This is possible greedily and first-order checkable. Each vertex has neighbors of pairwise distinct colors. For each neighbor color $i$ and each $a\in[-B,B]\cap\mathbb Z$ use a unary predicate marking the vertices that assign value $a$ to their neighbor of color $i$. Require exactly one such assignment whenever that neighbor exists. Antisymmetry and (3) are finite local checks: the latter is a finite disjunction over the present neighbor colors, their labels and the two membership bits. This uses only monadic guesses, not a binary relation variable. $\square$

The cost bound is uniform for our random graphs. Friedman's second-eigenvalue theorem in the simple uniform model [2, Theorem 1] gives, with probability tending to one,
$$
 \lambda_2\le 2\sqrt{d-1}+\tfrac12(d-2\sqrt{d-1})
$$
for the second largest adjacency eigenvalue. The quadratic form of the Laplacian on $\mathbf1_U-(|U|/n)\mathbf1$ gives
$$
 |\partial U|\ge(d-\lambda_2)|U|(1-|U|/n).
$$
Hence (2) holds with $h=(d-2\sqrt{d-1})/4>0$ for every fixed $d\ge3$. One can even take $B=24$ for all such $d$, since $h$ is increasing there and $24(3-2\sqrt2)/4>1$. The number of colors still depends on $d$.

## 3. Arithmetic and a computation tableau using only vertex sets

We spell out the interpretation to distinguish vertex-set logic from logic allowing arbitrary binary relation variables. The bounded-degree orderability observation is standard [3].

On a graph satisfying (2) with at least two vertices, connectedness follows. Using the same color ports, guess a root and for every other vertex the color of its parent among its neighbors. Check that each nonroot has a unique such parent and the root none. Require that every nonempty vertex set omitting the root has a member whose parent is outside the set. This rules out cycles and forces the parent pointers to give a rooted spanning tree. Conversely such a tree always exists. An ancestor of $v$ is a vertex belonging to every parent-closed set containing $v$. Define a linear order by tree preorder: a proper ancestor comes first; for incomparable vertices, compare the colors of the two children of their last common ancestor toward them. This is an MSO formula, and the colors distinguish siblings. All parameters are existentially guessed and checked. Nothing below depends on which valid order is chosen.

Represent an integer $x\in\{0,\ldots,n\}$ by any set of size $x$. Equality is the lemma, and $x\le y$ is expressed by a subset of a representative of $y$ equicardinal to a representative of $x$. Constants zero and one are immediate. For $x+y=z$, partition a representative of $z$ into two sets of the prescribed sizes. For $xy=z$ handle a zero factor separately. Otherwise take a representative $Z$ of $z$ with its induced order. Guess a subset $A$ of $Z$ of size $x$ containing the least element of $Z$. For each $a\in A$ require that the block of elements of $Z$ from $a$ inclusive to the next start exclusive (or the end) has size $y$. This is expressible by defining that block with a unary predicate and using (3). The blocks partition $Z$ and the converse follows by cutting any ordered $Z$ of size $xy$ at the required positions. Arithmetic relations express exact equality without overflow, not residue arithmetic.

Let $m=\lfloor\sqrt n\rfloor$. It is the greatest represented size whose square is represented. Use the first $m$ vertices in the chosen order as $[m]$, with positions starting at one. Position numbers are represented by inclusive prefixes. An arbitrary binary relation on $[m]$ is represented by a unary subset of the full graph: the pair $(i,j)$ uses the vertex of position
$$
 (i-1)m+j\le m^2\le n.
$$
This address is expressible by the preceding arithmetic, and all addresses are distinct. Thus we can simulate second-order logic with unary and binary relations and arithmetic on $[m]$, in the sense relevant to finite arithmetization [4]. In particular the following effective translation is available.

Fix any deterministic one-sided single-head Turing machine with a finite alphabet, a finite number of tracks and a blank initial tape. Its first $m$ configurations, numbered from the initial configuration at time 1, use only its first $m$ cells. For each tape symbol use a binary relation of time and cell indicating that symbol; use a head-position relation and a unary time predicate for each state. Require the unique initial configuration, exactly one symbol per cell and time, one head and state at every time, and the finite transition table between consecutive times, including persistence off the old head. A fixed left-end convention is part of the transition check. These are first-order checks on the guessed relations in the ordered segment. No move beyond cell $m$ is needed before the final recorded time. The unique resulting tableau is encoded entirely by vertex sets as above. Output integers given by marked cells on designated tracks at time $m$ can be compared to sizes of *arbitrary* vertex sets in $G$ by the lemma. The computation can use a finite-control bit to select an active pair of output tracks. A default initial state may be read as no output.

Every assertion in this section is valid simultaneously on the event (2); no additional probabilistic approximation is needed for varying tableau sizes or numbers of flow tests.

## 4. A supply of probabilities with effective error bounds

For $k\ge3$ and $t\ge0$ let $E_{k,t}$ be the event that at most $t$ vertices suffice to meet every induced $k$-cycle. This event has a single MSO description with set-size arguments on our expanders: guess a hitting set of size at most $t$, and require it to intersect every vertex set of size $k$ whose induced graph is connected and 2-regular. Connectivity is checked by forbidding a nonempty proper subset with no edge to its relative complement.

For fixed $k,t$ and $d\ge3$,
$$
 \Pr(E_{k,t})\ \longrightarrow\
 F_{k,t}=\Pr(\operatorname{Poisson}(\lambda_k)\le t),\qquad
 \lambda_k=\frac{(d-1)^k}{2k}.
 \tag{4}
$$
This is a consequence of the classical short-cycle law [5]. We give a proof that also supplies the following effectiveness: given $k,t$ and a positive rational $\varepsilon$ one can compute a threshold $N$ after which the error in (4) is at most $\varepsilon$ for **all** admissible $n$.

In the uniform pairing of $nd$ labeled half-edges with $d$ per vertex, let $C_j$ count cycles of length $j$, treating loops as length one and unordered pairs of parallel edges as length two. For every fixed finite list of lengths and multiplicities, the joint falling factorial moments converge to those of independent Poisson variables of means $\lambda_j$, also for $d=2$. Indeed, if $a_j$ cycles of length $j$ are prescribed in order and $b=\sum j a_j$, the vertex-disjoint contribution is
$$
 \frac{(n)_b [d(d-1)]^b}
 {\prod_j(2j)^{a_j}\prod_{i=1}^{b}(nd-2i+1)}.
$$
This chooses vertices and ordered distinct half-edges per vertex and divides by starting points and directions, including for loops and double edges. Distinct overlapping cycles give a connected component of cycle rank at least two; all components contain cycles. A pattern with $v$ vertices and $e$ distinct paired edges therefore contributes $O(n^{v-e})=O(n^{-1})$ in the overlapping case.

In fact every one of these moments is a computable rational function of $n$ for sufficiently large $n$. Enumerate the finitely many identifications of the cyclic vertex lists, assigning half-edge indices from $1$ to $d$ for each incoming and outgoing incidence. Retain only cycles of the requested lengths, distinct in the falling factorial, with consistent pairings. Each such pattern contributes $(n)_v/\prod_{i=1}^{e}(nd-2i+1)$ before dividing by the same rotation and direction factors; identifications are partitions of the named list positions. This gives both the stated limit and effective bounds on the error. For any rational function tending to zero, one can bound its numerator by the sum of absolute coefficients times the top power of $n$ and its denominator below by half the absolute leading term for all sufficiently large $n$, effectively.

Here is an explicit passage from moments to effective point probabilities. For three counts $X=(C_1,C_2,C_k)$ and target $a=(0,0,r)$ use the alternating truncations at order $J$ of
$$
 \sum_{j=0}^J(-1)^j
  \sum_{\ell_1+\ell_2+\ell_3=j}
     \mathbb E\prod_{i=1}^3
        \binom{a_i+\ell_i}{a_i}\binom{X_i}{a_i+\ell_i}.
 \tag{5}
$$
Even $J$ gives an upper bound on $\Pr(X=a)$ and odd $J$ a lower bound. If some count is below target all terms vanish; otherwise factor out $\prod_i\binom{X_i}{a_i}$ and apply the alternating binomial bounds with total excess $\sum_i(X_i-a_i)$. For the limiting moments the series is
$$
 \left(\prod_i\frac{\mu_i^{a_i}}{a_i!}\right)
 \sum_{j\ge0}\frac{(-\sum_i\mu_i)^j}{j!},
 \qquad \mu=(\lambda_1,\lambda_2,\lambda_k).
$$
Hence consecutive limiting upper and lower bounds can effectively be made arbitrarily close. Fixed truncations have the rational-function error bounds just proved. Sum over $0\le r\le t$; the identical two-count argument gives the probability of simplicity $C_1=C_2=0$, with positive limit $e^{-\lambda_1-\lambda_2}$. Conditioning on simplicity is uniform on the simple graphs since each has $(d!)^n$ pairings. Compute a positive rational lower bound on the limiting denominator and use these approximations to bound the quotient to any desired accuracy. This argument works for any fixed finite vector of lengths.

Finally, an overlapping pair of distinct $k$-cycles or a $k$-cycle with a chord is covered by finitely many patterns of excess at least one. Their expected counts are effectively $O(1/n)$ by exactly the same enumeration, dividing by the simplicity probability for an upper bound after conditioning. Outside this exceptional event each induced $k$-cycle requires its own hit and one per cycle suffices. This proves (4) and its computable threshold. No estimate uniform over growing $k$ is being assumed.

For $d\ge3$, $\lambda_k\to\infty$ and the largest point mass of a Poisson variable of mean $\lambda_k$ is $O(\lambda_k^{-1/2})$ by Stirling's formula at a mode. Thus the $F_{k,t}$ are dense in $[0,1]$: the jumps of each cumulative distribution tend uniformly to zero as $k$ grows. Moreover, for a given rational $q\in[0,1]$ and positive rational $\varepsilon$ one can find a pair with $|F_{k,t}-q|<\varepsilon$ by dovetailing rational approximations to these explicit numbers and stopping when a strict inequality is certified.

## 5. Realizing a whole computable sequence with one sentence

Given a program for $(q_s)$, construct a machine as in Section 3 that runs forever. At stage $s$ compute $q_s$, choose $k_s,t_s$ within $2^{-s}$ of it in (4), and compute $N_s$ for error $2^{-s}$. Prepare the two output numbers in unary on inactive tracks. Wait at least $N_s$ additional machine steps before switching the active tracks in one transition. Keep that pair active throughout the next computation until its successor is ready. Ensure the successive switching times are strictly increasing. All stages take finite time. This uses a fixed finite alphabet and can be implemented with two pairs of output tracks and work tracks. In particular it never exposes a partially rewritten output.

Use **one** sentence asking for the checked order and computation of Section 3 and, at its final tableau time $m=\lfloor\sqrt n\rfloor$, the event of Section 4 with the two active output sizes. When there is no output it may return false. For $n$ after the first switch let $s(n)$ be the active stage of this deterministic computation at time $m$. If it is $s$, then $n\ge m\ge N_s$. On the expansion event, every permitted choice of the order yields the same output sizes and the sentence agrees exactly with $E_{k_s,t_s}$. Therefore
$$
 |p_n(\phi)-q_s|\le
  \Pr(\text{(2) fails})+2^{1-s}=o(1).
$$
Every stage occurs for at least one value of $m$, hence on at least the interval $[m^2,(m+1)^2-1]$ of integer orders. Its length $2m+1$ tends to infinity, so each fixed admissible progression meets every sufficiently late stage. This proves (1) with the required subsequence property.

For the converse, exact probabilities of any fixed sentence are a computable rational sequence on the admissible orders: enumerate the finite labeled graphs and the assignments to all quantifiers. This also applies along a fixed progression. Thus all asserted descriptions of possible limit sets and individual limits follow. For the example with all of $[0,1]$, concatenate the finite lists $(0,1/r,2/r,\ldots,1)$ for $r=1,2,\ldots$.

There is also a short direct version of that example, avoiding the computation tableau. Let $u=\lfloor\sqrt n\rfloor$ and $w=u-\lfloor\sqrt u\rfloor^2$. If $w=(k+t)^2+k$ with $k\ge3$ and $t\ge0$, ask for $E_{k,t}$, and otherwise return false. There is at most one pair since $\lfloor\sqrt w\rfloor=k+t$. These conditions are expressed by Section 3. Each fixed $w$ occurs for $u=a^2+w$ for all sufficiently large integers $a$, again on arbitrarily long intervals of orders. Each $F_{k,t}$ is therefore a subsequential limit on every admissible progression. Their density and closedness of the limit set give the claim.

## 6. Complexity of deciding convergence

Membership in $\Pi^0_3$ follows from the Cauchy criterion $\forall r\,\exists N\,\forall i,j\ge N:\ |p_i-p_j|\le 2^{-r}$ on admissible indices, since the finite probabilities are computable rationals.

For hardness, let any $\Pi^0_3$ predicate be given in the form
$$
 P(e)\ \Longleftrightarrow\ \forall i\ \exists j\ \forall k\ R(e,i,j,k)
$$
over nonnegative integers with decidable $R$. At stage $s\ge0$ let $b_i(s)$ be the least $j\le s$ passing all tests $k\le s$, or $s+1$ if none passes. For fixed $i$ these values are nondecreasing. They stabilize exactly when a permanent witness exists. For $s\ge1$ put
$$
 q_{2s}=0,\qquad
 q_{2s-1}=\max\bigl(\{0\}\cup
 \{2^{-i-1}:i\le s,\ b_i(s)>b_i(s-1)\}\bigr).
$$
If $P(e)$ holds, every fixed finite set of indices eventually stops contributing, so $q_s\to0$. If it fails, one fixed index contributes infinitely often, so the sequence does not converge. The construction of Section 5 is uniform in this program and transfers convergence and nonconvergence even on each fixed admissible progression. This proves the claimed completeness.

## 7. The degrees below three

For completeness, here is the low-degree argument. We use the finite-rank back-and-forth characterization of MSO: a move chooses one vertex or one vertex set, and after the prescribed number of moves adjacency, equality and membership must be preserved on the chosen elements. Equivalence at rank $q$ means agreement on sentences of quantifier rank at most $q$. For fixed signature, rank and numbers of existing element names and set predicates there are only finitely many types. Both facts follow by induction: at rank zero record the finite atomic diagram; one rank higher record this diagram and the two sets of lower-rank types available on adding a named element or one more unary predicate. Distinct possibilities are separated by finite Boolean combinations and one extra quantifier.

A disjoint union is determined at any fixed rank $q$ by the counts of component $q$-types truncated at a sufficiently large constant. To verify this, pair separately the components with previously chosen vertices and retain local equivalence at the remaining rank, with those vertices named. The other components carry the previous set predicates and are grouped by their types at the remaining rank. With $r$ moves left keep their counts equal or both at least $A_r$, where $A_0=1$, and $A_r\ge A_{r-1}+1$ and $A_r\ge M A_{r-1}$. Here $M$ bounds the number of possible refined types after a set move for any of the finitely many signatures and ranks up to $q$.

A vertex move uses a paired component or matches a fresh component of the same type and removes one from each count. For a set move use local responses on each paired component. In each remaining group the same refined types are attainable on both sides by rank equivalence. Equal group sizes can be matched exactly. For two large groups, copy all refined counts below $A_{r-1}$, allocate at least $A_{r-1}$ to each remaining nonempty large type, and distribute the surplus among those large types. At least one such type exists by the choice of $A_r$. Unite these local sets to answer the move. Merging groups whose types have become equal at lower rank preserves the invariant. At rank zero all relations on chosen vertices are respected, proving the truncation statement.

For $d=0$ or $1$ the graph is a union of copies of one fixed component, giving eventual constant truth. For $d=2$ it is a union of cycles. The rank-$q$ type of a cycle of length $\ell\ge3$ is ultimately periodic in $\ell$. Indeed the finite types of paths with two named endpoints evolve deterministically on adding one new last vertex. A local back-and-forth strategy extends by matching the new vertices, whose only old neighbor is the named last endpoint, and matching their membership bits on set moves. One may then forget the previous last name. Joining the two named endpoints and forgetting the names also preserves equivalence, proving the cycle claim.

For a type occurring at only finitely many lengths the component counts jointly converge in distribution by the finite-vector calculation in Section 4 with $d=2$. For any type occurring at infinitely many lengths the periodic tail contains an arithmetic progression, so the sum of its means $1/(2\ell)$ diverges. Its count tends to infinity in probability: restrict first to any finite collection of these lengths, apply the independent Poisson limits, then take the finite collection sufficiently large to make the lower tail below the truncation threshold arbitrarily small. There are finitely many types. Their jointly truncated counts therefore converge in distribution, giving convergence of every fixed sentence. $\square$

## Sources and scope

1. D. Berwanger and E. Grädel (maintainers), [*Problems in Finite Model Theory*](https://logic.rwth-aachen.de/Research/AlMoTh/problems.pdf#page=29), updated 21 August 2003, Luminy 1995, §4.8.2(1), printed p. 23.
2. C. Bordenave, [*A new proof of Friedman's second eigenvalue theorem and its extension to random lifts*](https://arxiv.org/pdf/1502.04482#page=2), Theorem 1 (the random simple regular graph input).
3. A. Blumensath and B. Courcelle, [*Monadic second-order definable graph orderings*](https://arxiv.org/abs/1310.8148), introduction (orderability of connected graphs of bounded degree).
4. S. Haber, T. Hershko, M. Mirabi and S. Shelah, [*First-Order Logic with Equicardinality in Random Graphs*](https://doi.org/10.4230/LIPIcs.CSL.2025.12), §1 (arithmetization with unary and binary second-order variables, and prior dense-model results).
5. N. C. Wormald, [*The asymptotic distribution of short cycles in random regular graphs*](https://doi.org/10.1016/S0095-8956(81)80022-6), Journal of Combinatorial Theory B 31 (1981), 168–182.

The proof concerns fixed degree and vertex-set MSO. The arithmetization of dense binomial random graphs in the literature and first-order phenomena at growing regular degree are different regimes. The use of expansion in (3) is what lets one compare arbitrary set sizes exactly in bounded degree; the slow output construction is what removes the need to assume any uniform cycle-count theorem for an unbounded sequence of lengths.
