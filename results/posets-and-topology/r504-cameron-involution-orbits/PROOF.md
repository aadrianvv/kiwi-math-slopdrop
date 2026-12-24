# The involution square is not an injective-tuple orbit sequence

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r504.md). This is not peer review or formal verification.

Proposed proof, not externally verified.

Let $F_n(G)$ count orbits on **ordered tuples of $n$ distinct points** for a permutation group on an infinite set. Write $I_n$ for the number of permutations of $n$ letters with square the identity, including the identity.

**Theorem.** No permutation group has $F_n(G)=I_n^2$ for all $n$. In fact if
$$
 F_1(G)=1,\quad F_2(G)=4,\quad F_3(G)=16,\quad
 \liminf_{n\to\infty}\left(\frac{F_n(G)}{n!}\right)^{1/n}\le 1,
 \tag{1}
$$
then $F_4(G)\ne 100$.

This proves the specific conjecture in [Peter Cameron, *Permutation Group Problems*, Problem 25](https://webspace.maths.qmul.ac.uk/p.j.cameron/pgprob.html) (also [old Problem 58](https://webspace.maths.qmul.ac.uk/p.j.cameron/oldprob.html)). A countable union of two-point blocks, allowing all permutations preserving the block system, gives a **transitive** group with sequence $I_n$: injective tuples are classified by the partial matching on their positions. So the sequences for transitive groups are not closed under pointwise multiplication. Cameron's further remark already gives nonclosure without transitivity. See also [Oberwolfach Report 37/2007, p. 2231](https://publications.mfo.de/bitstream/handle/mfo/3023/OWR_2007_37.pdf?isAllowed=y&sequence=1#page=59). We do not treat the primitive-only question or challenge closure for tuples with repetitions.

Indeed $I_1,I_2,I_3,I_4=1,2,4,10$. For $J_n=I_n/\sqrt{n!}$ the usual recurrence by the partner of the last point gives
$$
 J_n=\frac{J_{n-1}}{\sqrt n}+\sqrt{\frac{n-1}{n}}J_{n-2},\qquad J_0=J_1=1.
$$
Thus the running maximum increases at each step by at most the factor $1+1/\sqrt n$, giving $J_n\le e^{2\sqrt n}$. So the proposed sequence satisfies (1).

## 1. Growth facts

Under (1) the group is oligomorphic (each $F_n$ finite), since truncation makes $F_n$ nondecreasing. We can work on a countably infinite set. Indeed name each injective-tuple orbit by a relation, and take a countably infinite subset meeting every orbit and realizing over every tuple in it every possible one-point orbit extension. Build this by countably many rounds of adjoining witnesses. In the induced structure two tuples with the same original orbit extend to an automorphism taking one to the other by back-and-forth. Hence the new automorphism group has the same counts.

We use two classical results, in the forms of [Cameron, *Aspects of infinite permutation groups*, Theorems 4.4 and 4.6(b)](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/stand.pdf#page=20):

* An infinite primitive group not highly homogeneous has $F_n\ge c^n n!/p(n)$ for some $c>1$ and polynomial $p$ (Merola). Highly homogeneous means transitive on $n$-element subsets for every $n$.
* On a countably infinite set the closure of a highly homogeneous group is the full symmetric group, or the automorphism group of a dense rational linear order, betweenness, circular order, or separation (circular order up to reversal). Passing to the closure changes no finite tuple orbit. Among these only the full symmetric and separation groups are 3-transitive; their respective $F_4$ are 1 and 3.

Consequently every 2-transitive action we use below on an infinite set, subject to the growth bound in (1), is highly homogeneous. This bound passes to a quotient action on blocks, since one can lift a tuple of distinct blocks to representatives. It also passes to the action on an infinite invariant part of a subgroup fixing a specified exterior tuple of $d$ distinct points inside a finite-index subgroup $K$ of $G$: for the induced action of $K_{\bar b}$ we have
$$
 F_n(K_{\bar b}\text{ on the part})\le F_{n+d}(K)\le [G:K] F_{n+d}(G).
$$
Prepend $\bar b$ for the first inequality. For the liminf take the subsequence in (1) shifted by $d$; the factorial ratio is polynomial for fixed $d$.

## 2. The tight triple count

Here we use the small-orbit argument of [Applegate–Cameron, *Orbits on $n$-tuples*, Lemmas 2.2 and 4.1](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/orbitpaper.pdf). We give details to specify the equality conditions needed.

Fix a point $a$. Let $r,s$ count respectively the finite and infinite $G_a$-orbits on the remaining points, so $r+s=4$ and $s\ge1$. The set $B(a)$ of $a$ and its finite suborbits forms a block: $b\in B(a)$ gives $B(b)\subseteq B(a)$ by taking the finite union of the images of $B(b)$ under $G_a$, and all these sets have the same finite size.

Triples inside a block give at least $r(r-1)$ orbits by taking the second and third points in different finite suborbits of the first. Any nonsingleton finite suborbit adds another. For triples meeting two blocks there are at least $3rs$, choosing the solitary position and, from the first member of the repeated block, a finite suborbit for its mate and an infinite one for the solitary point. For three distinct blocks there are at least $s^2$ by choosing the two infinite suborbits at the first point independently, avoiding the previous finite blocks. Thus
$$
 16=F_3(G)\ge r(r-1)+3rs+s^2=16+r(s-1).
$$
All bounds are tight. We have two cases.

## 3. Finite suborbits present

Here $r=3,s=1$, and each finite suborbit is a singleton. There are infinitely many four-point blocks; each setwise block stabilizer induces a regular group of order four. Triples on distinct blocks form a single orbit, so the quotient $Q$ on blocks is 3-transitive. By §1 it is highly homogeneous with $F_4(Q)=1$ or $3$.

For a quadruple on at most three blocks take the first entry from each block as representative. These representatives are transitive as ordered tuples across distinct blocks, and the other entries are determined by their distinct finite-suborbit labels relative to their respective representatives. The exact counts by multiplicities are therefore
$$
 (4):6,\qquad (3,1):4\cdot6,\qquad (2,2):3\cdot 3^2,\qquad
 (2,1,1):6\cdot3,
$$
summing to 75.

For each orbit of ordered quadruples of distinct blocks, fix a representative quadruple of blocks. The lift count is the number of orbits on their $4^4$ choices of point representatives under the group fixing the four blocks individually. Its image on their union is a subgroup of the product of four regular groups of order four. This image acts freely on the choices, so the lift count is a power of two. It is the same for all the quadruples: the unordered block sets are conjugate, and reordering the factors does not change the count. Hence
$$
 F_4(G)=75+F_4(Q)2^e\ne 100.
$$

## 4. All suborbits infinite

Here $r=0,s=4$. Applegate–Cameron Lemma 4.1 gives four infinite classes permuted regularly. To see this directly, call the $G_a$-orbit partition off $a$ the partition at $a$. For $a\ne b$, the pointwise stabilizer $G_{ab}$ is transitive on each part at $a$ with $b$ removed, by the tight triple count: every ordered pair of part labels gives one orbit of distinct points off $a$. By symmetry the partitions at $a,b$ agree outside those two points. Thus whether two points are in the same part can be read from any third point. This is an equivalence relation (use a common exterior point for transitivity) with four infinite classes, invariant under $G$. Each $G_a$ fixes every class setwise. Transitivity implies the action on classes is regular.

Let $K$ be the kernel on classes, of index four. For nonempty injective tuples the $K$-orbit count equals four times the $G$-orbit count, since no element outside $K$ fixes even the class of the first entry. Thus each specified class word of length at most three is **one** $K$-orbit on injective tuples, since all $4^j$ words of length $j$ occur and $4 F_j(G)=4^j$ for $1\le j\le3$.

Each projection of $K$ on a class $X$ is 3-transitive, and the projections are conjugate. By §1 their closures are all separation groups, or all symmetric groups. We must allow arbitrary dependencies between the projections.

## 5. Separation projections

For different classes $X,Y$ and $y\in Y$, the projection of $K_y$ on $X$ is 2-transitive by §4, hence highly homogeneous by §1. Its closure is contained in the separation group on $X$. If it is not 3-transitive, it must be a circular-order or betweenness group.

In either case the corresponding circle on $X$ (close the linear order cyclically in the betweenness case) gives exactly the original separation. Indeed the original separation split of any four points in increasing order in this presentation is constant in their ranks, by homogeneity of ordered tuples in increasing order. It cannot always be $12\mid34$: in an increasing five-tuple this would put any two of the last three points on opposite arcs cut out by the first two. Nor can it always be $14\mid23$, by the same argument with the extreme pair of the five-tuple. Only the alternating split remains. A separation determines its circle up to reversal: fixing one point as the cut recovers the betweenness of the remaining line, which determines that line up to reversal.

The circular-order case gives a $K$-equivariant assignment from $Y$ to the two orientations on $X$, by transporting an orientation fixed by $K_y$. Its image cannot be a singleton by 3-transitivity on $X$. But a 2-transitive action on infinite $Y$ admits no such two-valued quotient.

The betweenness case similarly assigns to each point of $Y$ a linear order on $X$ up to reversal. On any $k$-set $A\subset X$ with $k\ge3$ this selects one of the $k$ gaps in its circle, namely the pair of extreme points in the restricted order. Every gap occurs: the projection of $K$ realizes all rotations of the finite circle on $A$, by density in the separation group. A pointwise stabilizer of $A$ cannot change the gap selected by a point of $Y$.

Put $r'=\lfloor n/3\rfloor$ and $k=n-r'$. Consider tuples with $k$ entries in $X$ and $r'$ in $Y$. There are $\binom nk$ choices of positions, and at least $k!/(2k)$ orbits on the ordered $X$ entries by separation. For each such representative we can select ordered $Y$ entries with prescribed **distinct** gaps in $(k)_{r'}=k!/(k-r')!$ ways, each giving a different orbit. Consequently
$$
 F_n(G)\ \ge\ \tfrac14\binom nk\frac{k!}{2k}(k)_{r'}
 =\frac{n!}{8k}\binom{k}{r'},
$$
contradicting (1) since $\binom{k}{r'}\ge 2^{r'}$ for all large $n$.

Thus all these $K_y$ projections are 3-transitive. A class word of multiplicities $(3,1)$ is a single $K$-orbit by first matching the solitary point. These words contribute $4\cdot 3\cdot 4/4=12$ to $F_4(G)$, and the constant words contribute $4\cdot3/4=3$. For any multiset of classes of each remaining shape, the number of orderings is 6, 12 or 24, and the $K$-orbit count per word is unchanged by permuting positions. Their aggregate contribution is divisible by three even after division by four. Hence $3\mid F_4(G)$, excluding 100.

## 6. Symmetric projections

We give a growth obstruction to correlations. Fix a class $X$, a tuple $\bar b$ of $h$ exterior points and a $K_{\bar b}$-invariant relation $R$ on injective $d$-tuples from $X$, with $d\ge1$.

**Lemma.** $R$ is constant on all injective $d$-tuples outside some finite subset of $X$.

**Proof.** Otherwise in the complement of every finite subset there is a witness consisting of $d$ distinct points and a transposition, also supported in that complement, changing the truth value on that tuple. Indeed two tuples of different values can be connected by a product of such transpositions. Choose $m$ witnesses on disjoint blocks of at most $d+2$ points each and list their union as $\bar a$.

For each $g\in K$ put $R_{g\bar b}=gR$, well defined by invariance. The family is equivariant. The projection on $X$ realizes on $\bar a$ all products of subsets of the chosen transpositions, by density. Such a product is its own inverse on this union, so evaluating $R_{g\bar b}$ on the $m$ listed witness tuples realizes every binary pattern.

Append to $\bar a$ a list of $m$ choices of $g\bar b$, independently and allowing repetitions. The resulting tuple determines an invariant binary table with $m^2$ entries, and every table occurs. Thus there are at least $2^{m^2}$ orbits on tuples, repetitions allowed, of length at most $N=(d+2+h)m$. But partitioning positions by equality and using monotonicity gives at most $(N+1)N^N F_N(K)$ such orbits. Since $F_N(K)=4F_N(G)$, this contradicts (1): one can take $m=\lfloor n/(d+2+h)\rfloor$ and use $F_N(G)\le F_n(G)$ along the subsequence in (1). $\square$

If $K_{\bar b}$ is transitive on $X$, every injective tuple can be moved off any finite subset. Indeed its translates include infinitely many pairwise disjoint tuples: induct on the length, first taking infinitely many disjoint translates of the prefix. To avoid a fixed finite set, discard the finitely many prefixes meeting it. If all final entries then hit the finite set, some value repeats infinitely often; move that value away by a single group element and discard finitely many prefixes again. Iterating avoidance gives the assertion. Thus by the lemma applied to each tuple orbit, transitivity here implies high transitivity.

For at most two exterior parameters this transitivity holds by §4. In particular every four-letter class word with a repeated class $X$ gives one $K$-orbit: first match all entries outside $X$, then those in $X$ by high transitivity of the exterior stabilizer.

It remains to treat four different classes. Fix points $y,z$ in two classes, let $X,W$ be the other two, and put $H=K_{yz}$. The number $m_0$ of $K$-orbits for one such word is the number of $H$-orbits on $X\times W$, and is independent of word order. Both $H$ projections are highly transitive. For any $w\in W$, every $H_w$-orbit on $X$ is finite or cofinite by the lemma with three parameters and $d=1$. There are only finitely many orbits, so exactly one is cofinite.

If there are any finite ones, join $w$ to the points of all its finite orbits. This is an $H$-invariant bipartite graph of constant finite positive degree on the $W$ side. By the unary lemma with the roles reversed, all $X$-neighborhoods are finite or all cofinite. Cofinite is impossible: take more $X$ points than the common $W$-degree, and intersect their neighborhoods. Thus both degrees are finite and positive. In fact both equal one. If a vertex has two neighbors, every pair on that opposite side has a common neighbor by 2-transitivity, impossible since two-step neighborhoods are finite. Therefore the finite orbits together contain at most one point, yielding $m_0\le2$.

We get
$$
 F_4(G)=\frac{4^4+24(m_0-1)}4\le70,
$$
again excluding 100. This finishes the proof.

## Reviewed companion from the December campaign

Exact radius invariance under arbitrary finite outside parameters generalizes two-copy entireness argument already in R504; arbitrary m-copy transport and Hölder yields beta^m≤alpha^(m−1) Lambda, then m→∞. Finite-partition monadic stability corollary invokes credited Bodor–Braunfeld–Hanson. Not a separate named problem closure; manuscript identifies itself as R504 technical companion. See [cameron-orbit-profile-parameter-radius-invariance](supporting/cameron-orbit-profile-parameter-radius-invariance.md).
