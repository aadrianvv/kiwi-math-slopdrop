# Substitution-closed binary classes: unlabelled wqo suffices

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r295.md) and [application review](../../../review/notes/r295-applications.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Application of the [two-constants theorem](BINARY.md) to substitution-closed classes. The proof does not assume the one-point extension result.

## 1. Statement

Fix a finite relational signature with unary and binary symbols. A structure is finite, and embeddings are isomorphisms onto induced substructures. A class is hereditary if closed under isomorphism and induced substructures. Write $\tau(x,y)$ for the ordered type of two distinct elements: the bits of every binary relation in both directions. Reversing the arguments applies a fixed involution. Unary bits and diagonal bits of binary relations are treated as vertex data.

An **inflation** replaces each vertex of a structure by a nonempty structure in the same signature. Inside a block all data come from its replacement structure; between distinct blocks the ordered type is that of the corresponding vertices before replacement. In particular vertex data in a block are those of its replacement. We do not require the replacement to have the original vertex data. A class is substitution-closed if it is closed under inflating members by members. The substitution closure of a hereditary class is the smallest hereditary substitution-closed class containing it.

A quasi-order is **wqo** if every infinite sequence contains a forward comparable pair. A class is **lwqo** if for every wqo $Q$ its members with arbitrary $Q$-labels are wqo by embeddings weakly increasing the labels.

**Theorem.** A hereditary substitution-closed class $\mathcal S$ in a finite binary signature is wqo if and only if it is lwqo.

In particular, this holds for graphs and digraphs. For permutations represented by two linear orders, inflation is exactly ordinary permutation inflation. Thus if the substitution closure of a permutation class $\mathcal C$ is wqo, that closure and $\mathcal C$ itself are lwqo, as asked in Brignall and Vatter [BV, Conjecture 7.12].

The idea is to force two named elements in every proper subclass by inflating them. If the prime members were cofinal, a nested Ramsey selection would then force arbitrarily long chains inside a *proper* subclass, contradicting its labelled wqo.

## 2. Reduction to the prime members

A **module** is a set $U$ such that each $v$ outside $U$ has constant $\tau(v,u)$ over $u\in U$. A structure is **prime** if it has no proper module of size at least two. This ignores unary and diagonal data, in keeping with the inflation convention. A vertex outside $U$ not having that constancy is **mixed** on $U$.

We recall the standard substitution argument; compare [BV, Theorem 7.4] for permutations and [Atminas, §3.1.4, Theorem 3.1.2](https://wrap.warwick.ac.uk/id/eprint/67023/1/WRAP_THESIS_Atminas_2015.pdf#page=43) for the graph reduction. The new direction proved below is that unlabelled wqo suffices for the whole substitution-closed class.

**Lemma 1.** If the prime members of a hereditary class are lwqo then the class is lwqo.

Every structure of size at least two is an inflation of one of its prime induced substructures of size at least two, with strictly smaller blocks. For a prime structure take singleton blocks. Otherwise contract a proper nontrivial module to one of its vertices, decompose the resulting shorter structure, and expand the representative within its block. Crossing types remain correct by the module property.

Fix a wqo $Q$. Suppose there is a bad sequence of $Q$-labelled members, choosing each term of least size among those allowing a bad continuation after the chosen prefix. The collection of all proper induced substructures of terms, with inherited labels, is wqo. Otherwise a bad sequence from this collection can be thinned so its parent indices strictly increase, since boundedly many parents give only finitely many restrictions. Prepend the original terms strictly before the first parent. No term in the prepended prefix can embed into one of the restrictions, since then it embeds into the corresponding parent. This contradicts the minimal size at the first replacement.

Delete from consideration members of size at most one, of which only finitely many can occur in a bad sequence. For each remaining term take the above prime quotient, labelling its vertices by the corresponding labelled blocks in the wqo of proper restrictions. A forward comparison of these labelled primes yields block embeddings, which combine into an embedding of the original terms. This proves the lemma. $\square$

Assume henceforth $\mathcal S$ is wqo. We may suppose it contains a prime $\Gamma$ with $g\ge3$ vertices, since otherwise Lemma 1 applies with only finitely many underlying primes.

## 3. Every proper subclass is lwqo

**Lemma 2.** Every proper hereditary subclass $\mathcal U\subsetneq\mathcal S$ is lwqo.

We may assume $\mathcal U$ nonempty. Choose a nonempty $B\in\mathcal S\setminus\mathcal U$. Let $Z$ be the inflation of $\Gamma$ replacing every slot by $B$. Any module in $Z$ meeting two distinct slots is all of $Z$. Indeed its set of touched slots is a module of $\Gamma$, so it meets every slot. If a slot is only partially covered, a vertex in its uncovered portion has constant type to the module and therefore to representatives of every other slot. This means the complement of that slot in $\Gamma$ is a proper module of size $g-1\ge2$, a contradiction.

Take any infinite sequence in $\mathcal U$ with two distinct named vertices. Thin so both names have fixed respective vertex data, then inflate the two names by $Z$, leaving every other vertex unchanged. The resulting unmarked structures belong to $\mathcal S$. Every embedding between them sends the two marker blocks bijectively to the two target marker blocks, possibly interchanging them. To see this, each of the $g$ copies of $B$ in a single source marker must hit a target marker, as the nonmarker points alone induce a member of $\mathcal U$. Some one target marker therefore meets images of two slots in this source marker. Its preimage within the source marker is a module there, hence the whole marker by the preceding paragraph. Equal sizes give a bijection, and the other source marker must correspond to the other target marker.

By wqo and infinite Ramsey take an infinite forward embedding chain of the unmarked inflations. The composites from its first term induce permutations of the two marker positions. Two such permutations agree, so the intervening composite respects their order. Contracting the markers gives an embedding respecting the two names, since their vertex data were fixed. This proves wqo with two names. Apply [B, Section 1] to obtain lwqo. $\square$

## 4. A bounded chain obstruction

Consider sequences of distinct vertices $v_0,\dots,v_n$ with types $a_0,\dots,a_n$ such that
$$
 \tau(v_i,v_{i+1})\ne a_i\quad(i<n),\qquad
 \tau(v_i,v_j)=a_i\quad(j\ge i+2). \tag{1}
$$
In the graph case these are, up to reversing the sequence and the immaterial endpoint conventions, the chains used by Chudnovsky, Kim, Oum and Seymour [CKOS, Section 2]. The mixed-set argument below is related to their Proposition 2.1. We need chains of unbounded length, not just a connection between two given sets.

**Lemma 3.** In $\mathcal S$ the lengths $n$ in (1) are uniformly bounded.

Let $q\ge1$ be the number of possible ordered types. Call a vertex set uniform if its elements can be ordered so that all distinct forward pairs in that order have one common type, ignoring vertex data. A structure induced by a sequence in (1) is partitionable into at most $2q$ uniform sets: use $a_i$ and parity of $i$.

The members admitting such a partition form a proper hereditary subclass. Indeed $\Gamma$ is not uniform, since two consecutive elements in a uniform ordering would form a proper module. In the $k$-fold inflation power of $\Gamma$, any uniform set has size at most $(g-1)^k$. To see this, its projection to the top slots is uniform by taking one representative per touched slot, and inside each slot induction applies. There are $g^k$ vertices, so for large $k$ no partition into $2q$ uniform sets exists.

By Lemma 2 this proper subclass is lwqo. Label the sequence vertices by $a_i$ and additional first/last flags, all under equality. In the digraph defined on distinct vertices by
$$
 v_i\to v_j\quad\Longleftrightarrow\quad \tau(v_i,v_j)\ne a_i,
$$
the distance from the first to the last vertex is exactly $n$: every step forward by one is possible and none forward by more. A label-preserving embedding from a shorter such sequence into a longer one would take the shorter path to a directed walk between the endpoints of the longer, impossible. Taking strictly increasing lengths proves the bound. $\square$

## 5. Nested prime copies force long chains

Suppose every member of $\mathcal S$ embeds in a prime member. We construct a sequence in (1) of length at least $m$ for any prescribed $m\ge1$.

Forget vertex data for this section: all copies and powers here refer to the reduct to the off-diagonal ordered types. Primeness and (1) depend only on this reduct. The class of reducts is hereditary and substitution-closed, and the assumed prime cofinality passes to it. Every constructed sequence thus lifts to the original class with (1) unchanged.

For a nonempty structure $P$ in the reduct, its $q$-fold inflation power is vertex-Ramsey for $P$ in $q$ colours: any colouring has a monochromatic induced copy of $P$. Indeed when $q=1$ this is immediate; otherwise either every top block contains colour 1, so take one such vertex per block, or one block avoids that colour, and induction applies inside that block. Forgetting the vertex data ensures that an arbitrary choice of representatives, one per block, does induce $P$.

Choose a prime $P_m$ of size at least two in the reduct class. Working backwards, choose a prime $P_i$ containing the $q$-fold power of $P_{i+1}$ for $i=m-1,\dots,0$, using substitution closure and cofinality. Embed $P_0$ properly inside another prime, possible by first inflating it by blocks of size at least two. As its vertex set is not a module there, choose $x_0$ outside and mixed on this copy of $P_0$.

At step $i$ we have a vertex $x_i$ outside and mixed on a current copy of $P_i$. Colour its elements $u$ by $\tau(x_i,u)$. The Ramsey property gives a copy of $P_{i+1}$ inside $P_i$ homogeneous to $x_i$. We give the precise connection from $x_i$ to a vertex $x_{i+1}$ outside and mixed on this new copy.

Inside $P_i$ start with $U_0=V(P_{i+1})$ and let $U_{j+1}$ consist of $U_j$ together with all vertices of $P_i$ outside and mixed on $U_j$. Stabilization gives a module of $P_i$ with at least two vertices, hence all of $P_i$. Let $t$ be the first round at which $x_i$ is mixed on $U_t$; it exists, and $t\ge1$. Choose $w_t\in U_t\setminus U_{t-1}$ whose type from $x_i$ differs from the common type to $U_{t-1}$. For $j=t,\dots,2$, the vertex $w_j$ is mixed on $U_{j-1}$ but constant towards $U_{j-2}$. Choose $w_{j-1}\in U_{j-1}\setminus U_{j-2}$ differing from that constant in its type from $w_j$. The resulting $w_1$ is outside and mixed on $U_0$, so set $x_{i+1}=w_1$.

Concatenate the segments
$$
 x_i,\ w_t,\ w_{t-1},\dots,w_1=x_{i+1}
$$
with shared endpoints written once. Every vertex of a segment is outside $P_{i+1}$, whereas every subsequent new vertex is inside $P_{i+1}$, so vertices stay distinct. For $x_i$ use the common type towards $U_{t-1}$ as its value in (1). Every vertex after its immediate successor lies in $U_{t-1}$, **including all later segments**. For $w_j$ with $j\ge2$ use its common type towards $U_{j-2}$; again every vertex after its successor lies in that set, since all later new vertices lie in $U_0$. The endpoint $w_1$ receives its value at the next step, or any type at the very end. This verifies (1) even for $t=1$ and rules out forward shortcuts across connections. Each segment has at least one edge, contradicting Lemma 3 for large $m$.

Thus the prime members are not cofinal. Their hereditary closure is a proper subclass, lwqo by Lemma 2. Lemma 1 now proves the theorem, since the reverse implication uses the one-element label set. $\square$

## References

* [BV] R. Brignall and V. Vatter, [Labelled well-quasi-order for permutation classes](https://escholarship.org/content/qt8579b1dq/qt8579b1dq.pdf?t=rjo23z#page=35), *Combinatorial Theory* **2**(3) (2022), #14, Theorem 7.4 and Conjecture 7.12; [preprint](https://arxiv.org/pdf/2103.08243v1#page=31).
* [B] [Two constants and labelled well-quasi-ordering for finite binary signatures](BINARY.md), companion proof.
* [CKOS] M. Chudnovsky, R. Kim, S. Oum and P. Seymour, [Unavoidable induced subgraphs in large graphs with no homogeneous sets](https://arxiv.org/abs/1504.05322), Section 2.
