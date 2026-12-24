# From stable ordered interpretations to model-complete cores over equality

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r483.md). This is not peer review or formal verification.



## 1. Result and prior work

We use the relational conventions of Bodirsky, Bodor and Marimon, [*Taking model-complete cores*, arXiv:2512.21278v2](https://arxiv.org/pdf/2512.21278v2), abbreviated BBM. The target is [their Conjecture 5.6, equivalently Conjecture 5.5](https://arxiv.org/pdf/2512.21278v2#page=43).

**Theorem.** Every structure in Lachlan's class is homomorphically equivalent to a structure interpretable in pure equality. In fact, in the increasing-tuple presentation below, the particular equality structure $A^{\ne}$ of BBM Notation 5.14 admits a homomorphism back to $A$.

Thus Lachlan's class is exactly the class of structures interdefinable with a model-complete core of a structure interpretable in equality. This last formulation follows by BBM Proposition 5.8: apply the result to the expansion by all parameter-free definable relations, which is itself a model-complete core. The reverse inclusion is already known. This is **not** an assertion that all members of Lachlan's class are interpretable in equality; BBM Remark 5.4 distinguishes these classes.

Recall that Lachlan's class consists of the $\omega$-categorical $\omega$-stable structures all of whose strictly minimal structures interpretable with parameters are bidefinable with a pure set. We use [BBM Theorem 5.2](https://arxiv.org/pdf/2512.21278v2#page=42): equivalently, the structure is stable and interpretable in $(\mathbb Q;<)$. BBM already prove trace minimality (Theorem 5.17). They provide the presentation, the extension of relations to arbitrary injective words over equality, and the stability lemma making this extension exact on increasing words. The step here is to **simultaneously** realize the constraints over all different orderings, giving the reverse homomorphism.

## 2. Words and compatible families

By [BBM Lemma 4.25](https://arxiv.org/pdf/2512.21278v2#page=33), up to isomorphism $A$ is a first-order reduct of $J^{<}(\bar d)$. Thus it lives on tagged words
$$
(j;x_1,\ldots,x_{d_j}),\qquad x_1<\cdots<x_{d_j}\text{ in }\mathbb Q
$$
for finitely many tags $j$. Put $m=\max_j d_j$. Empty words with prescribed tags cause no difficulty; a finite structure can also be handled directly, by interpreting its points by distinct equality patterns. In taking induced types on a finite ordered set of coordinates, embed that set increasingly into $\mathbb Q$. The answer is independent of the embedding by homogeneity of the rational order. By **type** we mean complete first-order type over the empty set in $A$, not the type in the coordinate structure.

Here are the formulation and input from [BBM Notation 5.14 and Lemmas 5.15–5.16](https://arxiv.org/pdf/2512.21278v2#page=44).

* In $A^{\ne}$ take all tagged words of the same lengths with pairwise distinct letters within each word, not necessarily increasing. A relation holds on a tuple of words if it holds in $A$ on some tuple of increasing words with the same tags and the same equality pattern of all the indexed coordinates. This is interpretable in equality: each arity uses finitely many patterns; the finitely many tags can likewise be coded by equality patterns with a definable quotient.
* **Stability fact.** Collections of increasing words with matching tags and the same joint equality pattern have the same type in $A$. Indeed apply BBM Lemma 5.16 to each definable relation, or to the definitional expansion of $A$. In particular the inclusion $A\hookrightarrow A^{\ne}$ is an embedding.

Call a family of injective words on atoms **compatible** if there is a single total order of the atoms making every word increasing. It then prescribes a type in $A$, by reading the words in any such order. The stability fact gives independence of the choice. We will send all words to $A$ so as to realize the prescribed type of every finite compatible family. This suffices: the tuple in any relation of $A^{\ne}$ is compatible by the witness in its definition.

It suffices to do this for words on any finite set $V$ of atoms. To pass to $\mathbb Q$, exhaust it by finite sets. At each level take all assignments satisfying the stated requirements, modulo simultaneous automorphisms of $A$. There are finitely many orbits by oligomorphicity (even the diagonal order action has this property). Restriction gives a finitely branching tree with nonempty levels. Along an infinite branch normalize successive representatives by automorphisms to agree on all earlier words. Their union works, since every tuple has finite support. No bound on the arities of the relations of $A$ is needed.

The issue with sorting the atoms separately in each compatible family is that a word may occur in many families. We first construct a rule for swapping two consecutive **blocks of coordinates**, leaving all words missing at least one block unchanged. We then schedule such rules so that the different orders agree on shared words.

## 3. A canonical block swap

The coordinates used in representations of words will be called **tokens**, to distinguish them from the original atoms of $V$. Consider four consecutive zones of input tokens in the order
$$
L,\ B,\ C,\ R .
$$
We retain all input tokens, called *literals* in the output, in the order $L,C,B,R$ with the old internal orders. Additional output tokens are allowed anywhere.

**Swap lemma.** There is a single rule for all finite four-zone orders, including empty zones, with the following properties.

1. The output is a finite order containing the literals as above. Every increasing tagged word on the input is assigned an increasing tagged word on the output. These assignments preserve the joint type in $A$ of the entire family of input words. If an input word does not meet **both** $B$ and $C$, its assignment is literally itself, tag unchanged.
2. Every additional output token is encoded by a label from a fixed finite set and a finite list of distinct input tokens, called its dependencies. For each label there is a prescribed number of entries in each zone, taken in input order, and every choice of such a list gives exactly one token. Distinct codes give distinct tokens. The dependencies of a literal are just itself. Every token in the assignment to a word has all its dependencies in that word.
3. Restriction to a subset of the input, retaining the zone designations, keeps exactly the output tokens whose dependencies remain, with the induced order. Assignments of surviving words stay the same. Everything is natural under order isomorphisms preserving zones.

We will give a further placement property in §4.

### Proof of the swap lemma

For a single finite input choose rational realizations of both the original and swapped literal orders. Mapping the words not meeting both middle zones to their literal counterparts is partial elementary by the stability fact: their individual lists remain increasing, with identical indexed equality pattern jointly. An $\omega$-categorical countable structure is homogeneous for complete types, so an automorphism of $A$ extends this map. Use it on all increasing words. Read the outputs, including all their rational coordinates, together with the swapped literals. This proves the type and literal conditions but gives no consistency yet.

We make the rule canonical by finite Ramsey. For each subset of at most $2m+2$ input tokens record the following finite data, using positions within the zones:

* for all input words on the subset, their output tags;
* the joint order and equalities of all coordinates of those outputs and the literals of the subset.

For each fixed vector of subset sizes in the four zones there are only finitely many records. For arbitrarily large desired equal zone sizes we can start sufficiently large that, on subzones of the desired sizes, the record depends only on the size vector. This uses the product form of finite Ramsey, successively for the finitely many vectors. For one vector one can first fix large finite sizes in the first three factors and color subsets in the last factor by the vector of colors over all choices in the first three; after making this constant apply the same argument inductively to the other factors. Zero-size components are harmless. Pass to a single system of records recurring for unbounded sizes.

Use these records over a reference input $J$ of four consecutive copies of $(\mathbb Q;<)$, one per zone. Take formal symbols for the literals and for each output coordinate of each increasing word on $J$. Tags and pairwise comparisons are prescribed by the records since any pair uses at most $2m+2$ input tokens. Every finite collection of symbols with all these data is realized in one of the finite homogeneous examples: take an input subset containing all generating lists in a sufficiently large example. Thus the comparisons are consistent, and after quotient by equality we have a linear order $\Lambda$. All finite joint type and literal assertions hold there.

The group
$$
G=\prod_{Z=L,B,C,R}\operatorname{Aut}(Z;<)
$$
acts on $\Lambda$ by order automorphisms. There are finitely many orbits: before taking the quotient the symbols are indexed by finitely many kinds of increasing lists of bounded length. We recall precisely the finite-support fact used to name points of $\Lambda$.

A finite subset $E\subset J$ supports $y\in\Lambda$ if its pointwise stabilizer fixes $y$. Each point has such a support by construction. For finite $D,E\subset J$,
$$
\langle G_{(D)},G_{(E)}\rangle=G_{(D\cap E)}.
$$
To see this, work separately in the open intervals in each zone cut out by $D\cap E$. The marks from $D$ and $E$ there are disjoint. In each interval move the ordered list of points of $D$ to its prescribed image under an element of the right-hand side. Move those going left in increasing order of position, then those going right in decreasing order, so no moving point crosses another point of the current list. Each journey can be subdivided into finitely many closed subsegments each missing all marks of one of the two sets: cut at nonmarks between consecutive marks. Within a slightly larger open interval avoiding the missed marks and the other current list points, an order automorphism can perform that step, acting trivially elsewhere. These steps give a product agreeing with the prescribed element on $D$; the residual factor fixes $D$. This proves the identity.

Consequently finite supports are closed under intersection, so every $y$ has a least support $E(y)$, contained in every generating list. It is equivariant. Any group element fixing $y$ fixes $E(y)$ setwise, hence pointwise by order. Thus the orbit label of $y$ and the increasing zoned list $E(y)$ identify $y$ uniquely, and every list with the same zone sizes occurs in this orbit. A literal has precisely its own singleton as least support. Literal and nonliteral orbits are disjoint.

For a finite input embedded zone by zone in $J$, take **all** points of $\Lambda$ supported by its tokens, even if not used in any output word on that input. These extra unused tokens ensure restriction is determined by dependencies alone. This is a finite set by the orbit description. Use the literal symbols and the output words just constructed. Different embeddings agree on all the resulting code data by the action of $G$. The least-support description proves properties 2 and 3, including the assertion that a literal occurring in an output word must belong to its input word. This proves the lemma.

**Why stability is needed.** The automorphism above must simultaneously extend the rearrangement on *all* words missing one of the zones. Preserving atomic relations alone need not suffice. For instance, on pairs $a<b$ the relation $R((a,b),(c,d))\iff b=c$ uses only equality, but $\exists z\,(R(x,z)\land R(z,y))$ detects $b<c$. Thus this reduct is unstable. With $b$ and $c$ in the two interchanged zones and $a,d$ on the two outside flanks, the literal rearrangement of $x,y$ would destroy exactly that existential requirement.

## 4. Placement of new tokens

Suppose $L$ and $R$ are subdivided into consecutive blocks. Allow a designated buffer block at the far left and another at the far right, possibly empty. Treat $B,C$ as one block each. Every literal stays in its own block, with the two middle blocks interchanged.

We can place each nonliteral in a block so that:

* the resulting blocks are consecutive in output order;
* the block chosen is that of one of its dependencies, one of the two middle blocks, or an outer buffer;
* the choice persists when other input tokens are deleted, with their former blocks simply restricted, provided both middle blocks and the buffers are retained as blocks and the token's dependencies survive.

Indeed, in the **reference** order $\Lambda$ examine the cut of the token among the literals in order $L,C,B,R$. Its stabilizer contains the pointwise stabilizer of its dependencies, which is transitive on each open gap of these dependencies within each zone. Thus either it lies immediately before or immediately after a dependency in the sense of its cut among literals, or it is at a boundary between zones or an outer end. In the first case assign it to the block of that dependency. At the three internal boundaries $L|C,C|B,B|R$ assign it respectively to $C,C,B$; at the outer ends use the corresponding buffers. These assignments are weakly increasing in the order of the output, as is seen directly by reading the cuts from left to right, with the literals themselves left in their own blocks. For a finite input one may extend the subdivision to the reference zones by any convex subdivision agreeing on the input. Only blocks of actual dependencies, middle blocks and buffers are used. The choice is part of the invariant reference data, **not** a recomputation from nearest remaining literals in a finite order. This proves the assertions.

## 5. Charts

Fix a finite atom set $V$. A **chart** $F$ is a subset of $V$ with a total order on it, including the empty chart. Write $F'\le F$ for restriction to a subset with its induced order, and $|F|$ for the number of atoms. A tagged word $x$ has its own chart $F_x$, ordering just its letters in their given sequence. It appears in $F$ exactly when $F_x\le F$.

We keep a finite set of token names. Each name $t$ has a chart $s(t)$ called its support. This is a bookkeeping support in the original **atoms**, not the least support in the swap lemma. We maintain the following conditions.

1. Chart $F$ carries exactly the tokens $t$ with $s(t)\le F$, in a linear order. On passage to $F'\le F$ the token order restricts.
2. For every word $x$ appearing in $F$ we have an increasing tagged word $h_F(x)$ on its tokens, not necessarily of the same tag as $x$. Every token in it has support $\le F_x$. The representation is unchanged on restriction to any subchart where $x$ still appears.
3. In each chart the simultaneous type of the representations is exactly the type of all the original tagged words appearing there, read in the order of that chart.

Initially take each atom as its own token with singleton support. Each chart uses its given order and every word represents itself.

The aim is a single total order of **all** names inducing the specified orders of every chart. Existence of such an order is not automatic from compatibility on intersections. We will repeatedly change the representations, preserving the three conditions.

## 6. Sorting one level

At the start of stage $k$, $1\le k\le |V|$, assume there is a single order on the tokens of support size less than $k$ inducing their orders in all charts. This is vacuous at the start of stage 1. We will obtain this assertion for support size at most $k$.

### 6.1. Choosing an order and a schedule

Choose a target order of *all current tokens* respecting every chart comparison of two tokens whose supports have union of size at most $k$ (union here and below counts distinct atoms). Keep the given global order on the smaller supports. For each chart $H$ of size $k$, insert the group of tokens with support exactly $H$ according to their order there and the cuts they have among the smaller tokens of that chart. This is possible because the latter already have the right order. Different exact size-$k$ groups impose no comparisons on one another: to coexist with union of size at most $k$ they would have to have the same underlying set and the same orientation. And all comparisons required with smaller tokens must already occur in $H$, by restriction. Insert any still larger tokens arbitrarily.

In each chart the tokens present at the start of the stage are now called **centers**. Give each center its own singleton block and add empty left and right buffers. Sort the centers into target order by the following schedule, moving whole blocks. Take the centers in target order, successively moving each to the end of the already finished prefix by adjacent interchanges to its left. The unprocessed centers stay in the original relative order. Thus every inversion is swapped exactly once, and the schedule is hereditary under deletion of centers: for each selected center it just crosses its unprocessed predecessors in reverse original order. Deleting a center removes exactly the interchanges involving it.

In particular for every interchanged pair $b,c$ of centers we have
$$
|\operatorname{atoms}(s(b))\cup\operatorname{atoms}(s(c))|>k .
$$
Indeed the pair was inverted in the starting chart and the target respects all the other required comparisons. The schedule concerns only the original centers, not the tokens created during the stage.

### 6.2. One interchange

Suppose the two consecutive blocks with centers $b,c$ are to be interchanged. Apply the swap lemma to the current **entire** token order of the chart: $B,C$ are the two blocks, $L,R$ all blocks on their respective outside flanks including the buffers. Carry all existing tokens through literally, retaining their names and blocks. Include all additional tokens of the lemma, whether or not currently used, and assign them to blocks by §4. Apply the lemma's word assignment to each current representation. It preserves the simultaneous type as required in condition 3.

For each additional token use the following fresh name:
$$
(k,b,c,\ \text{orbit label},\ \text{zoned dependency list of current names},\ H).
$$
Here $H$ is the restriction of the current atom chart to the union of the supports of $b,c$ and of all the dependency names. Set its support to $H$. In particular **both** centers are included even if there are no dependencies. The name is unambiguous: within a chart that ordered pair of centers is interchanged only once at this stage. Reuse of the same name in different charts is intentional. Every new token has support size greater than $k$.

Throughout this procedure each token in a nonbuffer block has support containing the support of its center, with the inherited order. This holds initially, is unchanged for literals, and for new tokens follows from the placement property: a nonbuffer anchor is a middle block or the block of a dependency. Hence if a representation of $x$ touches both middle blocks, its input tokens already account for the supports of both centers. Each new output token in that representation uses only dependencies in the input word, plus the two centers for its support. Consequently it still has support $\le F_x$. A representation not touching both blocks is unchanged. This proves the support part of condition 2 at every step.

### 6.3. Why the different charts agree

Run the construction separately in every chart, assigning the names just described at each step. Compare a chart $F$ with a subchart $F'$. Delete centers not in $F'$ and skip the interchanges involving them; by §6.1 this is the subchart schedule. At each matched time we claim that deleting tokens whose supports are not subcharts of $F'$ gives exactly the token order, blocks and representations of surviving words in the smaller construction. This holds at the start by the chart conditions, with empty buffers.

* At a skipped interchange at least one middle center is absent. Its whole block disappears by the block-support invariant. Every token newly created at this interchange disappears too, since its support includes that center. All older surviving tokens retain their restricted order and blocks. A surviving word cannot touch the absent block, so its representation is unchanged.
* At a retained interchange the four zones of the small input are precisely the restrictions of the four zones of the large input. Since the two centers survive, a newly created token survives exactly when all its dependencies do. The code description in §3 gives exactly the same tokens in the smaller construction, with identical names: the orientation $H$ on their support is also identical. This is where keeping **all** supported codes, not just coordinates actually used by existing words, matters. The order, placement into blocks and assignments to surviving representations commute with this deletion by §§3–4.

This proves the claim by induction, including when a surviving block has lost some, but not all, of its attached tokens. Buffers are never removed.

Now take the union of the names produced in all charts. Each occurs in precisely the charts extending its designated support: in a chart that produced it, restrict to the support itself by the proved deletion assertion, and then apply the same assertion from any other chart extending that support. This argument does not assume upward occurrence while defining fresh tokens. Every stage is finite, since the number of interchanges was fixed before the first one and the swap lemma has finite outputs. Conditions 1–3 are restored.

### 6.4. Progress

Every starting name has remained as the literal center of its block. Thus each chart now has its starting names in target order. All newly created names have support size greater than $k$. In particular the target order restricted to names of support size at most $k$ works simultaneously in all charts. Forget the block assignments; the next stage starts afresh with all tokens, including unused ones, as singleton centers.

## 7. Conclusion

After the last stage there is a common order on all tokens, since their supports are subcharts on $V$. Realize this finite order increasingly in $\mathbb Q$ and assign to each word $x$ its representation from $F_x$. In a chart containing a compatible family these are exactly its chart representations, so they have the prescribed joint type. The empty atom set is immediate from the initial data. The compactness argument in §2 gives the homomorphism $A^{\ne}\to A$, and the inclusion gives the other direction. This proves the theorem.
