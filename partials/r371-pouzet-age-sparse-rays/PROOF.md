# Finite-subset orders in ages without a ray through infinitely many vertices of infinite degree

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This is a **restricted case** of the age problem, not a solution for arbitrary graph ages.

## 1. Statement

Use induced-substructure embeddings in a fixed finite relational signature, and countable, possibly finite, structures. Write $\mathcal A(M)$ for the age of $M$, the poset of isomorphism types of its finite induced substructures under these embeddings. Nullary data can be suppressed since they are fixed in an age. The Gaifman graph has the elements as vertices; two distinct vertices are adjacent if they occur together in a relation tuple. A ray means an infinite sequence of distinct vertices joined consecutively by edges; it need not be induced. Let
$$
 \mathcal F=([\mathbb N]^{<\omega},\subseteq).
$$

**Theorem.** Suppose that either

1. the signature has arity at most two, and no ray of the Gaifman graph visits infinitely many vertices of infinite degree; or
2. the signature has arbitrary finite arities, and the Gaifman graph has no ray.

If $\mathcal A(M)$ is not well-quasi-ordered, then for **every** $D\in\mathcal A(M)$ there is an order embedding of $\mathcal F$ into $\mathcal A(M)$ all of whose values contain $D$. In particular $\mathcal A(M)$ is wqo if and only if it does not embed $\mathcal F$.

The first case includes all locally finite graphs with no global bound on degrees and allows infinitely many vertices of infinite degree. The hypothesis concerns the **countable representing structure**, not its finite restrictions. The conclusion is intrinsic to the age. In the graph case the same conclusion holds if the complement has such a representation, by complementation.

Pouzet [P, slide 19] asks the question for finite signatures, and Pouzet and Zaguia [PZ, Problem 1 and Section 6.1] ask it for graph ages. The motivating issue is that an antichain gives many hereditary subclasses at once, but producing many **ages**, i.e. directed hereditary subclasses, is not automatic. Here we embed the finite-subset order itself. In particular if $X_F$ denotes the value at $F$, then
$$
 S\ \longmapsto\ \bigcup_{F\in[S]^{<\omega}}\downarrow X_F
$$
embeds the full power set in the poset of subages. The unions are directed, and a missing index is detected by its singleton. Conversely any countable wqo has only countably many downsets, by finite bases for complements, and its downsets have no infinite strictly descending chain. This gives the corresponding equivalences in [P, slide 19] under our hypotheses.

## 2. Two reductions

Call $M$ **bad** if its age is not wqo and for some $D$ the strengthened conclusion about $\mathcal F$ fails. We will use this definition in all finite relational signatures, including extensions by finitely many symbols.

### 2.1. Connected pieces

If a structure is a disjoint union of finite pieces $B_i$ with connected Gaifman graphs and those pieces form an infinite antichain, taking unions of finite sets of them realizes $\mathcal F$. It suffices that the pieces have disjoint vertex sets with no relation tuple in their induced union meeting two pieces, since a connected piece must embed within one target piece.

We use also cancellation for adjoining the same finite disjoint structure $C$:
$$
 A\sqcup C\ \hookrightarrow\ B\sqcup C
 \quad\Longrightarrow\quad A\ \hookrightarrow\ B.
$$
Identify the copies of $C$ and iterate the injection on each element of $A$ until it reaches $B$. This happens in finite time by finiteness and injectivity, and exit points are distinct. Each connected component of $A$ moves together, so within a component all data are preserved and reflected. For a tuple meeting different components, if the exit times are all equal this follows by the common iterate. Otherwise, pulling the exit points back as many steps as the shortest exit time puts some entries in $A$ and some in $C$, so there is no relation tuple there, hence none on the exit points. This proves cancellation.

**Lemma 1.** If $M$ is bad, the structure induced on some connected component of its Gaifman graph is bad.

**Proof.** There is an antichain of finite connected induced substructures. Indeed otherwise the connected members of the age would be wqo, since there are no infinite strict descents. Listing the finitely many connected components of each member and applying Higman's lemma would give wqo of the entire age. Fix occurrences of a connected antichain in $M$. If they meet infinitely many ambient components, choose them from distinct components disjoint from a fixed occurrence of $D$. Taking finite disjoint unions together with that occurrence realizes the required order embedding by cancellation. This works for every $D$.

Otherwise a single ambient component contains an infinite antichain. If it is not bad, apply the strengthened conclusion there, prescribing the part of a fixed occurrence of $D$ in that component. Add the part of $D$ outside that component as a fixed disjoint summand, and use cancellation again. This too works for every $D$, proving the lemma. $\square$

### 2.2. Finite separators and guards

The following device avoids treating fixed points in a representation as though arbitrary embeddings had to preserve them.

**Lemma 2.** Suppose $M$ is bad and $S$ is a finite vertex set. There is a bad connected structure $N$ on a subset of $M\setminus S$, with a finite relational signature of no greater maximum arity, whose Gaifman graph is a subgraph of that of $M$. In the binary case it is the induced graph on that subset.

**Proof.** Delete vertices of $S$ one at a time whenever their deletion leaves the age unchanged, until no further such deletion is possible. Write $M'$ for the result. It is still bad, with exactly the same age. For each surviving $s\in S$ choose a finite diagram $D_s$ present in $M'$ but absent after deleting $s$. Let $K_s$ be the intersection of the vertex sets of all its copies in $M'$. This is a finite set containing $s$. Finitely many such copies already have intersection $K_s$: start with one copy and for each of its vertices outside the intersection take a copy omitting that vertex.

Let $K$ be the union of these $K_s$, and let $B$ be the finite union of the chosen witness copies. The empty unions are allowed. For any embedding of any finite substructure containing $B$ back into $M'$, the images of the copies witnessing $K_s$ have common intersection equal to the image of $K_s$. That intersection contains $K_s$ by its definition and has the same size, so it equals $K_s$. Thus $K$ is preserved **setwise**.

Form a structure $R$ on $M'\setminus K$, retaining its induced structure and adding all relations obtained by fixing some argument places in the original relations to specified elements of $K$, leaving at least one place free. In particular these data encode all interactions with $K$ under a map fixing it pointwise. There are only finitely many new symbols. If $R$ had wqo age, so would $M'$: in any sequence pass to a common intersection with $K$, and use the comparisons of the remainders in $R$. Thus its age is not wqo.

Suppose $R$ is not bad. Fix any desired diagram $D$ from the age of $M'$ and one occurrence. Request the order embedding in $R$ with all its values containing the marked restriction to the vertices of $B$ and this occurrence outside $K$. Realize the resulting values as finite subsets $Y_F$ for $F\in[\mathbb N]^{<\omega}$. Restore $K$ and forget the marks, writing $H_F$ for the original-language structure on $K\cup Y_F$. Each $H_F$ contains $D$ and a copy of $B$ by a map fixing $K$. Consequently every embedding $H_F\to H_T$ permutes $K$: apply the guard argument to that copy of $B$. There is an embedding fixing $K$ pointwise exactly when $F\subseteq T$, by the construction of $R$.

Here is the finite-permutation argument giving order reflection after forgetting the marks. Restrict indices to
$$
 \{b\cup F:F\in[L]^{<\omega}\},
$$
where $b$ is finite and $L$ infinite and disjoint from $b$, initially $b=\varnothing$, $L=\mathbb N$. Refinements may put finitely many elements of $L$ into the base and shrink the remaining infinite set. For a fixed permutation $\sigma$ of $K$, there is a refinement on which no embedding inducing $\sigma$ gives a false comparison. Otherwise choose a false comparison $b\cup F\to b\cup T$ inducing $\sigma$, and $i\in F\setminus T$. Put $T$ into the base and remove $T\cup\{i\}$ from the tail. Each subsequent false comparison can be composed with the preceding one by inserting a pointwise-$K$-fixing embedding from the previous target into the next source, since the index sets are nested at that junction. After each step put the target into the base and shrink the tail, never reintroducing $i$. After $\operatorname{ord}(\sigma)$ comparisons the composite fixes $K$ pointwise although $i$ belongs to the initial source but not the final target. This contradiction proves the refinement assertion.

Treat the finitely many permutations successively; a property already obtained survives restriction. Reindexing the remaining tail now gives the required order embedding above $D$ in $\mathcal A(M')$. This contradicts badness, so $R$ is bad. Lemma 1 gives a bad connected component of $R$. All its Gaifman edges were present in $M$, and in arity at most two the new symbols are unary so the graph on these vertices is unchanged. $\square$

## 3. A ray forced by failure

Suppose a bad structure exists. By Lemma 1 we can start with a connected bad structure $M_0$. Enumerate its vertices. Given connected bad $M_n$ with vertex $x_n$ (initially arbitrary), apply Lemma 2 with $x_n$ and all vertices still present among the first $n$ of the enumeration. Obtain a connected bad $M_{n+1}$ on a strictly smaller set. In the Gaifman graph of $M_n$ take a shortest path from $x_n$ to this new set, calling the terminal vertex $x_{n+1}$. The path has positive length and meets the new set only at its last vertex. All later segments lie entirely in the new set, so concatenation gives a ray of the original Gaifman graph $G$ of $M_0$. The sets $V(M_n)$ contain the corresponding tails of this ray and eventually avoid each fixed finite vertex set.

This already proves the rayless assertion for arbitrary finite signatures. In the rest of the proof the signature is binary, so the Gaifman graph of every $M_n$ is $G[V(M_n)]$, although its vertex data can include extra labels.

## 4. What happens on the finite-degree tail

In a binary structure, restricting to a vertex set induces exactly the restricted Gaifman graph, and every induced-structure embedding is an induced-graph embedding. Thus a family of pairwise anticomplete finite connected sets whose induced **graphs** are an infinite antichain already gives the finite-subset conclusion in the structure, even above any prescribed $D$. To check this, keep a fixed occurrence of $D$, discard witnesses meeting it, and group the remaining witnesses into packets of $|D|+1$ distinct witnesses per index. Use the induced structure on $D$ together with the packets for the chosen indices. Inclusion gives embeddings. If an index is missing in the target, then at least one of its source witnesses must avoid the target copy of $D$ under any putative embedding. By connectedness it must then embed in a single target witness, impossible. This argument does **not** require that the witnesses avoid neighbours of $D$. An identical packet argument works with an antichain of connected binary structures even if their Gaifman graphs are comparable.

Let $U$ be the set of vertices of **finite degree in $G$**, and suppose our ray eventually lies in $U$. Its tail lies in a connected component $C$ of $G[U]$, which is locally finite. We do not assume that the corresponding component of $G$ is locally finite.

First, $C$ cannot contain infinitely many vertices of degree at least three **in $C$**. For if so, it contains a sequence of mutually anticomplete finite connected witnesses as follows. Take endpoints of degree at least three at arbitrarily large distance in a locally finite connected component with infinitely many such vertices; this is possible since finite-radius balls are finite. Use a shortest path between them and add two extra neighbours of each endpoint. At large distances the four added vertices are distinct and outside the path. In the induced graph only the four added vertices and path vertices within two steps of an end can have degree at least three, by shortestness. Both endpoints do have degree at least three. Delete the closed neighbourhood **in $C$** of this finite witness. After any finite number of stages there is still a component with infinitely many vertices of degree at least three: deleting finitely many vertices creates only finitely many components in a connected locally finite graph and alters only finitely many degrees. Repeat with distances tending to infinity.

Thin so that the number of degree-at-least-three vertices is constant and the maximum distance between two of them is strictly increasing. This is possible by the uniform bound of ten and the endpoint distances. An induced embedding must map those vertices bijectively onto their counterparts, so the maximum of their target distances could not increase. Taking orders of the witnesses also strictly increasing gives an antichain.

The packet argument rules out this antichain since $M_0$ is bad. Thus there are only finitely many branch vertices in $C$. Along the tail in $C$, every vertex sufficiently far along has exactly its predecessor and successor as neighbours in $C$. No finite-degree vertex outside $C$ can meet it, since $C$ is a component of $G[U]$.

Consider vertices of infinite degree in $G$ adjacent to this tail. Only finitely many can meet it at two or more positions. Otherwise choose successively distinct such vertices with pairs of neighbours at strictly increasing, disjoint intervals of tail positions. At each stage only finitely many vertices are ruled out by the initial segment already used, because the tail vertices have finite degree in $G$. Replace each intervening segment by the two edges through the chosen vertex. This gives a ray through infinitely many vertices of infinite degree, contrary to the hypothesis.

If infinitely many vertices of infinite degree each meet the tail at just one position, thin them by infinite Ramsey to an independent set: an infinite clique would itself give a forbidden ray. They can be chosen at distinct and arbitrarily late tail positions, again by finiteness of the degrees there. Choose pairs at increasing distances on the tail. In each case take the tail interval between the two positions, with one extra tail vertex at either end, and add the two independent neighbours. Leave gaps between successive intervals so the resulting graphs are pairwise anticomplete. They have exactly two degree-three vertices at strictly increasing distances, hence are an antichain by the same argument as before. The packet argument again contradicts badness.

There are therefore only finitely many vertices of infinite degree meeting this tail. Deleting them and a single preceding tail vertex isolates a terminal ray as a component of the remaining graph. For all sufficiently large $n$, $V(M_n)$ misses this finite blocker and still contains a tail of our constructed ray. By connectedness its induced graph is then a ray.

Finally a binary structure on a ray cannot be bad, even with arbitrary finite vertex and edge data. Otherwise take an antichain of connected finite restrictions, as in Lemma 1. They are intervals. Only finitely many of their chosen occurrences can start in any fixed initial segment, since intervals with the same start are nested. We can therefore select mutually separated intervals, contradicting badness by the packet argument. This contradicts the choice of $M_n$ and completes the proof. $\square$

## References and scope

* [P] M. Pouzet, [ALGOS 2020 open problems, slide 19](https://algos2020.loria.fr/wp-content/uploads/2020/08/openprob-27-18h-maurice-pouzet.pdf#page=19), on the reverse implications for ages in finite signatures.
* [PZ] M. Pouzet and I. Zaguia, [Hereditary classes of ordered sets of width at most two](https://arxiv.org/pdf/2112.02633), Problem 1 and the discussion around Lemma 49 and Corollary 50. That corollary treats the width-two setting and associated classes. The assertion here concerns a different hypothesis.

We have not eliminated counterexamples with rays through infinitely many infinite-degree vertices. Nor does the finite-separator reduction permit replacing a countable model by its hereditary family while ignoring which finite diagrams occur jointly.
