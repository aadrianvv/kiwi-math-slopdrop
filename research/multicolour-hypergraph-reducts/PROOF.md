# First-order reducts of the generic finite-colour uniform hypergraph

Research draft. Proposed proof, pending independent review.

## 1. The statement

Let $r\ge1$ and let $C$ be a nonempty finite palette. Write $[I]^r$ for the set of $r$-element subsets of $I$. An $r$-diagram on $I$ is an arbitrary map $[I]^r\to C$. The domain of the generic structure $M=M(r,C)$ is countably infinite. Each unordered $r$-set has one colour, each colour is a separate relation, and every extension of a finite diagram by a fresh point is realized over the original diagram. One may include absence of an edge as a colour. There are no cross-edge constraints, no orders on edges, and no simultaneous independent lower arities.

We describe first-order reducts, allowing parameter-free first-order definitions and identifying reducts up to interdefinability on the given set. Equivalently one describes closed permutation groups $K$ containing $\operatorname{Aut}(M)$, with pointwise convergence topology. Indeed the extension property gives homogeneity by back-and-forth. Tuple orbits of $\operatorname{Aut}(M)$ are precisely the finitely many diagrams with equalities in each arity. An overgroup is oligomorphic too. Its invariant relations are definable in $M$, and the orbit relations of a closed group recover it. The usual $\omega$-categorical definability theorem then gives the equivalence.

For a palette $D$, a **gauge** on $I$ is a family of permutations $p_e\in\operatorname{Sym}(D)$ for $e\in[I]^r$. It acts edge by edge:
$$
(pA)_e=p_e(A_e).
$$
A **star** on $J\subseteq I$ with label $g$ acts by $g$ on every edge containing $J$, and by the identity elsewhere. The empty core gives global colour permutation.

**Theorem A (gauge description).** For every such $K$ there are a partition of $C$ into classes, with $D$ the set of classes, and subgroups
$$
D_i\le\operatorname{Sym}(D)\quad(0\le i<r)
$$
such that two injective tuples indexed by the same finite set $I$ are $K$-equivalent exactly as follows:

1. Project both diagrams to the palette $D$.
2. The two projected diagrams must differ by a product of stars on $I$, where every core of size $i$ uses a label in $D_i$.

In particular there are only finitely many first-order reducts up to interdefinability. This proves the Thomas conjecture [T91] for these structures. The converse realization and the exact conditions for a **unique** list of subgroup data are separate; Theorem A does not need them.

The cases $|C|=2$ with arbitrary $r$ and $r=2$ with arbitrary finite $|C|$ are prior work, of Thomas [T91, T96] and Bennett [Be; CT, §§5–6] respectively. We claim neither as new. Our purpose is the simultaneous arbitrary-colour and arbitrary-uniformity statement, in particular $r\ge3$, $|C|\ge3$. We use a structural Ramsey canonicalization on the vertices outside a finite set of constants, as in the general approach to reducts surveyed in [HK, §6.4.1]. The key step is to turn that canonical information into **universal** colour permutations, including for edges partly on the constants. The proof works without assuming a permutation on colours commutes with any other such permutation.

## 2. Reducing the palette

For finite index sets $I$ write $A\sim_I B$ if injective tuples realizing $A,B$ are in the same $K$-orbit. This does not depend on the chosen realizations by homogeneity. The relations are equivalence relations, invariant under simultaneous relabelling, preserved by restriction, and have the following extension property:
$$
A\sim_I B,\quad A'|_I=A\quad\Longrightarrow\quad
\exists B'\quad B'|_I=B,\quad A'\sim_{I'} B' \qquad(I'\supseteq I).
\tag{1}
$$
Indeed extend the input arbitrarily and apply an element of $K$ matching the original tuples.

Say two colours are interchangeable if changing one edge between them always gives equivalent diagrams, on **every** finite set and in **every** context. This is an equivalence relation by transitivity of $\sim_I$. Project to its set of classes $D$. Equivalence of projected diagrams is well-defined, because within a class one can change one edge at a time. It has the same properties, including (1), and distinct colours in $D$ cannot be interchanged in all contexts. In what follows, all diagrams and equivalences are on the reduced palette $D$, and we omit the subscript $I$ where clear. If $D$ has one element the assertion is immediate.

A gauge on a finite index set is **admissible** if $A\sim pA$ for every diagram $A$ there. Admissible gauges form a group: for products use transitivity, and for inverses use bijectivity and symmetry. They restrict to admissible gauges since any diagram can be extended arbitrarily. On a fixed countably infinite set $\Omega$ let $P$ consist of the gauges with every finite restriction admissible. It is a closed subgroup of $\operatorname{Sym}(D)^{[\Omega]^r}$ invariant under all permutations of $\Omega$, using the product topology with discrete factors. We identify any countably infinite index set with $\Omega$ when convenient.

## 3. Canonical output over constants

Fix $A\sim B$ on a finite set $F$, with $|F|\ge r$. We shall produce a gauge in $P$ restricting to one taking $A$ to $B$. Think of $F$ as the constants. On $F\sqcup O$, where $O$ is a finite linearly ordered set of outside vertices, every extension of $A$ is specified by freely chosen labels
$$
x_U\in D^{[F]^{r-|U|}},\qquad
x_U(J)=\text{colour of }J\cup U,
\qquad U\subseteq O,\quad 1\le |U|\le r.
$$
We write $x_\varnothing=A$. A **local rule** on outside vertices specifies output labels $y_U$ for every $O$ and every assignment of the $x_U$, where $y_\varnothing$ is fixed and each $y_U$ for nonempty $U$ depends only on the ordered labelled diagram on $U$, namely the $x_V$ for nonempty $V\subseteq U$, indexed using the order on $U$. In particular it has no access to the order positions outside $U$. We want input and output diagrams to be equivalent on the entire set $F\sqcup O$.

**Lemma 1.** Such a local rule exists with $y_\varnothing=B$.

**Proof.** We use the Ramsey property for finite ordered sets carrying one of finitely many colours on each subset of each size $1,\ldots,r$, independently. This is the ordered relational Ramsey theorem [NR; EHN, Theorem 1.1]. To see the complete-colouring version, encode colours as predicates of increasing tuples, take an ambient ordered relational witness for the designated small and large patterns, and keep all copies of the large one. Where an increasing tuple is in such a copy it has the prescribed unique colour, consistently on intersections. Fill other tuples arbitrarily. Any colouring of embeddings in the completion pulls back on the ambient embeddings inside the preserved copies, with arbitrary colours on the others, so the ambient conclusion applies. For more than two colours one can iterate the two-colour statement.

For each $m\ge r$, take an ordered labelled set containing every ordered outside pattern of size at most $m$ (by disjoint union and arbitrary completion). Use the Ramsey property successively for the finite list of patterns on one through $r$ vertices. This gives a larger ordered labelled set in which, for any assignment of output labels to subsets of these sizes, there is a copy of the chosen set on which each output label depends only on the input pattern of its subset. Here an output label is just a colour in the appropriate finite set $D^{[F]^{r-|U|}}$; the successive applications are made by building witnesses backwards and taking subcopies forwards.

Adjoin $F$ to this larger input. By (1) choose an equivalent output extending $B$. Restrict to the homogeneous copy. Its outputs define a table for every nonempty outside pattern of size at most $r$, giving equivalence on all inputs of size at most $m$ by restriction. The number of possible tables is finite independently of $m$. One occurs for arbitrarily large $m$ and gives the assertion. $\square$

## 4. Normalizing one layer at a time

**Lemma 2.** If $A\sim B$ on $F$ then some member of $P$ sends $A$ to $B$ on $F$.

**Proof.** Take the local rule from Lemma 1. At each stage it gives equivalent input and output diagrams. The output on $F$ is a fixed diagram obtained from $B$ by restrictions of gauges in $P$. Process $s=r,r-1,\ldots,1$. At the start of stage $s$ assume the output agrees with the input on all edges with more than $s$ outside vertices. We show how to force agreement also at $s$ while retaining locality. Throughout, edge permutations are applied to the current output, but a rule still takes the **original input** as its argument.

Fix $J\in[F]^{r-s}$, $U\in[O]^s$, and a pattern $L$ of labels on all nonempty **proper** subsets of $U$. Write $q_J(L,t)$ for the output $y_U(J)$ when $x_U=t$ and the proper pattern is $L$. We first claim that
$$
q_J(L,t)=q_J(L,t')\quad\Longrightarrow\quad t(J)=t'(J).
\tag{2}
$$
Otherwise the two distinct colours $t(J),t'(J)$ would be interchangeable in **all** diagrams. To prove this, consider an arbitrary context for changing the one edge $J\cup U$ on $J\sqcup O$, enlarging $O$ arbitrarily and ordering it as desired. Every context can be put in this form by relabelling. The two diagrams can be extended to inputs on $F\sqcup O$ with the given pattern $L$, using $t,t'$ on $U$ and identical labels elsewhere. Indeed every visible edge on $J\sqcup O$ has at least $s$ outside vertices, so $L$ is entirely hidden; among the coordinates of $x_U$ only the one indexed by $J$ is visible. The two outputs restricted to $J\sqcup O$ are identical. Edges of larger outside size are unchanged; at size $s$ the designated edge has equal outputs by hypothesis and all other labels use no $x_U$ by locality. Restriction, symmetry and transitivity now give the forbidden interchange. This proves (2).

For fixed $J,L$, the sets of possible outputs for different values of $t(J)$ are therefore nonempty and disjoint. Their number is $|D|$, so each is a singleton and
$$
q_J(L,t)=\sigma_{J,L}\big(t(J)\big),\qquad
\sigma_{J,L}\in\operatorname{Sym}(D).
\tag{3}
$$
The permutation does not use the rest of $t$.

Fix any ordered outside set $O$ and any assignment of its lower labels $x_V$, $1\le |V|<s$. Write $L_U$ for their pattern on the proper subsets of $U$. On $J\sqcup O$ put the gauge
$$
\gamma_J(J\cup U)=\sigma_{J,L_U}\quad (|U|=s),
\qquad \gamma_J(e)=1\quad(J\not\subseteq e).
\tag{4}
$$
This is admissible. Every diagram on $J\sqcup O$ can be extended with those lower labels, since they are hidden. On restriction back to $J\sqcup O$ the output equals exactly (4) applied to the input by (3) and the previous normalizations. The assertion is universal in the visible input colours, even though the gauge was designed using the hidden labels.

It is not enough to know admissibility on $J\sqcup O$. To lift this gauge over **all** the constants, treat $F\setminus J$ as extra outside vertices when applying (4), using disjoint dummy copies ordered in a fixed order before $O$. Retain the original lower labels on subsets wholly in $O$ and assign fixed default labels on every lower subset touching a dummy, depending just on its size. Construct (4) on $J$ and these enlarged outside vertices, then rename the dummies back to $F\setminus J$. This gives an admissible gauge on $F\sqcup O$. Its restriction to $F$ is fixed, independent of $O$ and the input, and extends to a member of $P$: take a countable list of additional outside vertices and consistent default lower labels, and apply (4) on finite subsets. In fact each of the finite gauges constructed here extends by continuing the lower labels arbitrarily.

Correct the current output by the inverses of these lifted gauges for **all** $J\in[F]^{r-s}$ in a fixed order, computed from the input. Each correction preserves equivalence to the input. No edge with more than $s$ outside vertices contains such a $J$. On an edge with exactly $s$, the only contributing $J$ is its entire set of constants. Thus the corrections give agreement at size $s$. They may change outputs at smaller sizes. For an edge whose actual outside part is $V$, every applied permutation there uses only labels on subsets of $V$ and the fixed dummy information. This includes the order information because all dummies precede $O$. The resulting rule is still local, although it need not yet be bijective at any smaller layer. Its output on $F$ has changed only by restrictions of members of $P$.

After the final stage every nonconstant edge is unchanged. If the fixed output on $F$ differs from $A$ on an edge $e\subseteq F$, restrict to $e$ and arbitrary outside vertices. This would again interchange two distinct colours in every context, since there is only one all-constant edge on this restriction. Therefore the final output on $F$ is $A$. Invert the product of the corrections on $F$ to obtain the claim. Sets $F$ of size less than $r$ require no change. $\square$

**Rank-three check.** For triples and three colours, at $s=2$ the labels of single outside vertices specify colours against pairs of constants. These are invisible upon keeping just the single constant $i$ of the edge $iuv$. A collision at $iuv$ could change the entries of $x_{\{u,v\}}$ at all other constants; none are retained. The earlier correction at $s=3$ might have used that entire vector when evaluated at $iuv$, so (2) is applied to the **corrected** rule, not just to its initial version. In lifting the resulting switch at $i$, each other constant $j$ receives a dummy singleton label. An edge $iju$ can therefore be changed by both lifted switches at $i,j$ in a specified order, but using only the singleton label of $u$. This is exactly what is allowed before the $s=1$ test. The argument does not infer simultaneous commutativity of these corrections.

## 5. Extracting stars

**Lemma 3.** Let $P$ be any closed subgroup of $L^{[\Omega]^r}$ invariant under permutations of the countably infinite set $\Omega$, with $L$ a finite group. It is topologically generated by the stars that it contains, allowing also cores of size $r$.

**Proof.** Fix $p\in P$ and a finite set $I\subset\Omega$. By the infinite Ramsey theorem thin an infinite subset of $\Omega\setminus I$ so that, for each $T\subseteq I$ of size at most $r$, the label on $T$ together with $r-|T|$ points from the subset is constant. The gauge $q$ on all of $\Omega$ whose value on $e$ is this label for $T=e\cap I$ belongs to $P$: every finite restriction is realized by a relabelling of $p$ fixing $I$, and $P$ is closed. It agrees with $p$ on $I$.

Process $T\subseteq I$ of size at most $r$ by increasing size, starting with $\varnothing$. At its step the current $q$ still depends only on the intersection with $I$, and has identity value at every proper subset of $T$. Let $g$ be its current value for intersection $T$. The pure star on $T$ with label $g$ belongs to $P$: take a limit of relabellings fixing $T$ and moving the remaining finitely many points of $I$ outside every fixed finite set. The intersection seen on each fixed edge is eventually exactly its intersection with $T$. Multiply by the inverse star, making the value at $T$ trivial and preserving all earlier normalizations. At the end the family is the identity. Thus $p$ on $I$ is a product of restrictions of stars in $P$, as required. $\square$

More generally, the same extraction works for a family already depending only on intersection with $I$; the peeling uses only stars with core inside $I$.

Apply this to $P$ from §2. A star with core size $r$ and a nontrivial label would interchange some two colours in every context, so is impossible. For each $0\le i<r$ let $D_i$ be all labels of stars on a fixed $i$-set belonging to $P$. This is a subgroup and is independent of the chosen set by symmetry. Lemma 2 and Lemma 3 show every equivalence of diagrams is attained by the indicated stars. Conversely all products of such stars are admissible by definition of $P$. This proves Theorem A. $\square$

## References

* [T91] S. Thomas, [Reducts of the random graph](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/reducts-of-the-random-graph/CACCC61310D1164F82FC166F55D3EE42), *Journal of Symbolic Logic* 56 (1991), 176–181.
* [T96] S. Thomas, [Reducts of random hypergraphs](https://doi.org/10.1016/0168-0072(95)00061-5), *Annals of Pure and Applied Logic* 80 (1996), 165–193.
* [Be] J. H. Bennett, *The reducts of some infinite homogeneous graphs and tournaments*, PhD thesis, Rutgers University (1996). For the multicolour graph classification see the account by Cameron and Tarzi [CT, §§5–6].
* [CT] P. J. Cameron and S. Tarzi, [Switching with more than two colours](https://www.sciencedirect.com/science/article/pii/S0195669803000970), *European Journal of Combinatorics* 25 (2004), 169–177.
* [NR] J. Nešetřil and V. Rödl, *Partitions of finite relational and set systems*, Journal of Combinatorial Theory, Series A 22 (1977), 289–312.
* [EHN] D. M. Evans, J. Hubička and J. Nešetřil, [Ramsey properties and extending partial automorphisms for classes of finite structures](https://arxiv.org/pdf/1705.02379#page=4), Theorem 1.1.
* [HK] J. Hubička and M. Konečný, [Twenty years of Nešetřil’s classification programme of Ramsey classes](https://arxiv.org/pdf/2501.17293#page=42), §6.4.1.
