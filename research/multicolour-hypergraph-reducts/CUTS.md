# Cut schedules and reducts retaining a generic order

Research draft, pending independent review. This note proves an order-preserving result for **arbitrary** singleton types. The rank lemma allows a controlled movement of the order for use in a further argument; it does not assume the whole overgroup keeps the order.

## 1. Setup

Let $\mathcal A$ be a free-amalgamation age of finite structures in a finite relational language $L$, with arbitrarily large members. Give them arbitrary linear orders. Let $M$ be the Fraïssé limit of this ordered age. The order $<$ is part of the structure, not just a tool for Ramsey theory. Write $r=\max(\{2\}\cup\{\text{arities in }L\})$, ignoring nullaries.

**Theorem.** There are only finitely many closed groups
$$
 \operatorname{Aut}(M)\le K\le\operatorname{Aut}(M;<)
$$
with a bound depending only on $L$. Equivalently there are only finitely many first-order reducts up to interdefinability **in which the order is still definable**.

This is a superposition problem in the sense of [Bodirsky–Pinsker–Pongrácz, *The 42 reducts of the random ordered graph*, p. 2](https://arxiv.org/pdf/1309.2165#page=2). Their classification, including overgroups moving the order, gives much more for that particular graph. [Linman–Pinsker, §1.4](https://arxiv.org/pdf/1405.4297#page=2) treat the superposition of two linear orders, not a second free-amalgamation age. The convex order on the equivalence example in [Pongrácz, §7 and Appendix B](https://hexagonmath.org/pdf/2611.00444v1#page=20) is not an independent generic order. Results on [finite length of permutation modules, e.g. §7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.82/LIPIcs.LICS.2026.82.html) are not used as first-order finiteness theorems.

For now let $K$ be **any** closed overgroup of $\operatorname{Aut}(M)$ in the symmetric group. Use its equivalence $\sim$ on finite labelled ordered diagrams, defined by orbit of the realizing tuple. It respects relabelling and restriction, and if $A\sim B$, any finite extension of $A$ has an equivalent output extending $B$ by homogeneity and the group action. These equivalences determine $K$ by closedness; oligomorphicity gives the usual reduct correspondence. All of this is as in [FREE, §1](FREE-AMALGAMATION.md), now including the order in diagrams.

For a fixed order on a finite set $I$, let $\mathcal A(I)$ denote all its $L$-diagrams in the age, carrying that order. Call a map admissible if every output is equivalent to its input. A local map commutes with order isomorphisms and restriction. In the finite monoid of admissible **order-preserving** local endomaps choose a minimal idempotent $\rho$: minimize
$$
 \sum_{k=1}^r |\rho(\mathcal A([k]))|
$$
and take an idempotent power. Indeed a label on any support, meaning every fact of exactly that support, uses at most $r$ vertices by locality, so tables are finite. Denote the fixed diagrams by $\mathcal D(I)$. They are hereditary under restriction. An admissible order-preserving local endomap of these reduced diagrams is bijective on each $\mathcal D(I)$ by precomposition with $\rho$ and minimality on sizes at most $r$, then injectivity by restriction on larger sizes. We never require free amalgamation of reduced diagrams.

## 2. Marked maps with cuts

A **template** is a finite ordered word of slots. Some slots are distinguished singletons called marks, others are cells occupied by arbitrary finite ordered lists, possibly empty. The input word has at least one cell before the first mark, after the last mark and between consecutive marks; with no marks it has at least one cell. Thus any placement on a subset of an ordered set can be extended to the whole set without adding marks. A decoration of an input is a decomposition in this word; in particular consecutive cells specify cuts.

A template rule acts on **all** reduced diagrams so decorated. The output uses the same vertices, and has a prescribed rearrangement of the slots, with a prescribed sign (keep or reverse) inside each cell. This prescription does not depend on the $L$-diagram. It may just leave the order unchanged. The output word need not have cells in every gap. Require:

1. the output is reduced for its output order and is equivalent to the input;
2. the rule commutes with isomorphism of decorated inputs and restriction to subsets containing all marks, retaining cell names even when a cell empties;
3. on every subset missing a mark, the entire induced ordered diagram is unchanged.

We allow at most $r$ marks. For fixed words there are finitely many possible tables: an affected support must contain all marks, and the decorated diagram on the support then suffices. The term “order-preserving rule” below means its output word and all cell directions are unchanged.

**Lemma 1 (cut schedule).** Every template rule is bijective from reduced diagrams on each fixed decorated ordered set to all reduced diagrams on that same set with the prescribed output order. The inverse is admissible and commutes with the corresponding restrictions, including the identity condition when a mark is absent.

**Proof.** These two finite sets have equal cardinality by ordered relabelling. If injectivity fails it fails on a decorated set of size $k\le r$: take a support distinguishing two inputs with the same output. All marks must be on this support by condition 3. Fix that failing decoration on $k$ positions.

On $n$ ordered points, $n\ge k$, arrange a finite schedule as follows. List all $k$-subsets of the underlying labelled set. At the turn of $U$, put the failing decoration on $U$ in its **current order** and extend it to the whole current order. Apply the rule. These choices can all be made in advance independently of the $L$-diagram, because every order change is prescribed by the decoration. The cell condition in the input word guarantees extendibility, including when points of $U$ that started adjacent are no longer so.

The schedule induces, on each subset $V$, an admissible map between its reduced diagrams with its initial and final induced orders. Steps missing a mark on $V$ act identically there; other steps are the indicated restricted rules. These maps commute with further restrictions and are defined on all reduced diagrams on $V$. They need not yet be uniform across subsets. At every $k$-subset one step is noninjective on its full finite domain, by construction. The successive sets have the same cardinality throughout, so the composite has smaller image than that cardinality. This argument makes no assumption that the preceding steps were injective or that steps commute.

For each $1\le j\le r$ colour the $j$-subsets by their induced map tables including the output order permutation, expressed in the original increasing enumeration. There are only finitely many colours independently of $n$. For every large $m$, choose $n$ so large that ordinary finite Ramsey gives $m$ positions homogeneous simultaneously in these sizes. By taking a recurring list of tables for unbounded $m$, we obtain an admissible global local map $h$ on reduced diagrams: use the maps on subsets of the homogeneous positions. Their restrictions to supports determine them on every size, independently of which sufficiently large witness was used. They remain admissible because the restricted schedules themselves are admissible.

All ordered pairs either retain their order throughout the **net** map $h$ or all are reversed, by homogeneity of the pair colour. Thus $h^2$ is an admissible order-preserving local endomap, applying $h$ the second time with the new order. Its image rank at $k$ is still deficient, contrary to §1. This proves bijectivity. The restriction identities pass to inverses by composing with the bijections on each side, and equivalence is symmetric. $\square$

In particular even an inverse whose **input** word now lacks cells in a gap is available on the corresponding decorated diagrams. We never apply the scheduling argument to such a deficient input word.

## 3. Eliminating excess cuts

**Lemma 2.** Every order-preserving template rule can be implemented by a finite product of order-preserving template rules with the same marks and at most $3r+1$ cells, applied using coarsenings of its cell assignment.

**Proof.** If there are more cells than this, choose $r+1$ disjoint consecutive cell pairs $(a_i,b_i)$, never crossing a mark. Indeed in each gap with $d$ cells we can take $\lfloor d/2\rfloor$ disjoint pairs and at most $r+1$ gaps each waste one cell.

Start with the given rule $T_0$. At step $i$, define $C_i$ by evaluating $T_{i-1}$ with cell $a_i$ empty and all its vertices placed at the start of $b_i$. This changes none of the actual input order. It is a rule using the coarser template with that pair merged, pulled back to the original decoration. By Lemma 1 it is invertible. Set
$$
 T_i=T_{i-1}\circ C_i^{-1}.
$$
This rule is the identity whenever $a_i$ is empty, and retains that property for every earlier $a_j$, since collapsing this pair does not put any vertex into those cells. All rules in this calculation preserve the actual order; the original decoration remains available at each step. Any support of size at most $r$ misses some $a_i$; on a support missing a mark the rule is already the identity. Hence $T_{r+1}$ is the identity everywhere by restriction. The successive factorizations write $T_0$ using rules with one fewer cell. Induction proves the claim. $\square$

## 4. Canonical choices over a finite old set

For $A\sim B$ on old vertices $F$ with both endpoints reduced in their own orders, consider all raw ordered inputs $D$ extending $A$, on $F\sqcup O$. There is a choice $Y^0(D)\sim D$ extending $B$, canonical in that restriction to $F$ and any subset of $O$ commutes with it, naturally under relabelling the outside vertices.

Indeed encode outside inputs by substituting constants of $F$ into $L$-relations in all ways retaining an outside argument, and giving each outside vertex a unary tag for its gap in the old order. Without its outside order the class is free-amalgamation, by taking free $L$-amalgams over $F$ and the common vertices. Use [Nešetřil–Rödl, as stated by Evans–Hubička–Nešetřil, Theorem 1.2](https://arxiv.org/pdf/1705.02379#page=3) for arbitrary orders. We need the gap tags in nondecreasing order. This subcase is Ramsey too: take witnesses with arbitrary orders, then stably sort them by tag. Every previously increasing tagged copy of the larger pattern remains in the witness, with its internal order unchanged, as do the copies of the smaller pattern inside it. Thus restricting a colouring of the sorted witness to the old copies proves the required assertion. Joint embeddings use sorted concatenation.

Now take a joint pattern containing all outside types on at most $m$ points, and simultaneously homogenize copies of all patterns on at most $r$ points inside it, using Ramsey witnesses successively. Colour by an equivalent output extending $B$ on the witness, restricted to $F$ and the copy; the output exists by extension. A recurring list of homogeneous tables for arbitrarily large $m$ gives the choice, since every label, including each order comparison, uses at most $r$ outside vertices. This is the argument of [FREE, Lemma 2](FREE-AMALGAMATION.md) with gap tags and a possibly different output order.

Postcompose by $\rho$ in the output order, giving reduced canonical outputs $Y$. So far $K$ need not preserve the order.

## 5. The order-aligned normalization

We prove the following conditional statement, to isolate the use of the order hypothesis:

> Suppose a canonical choice of **reduced** equivalent outputs on all raw extensions of $A$ has **input order on every extension**, and its old restriction is $B_0$. Then $B_0$ can be taken to $A$ by bounded template rules of Lemma 2.

Here $B_0$ need not be the original $B$. The choice must be natural for every raw ordered input over $F$; we do not assume the choice on all inputs is itself invertible.

As in [FREE, §4](FREE-AMALGAMATION.md) we correct higher labels on a support $e$ whenever its raw restriction is reduced. For clarity we give the full cut modification. Process $J\subseteq F$, $|J|\le r$, in increasing size, correcting $e=J\cup V$ with $V\subseteq O$. For $V$ define the active set $S_J(V)$ to be the union of the outside parts of the supports of true $L$-facts in the raw input on $F\cup V$ meeting $F\setminus J$. The order is **not** counted as such a fact. The active set is monotone and $S_J(S_J(V))=S_J(V)$. Process the size $t=|S_J(V)|$ in increasing order through $r-|J|$.

For the current $J,t$, consider a raw pattern $W$ on $F\cup X$ with $|X|=t$, $S_J(X)=X$, including the **full** order on $F\cup X$. Take $J\cup X$ as marks. The remaining positions of $F\setminus J$ specify cuts: each gap of the marked set is divided by these hidden points into consecutive cells. Empty cells are allowed. This is an input word of §2.

On any reduced decorated input $C$ use the identity if the marked restriction disagrees with $W$. Otherwise insert fresh copies of the hidden old points at their cuts and freely amalgamate $W$ and $C$ in the $L$-language over the marks. The merged order is given by the decoration. Apply the current canonical choice and restrict to the visible points. This is an admissible reduced endomap with unchanged order. It is natural on restrictions containing the marks, as the hidden positions are given precisely by the cells. A support missing a mark of $J$ has an earlier old part, and one containing $J$ but missing a mark of $X$ has active set contained in the retained part of $X$, by the free amalgam. The input on each such support is reduced, so these labels were already corrected. This gives condition 3 of §2. Use Lemma 1 to invert the rule.

For each $t$-subset $X\subseteq O$ in lexicographic order with $S_J(X)=X$ apply the inverse for $W=D|_{F\cup X}$ to the current whole output. Compute the rules before this size step. Use the corresponding actual cut positions; an actual old vertex $p\in F\setminus J$ itself is now an **unmarked** vertex and can be assigned just before its own cut, representing the hidden copy immediately after $p$. This convention restricts consistently and adds no marks. At a support $e=J\cup V$ the actual hidden old vertices are absent, so the cut data there are exactly the required ones.

The full corrected output remains canonical over $F$: on restricting to $F$ and a subset of the outside vertices, steps with missing outside marks disappear, and the other steps use precisely the restricted patterns and cuts in the inherited order. For a target $e=J\cup V$ only $X\subseteq V$ can act, hence only $X\subseteq S_J(V)$. At $|S_J(V)|=t$ the unique possible $X$ is the entire active set. In that case the raw input on $F\cup V$ is exactly the amalgam just used, since no fact joins the hidden points and $V\setminus X$, and the order matches. If $D|_e$ is reduced, the inverse restores it. Earlier sizes and earlier old parts are undisturbed. This proves the inductions. Taking $O$ empty sends $B_0$ to $A$ as asserted, using Lemma 2 for the inverses.

## 6. Conclusion for order-preserving groups

If $K$ preserves the order, the canonical choice of §4 already satisfies §5, with $B_0=B$. Thus equivalence on the reduced diagrams is generated by admissible order-preserving template rules with at most $r$ marks and $3r+1$ cells. Conversely every product of such rules gives equivalent diagrams by admissibility. On arbitrary inputs apply $\rho$ first, and reject any comparison of different orders. The finite table of $\rho$ and subset of bounded template tables therefore determine $K$. This proves the theorem. $\square$
