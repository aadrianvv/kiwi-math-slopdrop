# Thomas's conjecture for free amalgamation in arbitrary finite relational arity

Research draft, 16 December 2026. Not peer reviewed or formally verified. This extends the binary argument; it is not the unrestricted Thomas conjecture.

**Theorem.** Let $M$ be a countably infinite homogeneous structure in a finite relational language. Suppose its age admits free amalgamation. Then $M$ has only finitely many parameter-free first-order reducts on the same domain, up to first-order interdefinability.

Free amalgamation is for induced substructures: glue two finite members along a common induced substructure and include **no** relational tuple meeting both exclusive sides. No finite list of forbidden structures, simplicity, symmetry, irreflexivity, or common relation arity is assumed. Relations may be on ordered tuples with repeated arguments. The auxiliary chain used throughout is not part of the original signature.

[Thomas's conjecture](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/reducts-of-the-random-graph/CACCC61310D1164F82FC166F55D3EE42) asks for the conclusion without the amalgamation hypothesis. For the distinction from finite-length results on permutation modules, see [Pongrácz, pp. 3–4](https://hexagonmath.org/pdf/2611.00356v1#page=4). The proof below works directly with orbit diagrams. In higher arity a uniform projection of a free amalgam need not look free. Accordingly, we keep **all inputs to anchored tests in the original age**; the projected age is used only for corrected outputs and the auxiliary tables acting on them.

## 1. Diagrams and the orbit axioms

Let $r\ge1$ be at least the largest relation arity. Let $K_n$ be the finite set of induced diagrams on $[n]$ realized by injective enumerations in $M$, including $n=0$. The chain order is bookkeeping; all enumerations are allowed. A restriction to a subchain is increasingly reindexed. A diagram is determined by its restrictions in sizes at most $r$: every relation instance, including instances with repetitions, involves at most $r$ distinct vertices. Nullary relations are constant and immaterial.

$K$ is hereditary. It admits free amalgamation with every interleaving of the two chains consistent with their orders. It is Ramsey for ordered induced embeddings by the Nešetřil–Rödl theorem for free amalgamation, as stated in [Evans–Hubička–Nešetřil, Theorem 1.2](https://arxiv.org/pdf/1705.02379#page=3).

For a closed permutation group $H$ containing $\operatorname{Aut}(M)$, let $D\sim D'$ if tuples with these diagrams are in the same $H$-orbit. This is well-defined by homogeneity. At each length it is an equivalence relation. It is hereditary under simultaneous ordered restriction and has the following extension property:

> If $C$ restricts to $A$ at specified positions and $A\sim A'$, there is $C'\sim C$ restricting there to $A'$.

Apply a witnessing permutation to the whole tuple. We prove there are finitely many systems of equivalences satisfying just these properties. This suffices: injective tuple orbits determine all tuple orbits by the equality pattern, and tuple orbits determine a closed permutation group in the pointwise topology. The standard oligomorphic automorphism-group correspondence gives the first-order statement since $M$ is $\omega$-categorical.

## 2. A terminal output class and a projection onto it

On a hereditary subclass $L$ of the diagrams define a global table to be maps $T_n:L_n\to L_n$ commuting with every ordered restriction, with $T_n(D)\sim D$ for all $D$. These form a finite monoid: maps in sizes $1,\ldots,r$ determine all maps. If a table fails to be injective anywhere it fails in one of those sizes by restriction. A common positive power of its maps at those sizes is idempotent and still noninjective somewhere. The power is then idempotent everywhere.

Starting with $K$, whenever such a noninjective table exists, pass to the image of an idempotent power, a hereditary subclass, and restrict $\sim$ there. Each step strictly decreases the sum of the counts in sizes $1,\ldots,r$. The process has only finitely many possible branches even as $\sim$ varies: the choices at each step are specified by maps of finite sets. At a terminal class $L$ every global table is injective. Composing the projections gives
$$
P:K\longrightarrow L,\qquad P|_L=1,\qquad D\sim PD,
$$
commuting with ordered restrictions. Thus $D\sim D'$ iff $PD\sim PD'$. Neither free amalgamation nor Ramsey properties of $L$ will be needed.

## 3. Decorated tables on the terminal class

Use a finite ordered alphabet of ordinary tags and at most $r$ special marks. There is an ordinary tag in each interval cut out by the marks, including the ends. A word is nondecreasing, with each mark occurring at most once; tags and marks may be omitted. A table on this alphabet assigns to every word $w$ a map $T_w:L_{|w|}\to L_{|w|}$ with
$$
T_w(D)\sim D,\qquad T_w(D)|_S=T_{w|_S}(D|_S)
$$
for all subchains $S$. Call such tables admissible.

**Invertibility.** If any word map is noninjective, by restriction there is such a word $u$ of length $1\le k\le r$. For each $n\ge k$ and each $k$-set $S\subset[n]$, choose a length-$n$ word $w_S$ restricting to $u$ on $S$. The ordinary tags let us fill every gap. Fix an order of these sets. For each subchain $J$ of $[n]$ take the composition, in that order, of the maps $T_{w_S|_J}$ on all of $L_{|J|}$. These compositions commute with further restriction. Every $k$-subchain composition contains $T_u$, so it is noninjective on its finite set.

Colour each $j$-subset, for $1\le j\le r$, by its whole composition map. Ordinary finite Ramsey yields arbitrarily large subchains with a single map in each size. By finiteness the same list of $r$ maps works along unbounded sizes. They induce a global table: place any diagram on positions in a sufficiently large such subchain and use its composition there. The restrictions in sizes at most $r$ specify the result uniquely, hence independently of the choices. It is legal and equivalent by construction and commutes with restrictions. This contradicts terminality in size $k$. Therefore all word maps are bijective. Their inverses also commute with restrictions and preserve equivalence, so the inverse table is admissible.

**Bounded alphabet.** All admissible tables factor into pullbacks of admissible tables on at most $3r+1$ symbols. Keep as base tag the first ordinary tag in every mark interval. For any subset $S$ of at most $r$ nonbase ordinary tags, retain the marks, the base tags, and $S$. Round each ordinary tag down to the largest retained ordinary tag not exceeding it in the same interval, leaving marks fixed. This nondecreasing map pulls a table on the retained alphabet back to one on the original alphabet.

Starting with the given table as residual, process $S$ in increasing cardinality, then increasing sum of positions of its tags, breaking ties arbitrarily. Restrict the current residual to the retained alphabet, pull it back by the rounding map, and compose its inverse on the left of the residual. This makes the residual identity on words with nonbase tag set $S$. Earlier words remain fixed: if their nonbase set is $U$, rounding sends their nonbase tags into a proper subset of $S$ after removing base tags. Indeed covering $S$ would require $|U|=|S|$ and a bijection weakly decreasing positions. Since the sum of positions for $U$ is no larger, this forces $U=S$. Proper subsets have already been processed.

In the end all words of length at most $r$ are fixed, so the entire residual is identity. Each retained alphabet uses at most $r$ marks, $r+1$ base tags, and $r$ further tags. Up to renaming in order there are only finitely many possible tables on these bounded alphabets, since maps for words of length at most $r$ determine the rest.

## 4. Coherent extensions with original inputs

Fix $A,A'\in L$ with $A\sim A'$. Call the vertices of $A$ anchors. An input $C\in K$ is an extension of $A$ with designated anchor positions and any outside vertices in any gaps. There is a choice $F(C)\in L$ for every input, satisfying
$$
F(C)\sim C,\qquad F(C)|_A=A',
$$
commuting with restrictions retaining all anchors, with increasing reindexing.

For a finite list of tests, embed them jointly over $A$ into some $V\in K$ by successive free amalgamations. By iterated ordered Ramsey take $W\in K$ giving a simultaneous monochromatic $V$-copy for all tested diagrams with their specified anchor positions, allowing $|K_{|C|}|$ colours for each test $C$. For every embedding $e:A\to W$ choose one equivalent image diagram $W_e\sim W$ restricting to $A'$ on $e(A)$, by extension. Colour each ordered embedding of a test into $W$ by the restriction of $W_e$ to its positions, using the induced anchor embedding $e$. In the monochromatic copy the resulting colours give consistent outputs: a test embedding and its restriction that keeps the anchors use the same $W_e$. Compactness in the product of finite output sets gives all the choices first in $K$. Apply $P$ to each output. This preserves equivalence, coherence and the image $A'$ of the anchors, because $A'$ is fixed by $P$.

Henceforth we postcompose these outputs with admissible tables on $L$. Corrected outputs remain in $L$ and equivalent to their original inputs; the common anchor output may change. All template choices and words below are specified from the original inputs, not intermediate outputs.

## 5. The two-index normalization

Write $B=C\setminus A$ for the set of outside vertices. For any anchor subset $I$ consider the assertion
$$
\mathcal H_I:\quad C|_{I\cup B}\in L\ \Longrightarrow\
F(C)|_{I\cup B}=C|_{I\cup B}
\quad\text{for all original inputs }C\in K.
$$
The hypothesis involves only the displayed subdiagram. In particular no condition is placed on links from $B$ to the other anchors.

We establish $\mathcal H_I$ successively for $|I|=0,1,\ldots,r$, skipping nonexistent subsets. Fix $I$ of size $t$ after the preceding sizes, and assume $t\le r$. For $X\subseteq B$ call $C$ **free outside $X$ relative to $I$** if no relational tuple meets both $A\setminus I$ and $B\setminus X$. Equivalently, $C$ is the original free amalgam of
$$
E=C|_{A\cup X}\quad\text{and}\quad D=C|_{I\cup B}
\quad\text{over }I\cup X.
$$
We first establish the conclusion of $\mathcal H_I$ when $D\in L$ and $C$ is free outside $X$ relative to $I$, successively for $u=|X|=0,\ldots,r-t$. At each step previous stages for arbitrary smaller anchor subsets, and all smaller $u$ for the same $I$, are available.

### 5.1. A table supported on the marked vertices

At the current step take a legal original template $E=A\cup X$ with $|X|=u$ and $E|_{I\cup X}\in L$. The marks are $I\cup X$. Use as ordinary tags the gaps of $E$, both exterior ones included, inserting each mark in its template position. The resulting alphabet satisfies §3, even when some vertices of $E$ are unmarked.

For any word with diagram $D\in L$, if a mark is absent or the induced diagram on the marks does not equal $E|_{I\cup X}$, set $T(D)=D$. Otherwise form the free amalgam $C^*=E\sqcup_{I\cup X} D$ **in $K$**, placing ordinary vertices in the indicated gaps, and set $T(D)=F(C^*)|_D$. This lies in $L$ because every corrected output does and $L$ is hereditary. It is equivalent to $D$ by heredity of $\sim$.

Restrictions keeping all marks commute with the construction: $E$ remains fixed, the old free amalgam restricts correctly, and $F$ is coherent over $A$. For a restriction dropping a mark, it is enough to check deletion of one mark from a matching word.

* If the dropped mark is an anchor $a\in I$, **do not delete it from the input to $F$**. Apply $\mathcal H_{I\setminus\{a\}}$ to this same original input $C^*$. Its relevant subdiagram is the restriction of $D$ deleting $a$ and lies in $L$. Thus the output on the remaining positions is unchanged, even if $a$ had arbitrary links to them.
* If the dropped mark is $x\in X$, delete it also from the input using coherence over $A$. The resulting input is free outside $X\setminus\{x\}$ relative to $I$, and the relevant restriction of $D$ belongs to $L$. The preceding $u$-stage gives the identity on it.

Words missing marks or having the wrong induced marked diagram pose no further condition, since any subword still has missing marks or the wrong diagram if it retains all marks. Thus $T$ is admissible, so its inverse is as well. Both act trivially on every restriction missing any marked vertex.

### 5.2. Neutral remarking

The following observation ensures that corrections for different $X$ do not compete on the tests being normalized. If $x\in X$ has **no** relational tuple in $E$ meeting both $\{x\}$ and $A\setminus I$, then the entire table of §5.1 is identity. Indeed for a matching auxiliary diagram in that construction, no tuple in $C^*$ meets $A\setminus I$ and a new ordinary vertex, since such vertices are on the exclusive side of $D$. A tuple meeting $A\setminus I$ and $x$ that contains no new ordinary vertex would already lie in $E$, where it is excluded. Hence $C^*$ is free outside $X\setminus\{x\}$ relative to $I$. Its relevant diagram is $D\in L$, and the earlier $u$-stage gives $T(D)=D$.

This checks every tuple regardless of arity, order, repeats or the number of additional marked or unmarked entries. In particular, the same $C^*$ is obtained by first deleting $x$ from the template and then gluing the same $D$ over $I\cup (X\setminus\{x\})$, now placing $x$ as an ordinary vertex in its correct order gap. We never claim such a regrouping after applying $P$ to an intermediate input.

### 5.3. Simultaneous correction and completion of the induction

Construct the tables of §5.1 for all templates at the step using the same current $F$. On each original input $C$, for every $u$-subset $X$ of $B$, take $E=C|_{A\cup X}$. If $E|_{I\cup X}\notin L$, use the identity. Otherwise apply the inverse of this template's table to the full current output, in lexicographic order of $X$. Use marks at $I\cup X$, tags for other outside vertices given by their gaps in $E$, and for each remaining template anchor the tag of the gap immediately before it. This is a nondecreasing word on the full input, whose restriction to $I\cup B$ has the intended tags.

Every corrected output stays in $L$. Coherence over $A$ is preserved: when an outside vertex is deleted, factors containing it as a mark restrict to identity; all other templates, words, and their relative order restrict to those for the smaller input. The corrections cannot disturb $\mathcal H_J$ for any earlier smaller anchor set or different anchor set of the same size, because the restriction to $J\cup B$ omits some mark of $I$.

On a test free outside $Y$ relative to $I$ with $|Y|\le u$ and $D=C|_{I\cup B}\in L$, every $X$ of size $u$ not contained in $Y$ contains some $x\notin Y$. Its template has no tuple through $x$ meeting $A\setminus I$, so the factor is identity by §5.2. When $|Y|<u$ nothing changes. When $|Y|=u$ only $X=Y$ can matter; its marked diagram belongs to $L$ as a restriction of $D$. On $I\cup B$ the current output before this step is exactly the table value at $D$, since the original input is the specified free amalgam. Its inverse restores $D$ there. This proves the required stage, including the initial case $I=X=\varnothing$ with no mark-deletion checks.

After $u=r-t$ we obtain $\mathcal H_I$ on arbitrary inputs. Indeed, for $C$ with $D=C|_{I\cup B}\in L$, it suffices to check each subset $J$ of $I\cup B$ of size at most $r$. If it omits any anchor of $I$, use $\mathcal H_{I\cap J}$ on the unchanged input. Otherwise put $X=J\setminus I$, with $|X|\le r-t$. Restrict the input to $A\cup X$ by coherence over $A$. This input is trivially free outside $X$ relative to $I$, with relevant diagram $D|_J\in L$, and the stage for $|X|$ applies. This completes both inductions.

## 6. Finiteness

Apply the final assertions to the original input $A$ with no outside vertices. Since $A\in L$, every restriction of the anchor output to at most $r$ vertices is unchanged from $A$. Thus the corrected output is $A$ itself. We began at $A'$. Each correction at this input is an admissible decorated-table move on $L$. By the factorization of §3 each such move is a finite sequence of moves from the bounded alphabets, since a pullback on a particular word just uses the smaller table on the rounded word.

Conversely every admissible move relates equivalent diagrams. Therefore the entire terminal equivalence system is generated by the admissible tables in a fixed finite list on $L$. There are only finitely many subsets of that list, and only finitely many possible projection branches by §2. Recovering the original system by $D\sim D'$ iff $PD\sim PD'$ proves the theorem.

No argument requires that one decorated move, as a function on all finite diagrams, be realized by a single permutation of the countable domain. The conclusion is finiteness, not a classification or an effective enumeration of all the reducts.

## Reviewed companion from the December campaign

# K1568 — GROUP (narrow independently reviewed support), broader bundle HOLD Target K1569 (unordered finite-relational free-amalgamation Thomas theorem), do not give independent entry rank. **Admit precisely two linked graph/equivalence manuscripts**, independently of the unverified general implication systems: - thomas/thomas-generic-graph-equivalence-destroyers.md - thomas/thomas-generic-graph-equivalence-preservers.md These together prove Thomas finiteness for the generic graph with arbitrary independent generic equivalence (all graph bits on distinct pairs independent, including across equivalence classes). The E-destroying paper: anchored Ramsey canonical map around a split pair, fresh profile classification (one row/transversal/preserving E), exclusion of finitely many fresh rows whose image may collide with chosen split component, iterate to uniform E shape; global natural pair table retraction preserves extension, reducing to random graph or pure set and classical Thomas classification. Checked convex-order Ramsey input HKN 1710.04690, explicit four-distance monoid associates and gives the unique proper nontrivial ball equivalence. E-preserving paper: terminal per-category bit palette, decorated pair-table noninjectivity replicated and composed at every chosen pair then Ramsey to force global rank collapse; terminal tables are bijective, hence uniform xor masks. Anchor correction default, one/two outside and anchor marks, mismatch gives identity and injection forces target bit to be fixed in two-mark stages. Fresh-row promotion and mark-deletion cases explicitly handled; masks extend by H witness, closure gives invariant subspace of product F2 edge masks. Finite support annihilator module for wreath symmetric group: within-row module length4 via augmentation and even 4-cycles, cross-row tensor layer of two augmentations, middle one-sided augmentation plus partner singleton augmentation/trivial, final row-pair module length6 total. Each simple has finite endomorphism ring via oligomorphic stabilizer on finite-support tuples; finite length + finite Hom -> finitely many submodules, closes. Scope concrete graph+equivalence only; no enumeration or general finite distance monoids. **Broader seven? no, six other files HOLD in this pass**, including equivalence-systems, equivalence-colours, free-independent-equivalence, grid-two, relative-equivalences and relative-finite-covers. Their substantial proof program is plausible: minimum-rank meet idempotent and Birkhoff lattice, coherent single-cell twists remove fork obstruction, local height comparison and simultaneous twist recovery. But terminal marked-table step imports unreviewed generic-poset normalization/inversion-before-rounding and the finite-cover note imports additional finite-cover splitting and priority discussion. The separate scoped-colour reduction and real-cover normalizations also require individual cold audits. No badge for these broader assertions solely on the present report. Include graph pair only, and preserve the rest as research branch pending dependency review. Fresh Dec22 search includes exact generic-graph/equivalence, Thomas and free amalgamation, public AI catalogs, Hexagon. Thomas 1991 random graph and Bodor monadically stable pure equivalence-type cases prior; HKN Ramsey theorem only input. Pongrácz November2026 finite-length ordered-free module result and recent existential monoid counterexample on ordered equivalence do not establish this graph+independent E case. Targeted results did not locate exact prior; not exhaustive. See [thomas-generic-graph-equivalence-destroyers](supporting/thomas-generic-graph-equivalence-destroyers.md); [thomas-generic-graph-equivalence-preservers](supporting/thomas-generic-graph-equivalence-preservers.md).
