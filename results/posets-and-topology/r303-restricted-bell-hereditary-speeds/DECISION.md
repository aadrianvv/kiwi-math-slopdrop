# Deciding the factorial jumps in arbitrary finite relational languages

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r303.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

[Atminas–Collins–Foniok–Lozin, Algorithm 4.7 and Theorem 4.8](https://arxiv.org/pdf/1405.3118#page=17) decide the Bell threshold for graph classes specified by finitely many forbidden induced subgraphs. We give an algorithm for all finite relational languages. The model-theoretic inputs are from [Laskowski–Terry (LT), *Jumps in speeds of hereditary properties in finite relational languages*](https://arxiv.org/pdf/1803.10575). We use their numbering in the linked version.

**Theorem.** Given a finite relational language $L$ (constants allowed, no other function symbols) and a universal first-order sentence $T$, one can decide which of the following holds for the number $f(n)$ of its models on $[n]$:

1. There are only boundedly many possible orders.
2. For a finite integer $k\ge1$, computed by the algorithm,
$$
 f(n)=n^{(1-1/k)n}\exp(O(n)).
$$
3. The lower limit of $\log(1+f(n))/(n\log n)$ is at least one.

The algorithm also decides whether $T$ is mutually algebraic, meaning that all of its models, finite and infinite, are mutually algebraic. Equivalently here, each model admits a quantifier-free recoding to bounded degree with finitely many parameters and a quantifier-free inverse, as detailed below.

A finite forbidden induced list is equivalent to such a universal sentence: forbid the complete diagrams, including all negative facts, equalities and interpretations of names. Conversely a violation is witnessed on a bounded tuple together with all named elements. For maximum relation arity $r\ge2$, by [the restricted Bell jump](PROOF.md), case 3 is precisely eventual speed at least $(n)_h b_r(n-h)$, where $h=1$ if constants are present and $0$ otherwise, $(n)_h$ is the falling factorial and $b_r$ counts partitions into singletons and blocks of size at least $r$. The decision procedure itself does not need the sharp numerical bound. It gives a computability result, not a practical complexity estimate.

## 1. A finite test for non-mutual algebraicity

A sparse code consists of a finite tuple of parameters $\bar y$, a finite auxiliary relational language, quantifier-free formulas $\varphi_i(\bar x;\bar y)$ for its relations in $L$, and quantifier-free formulas $\delta_R(\bar x;\bar y)$ defining each original relation in the auxiliary language. The original constants are kept; the parameters also become names in the auxiliary structure. The domain is unchanged. Require that coding and decoding recover the original relations and that the auxiliary Gaifman graph have degree bounded by an integer $\Delta$ in the code. Adjacency means that two different elements occur together in some relation tuple. By [LT Lemma 4.3](https://arxiv.org/pdf/1803.10575#page=20) every mutually algebraic model admits such a code: a bound on the number of tuples through each fixed coordinate gives bounded degree. Conversely bounded degree in the finite language bounds the number of completions of any fixed coordinate by a constant depending on $\Delta$ and the arity, so the same lemma applies. Equalities in the decoding, if needed, are themselves mutually algebraic on their two variables.

Let $r$ be the maximum relation arity, or zero when there is no relation. The following test is finite even when $T$ has arbitrarily many universal variables. Enumerate these ordered grids:

* The fixed part consists of the named points, allowing identifications, and $c$ extra points. There are rationally ordered rows, each with $t\ge1$ distinct marker slots and a rationally ordered sequence of disjoint cells, each of $s\ge1$ distinct slots. All points so supplied are distinct, and $c+t+s\le r$.
* A finite table specifies every atomic truth by the fixed points, slot identities, equalities, order of rows, and order of cells within a row. It need not respect any permutation of argument positions.
* Require that for some atomic test on one cell, the markers of a row and fixed parameters, the truth on a cell of that row differs from the truth on a cell of a later row with the **same** markers and parameters. Repetitions and arbitrary placements are allowed.

Test $T$ on each grid. With $u$ universally quantified variables it is enough to use all assignments in $u$ rows with $u$ cells per row together with the fixed part (use at least one row and cell). Every pattern of an assignment occurs there. Tables and tests are finite because an atom uses at most $r$ positions.

**Soundness.** A passing grid has no sparse code. In a proposed code, fix a finite list of rows, as long as desired. In each choose a cell avoiding all named points, code parameters, test parameters and listed markers, and all their auxiliary neighbors. Bounded degree and infinitely many disjoint cells permit this. Its vector of test answers against the listed marker rows now depends only on the finite auxiliary atomic diagram internal to the cell, for this fixed list: every auxiliary atom involving both cell and external points is false, and mixed equalities are false. The number of diagrams is independent of list length. But the vectors are pairwise distinct by testing two cells against the earlier row's markers. This contradiction proves that $T$ is not mutually algebraic.

**Completeness.** If $T$ is not mutually algebraic, [LT Proposition 4.24](https://arxiv.org/pdf/1803.10575#page=28) gives a model with a parameter set $M$ containing the names and infinitely many rows of pairwise disjoint tuples off $M$. The tuples of each row have a common quantifier-free type over $M$, different for different rows. Their rational indices are simultaneously order indiscernible over $M$ in the sense of LT Definition 4.22.

Choose an atom over $M$ distinguishing two row types. Keep one row on one side and an infinite pool on the other, and repeat within the pool. Thus each retained row has a test distinguishing it from all later ones. Thin to fix syntax, equality pattern, named positions and truth orientation. Apply the infinite delta-system lemma to the bounded sets of unnamed parameters in the tests and thin to fix the positions of their common root. That root gives $c$ extra fixed points, the disjoint remainders give $t$ row markers, and only the $s$ distinct tuple slots used by the atom need be retained. No equality alone could have distinguished the rows, since the tuples have distinct entries off $M$. A cell slot must be used; some marker is needed too, since with exactly the same fixed test at every step the retained-row truth would contradict the earlier tests. The sum bound follows from arity.

Restrict the rational cell indices in different rows to disjoint intervals arranged in increasing row order. By simultaneous indiscernibility, the relative cell orders within the chosen rows suffice. Apply infinite Ramsey successively to row subsets of each size up to $r$, coloring by the finite tables of possible atomic patterns on those rows and the fixed part. The resulting homogeneous row pattern transfers to rational rows because every finite selection embeds in the thinned model. Universality gives $T$ there, proving completeness of the finite test.

By LT Proposition 4.26 a positive test gives case 3. Here $T$ and the universal theory of its finite models have the same models, since every failure of a universal sentence is witnessed on a finite substructure. This also applies if there are no models.

## 2. Finding finitely many sparse codes

On a negative grid test, enumerate finite lists of sparse codes and first-order proofs until finding a proof of
$$
 T\ \vdash\ \bigvee_j\exists\bar y_j\ \operatorname{Correct}_j(\bar y_j).
$$
Here correctness is an explicit universal formula: substitute the defining formulas into each decoding identity, assert the identities for all arguments, and forbid $\Delta_j+1$ distinct neighbors of one point, including witnessing relation tuples for these adjacencies. Every list and proof is effectively enumerable. This search halts: every model has a correct code by Section 1, so a finite list suffices by compactness, and first-order completeness gives a proof. This step uses **ordinary**, not finite-model, consequence.

For each code construct an auxiliary universal sentence $U$ on its own vocabulary with original and parameter names. Require the degree bound, the sentence $T$ decoded by the $\delta_R$, and for each auxiliary relation $S_i$ the universal identity
$$
 S_i(\bar x)\ \longleftrightarrow\ \varphi_i[\delta]\left(\bar x;\bar y\right),
$$
where $[\delta]$ substitutes the decodings for the original relation symbols. This is precisely the image of the correctly coded expansions. Every original model is covered by some code. Each $U$-model decodes into the original class, and the original labelled structure together with the parameter values determines the code structure uniquely. If $g_j(n)$ are the auxiliary labelled counts and $p_j$ the parameter lengths, then
$$
 \max_j n^{-p_j}g_j(n)\ \le\ f(n)\ \le\ \sum_j g_j(n). \tag{1}
$$

## 3. Boundedness of components by finite automata

We now have a universal relational sentence $U$ imposing a Gaifman degree bound $\Delta$. Let $p$ be the number of constant symbols, and $a$ the maximum of one and all auxiliary relation arities. We construct a regular language of nonempty finite words.

A word represents global named points, allowing identifications, and a sequence of columns numbered by its positions. Each column contains between one and $a$ distinct points in numbered slots, the first its designated point. Points of different columns and the named points are all disjoint. Choose the equality pattern of names and all relation data on named points alone, including nullaries, in a finite outer union. Require that a tuple involving column points is false if their column indices have span greater than three. All other such tuples can be encoded: at the leftmost occupied column record the relation bit, indexing each argument by a named point or a slot at an offset $0,1,2,3$, with at least one slot at offset zero. This finite alphabet handles repetitions, asymmetric relations and arbitrary mixtures of named and column arguments. Ignore bits referring to absent slots.

Require $U$ and also that every two consecutive designated points occur together in a relation tuple. These conditions are effectively regular. Explicitly, translate a domain variable by branching over a named point or a slot number and, for the latter, a word-position variable with a presence test. Equality means identity of the named point or equality of position and slot. Translate an atom by the disjunction of its possible encodings: test fixed position offsets by up to three successor steps and the bit at the leftmost position, or use the fixed data if there are no column arguments. If no such encoding applies the atom is false, so **negative facts at arbitrary distances** are tested correctly. Adjacency of designated points uses existentially quantified tuple entries. These are first-order tests on words. To construct automata one may represent each free position variable by a track with a single mark, use product and complement relative to well-formed tracks for Booleans, and project away tracks for existential quantification. This suffices without assuming locality of the original forbidden patterns.

Unbounded accepted lengths give arbitrarily large connected components by the chain of distinct designated points. Conversely take a finite model of $U$ with a geodesic $v_0,\ldots,v_d$. For each named point, at most three positions of this path lie at distance at most one from it, by geodesicity. Remove these positions for every name. On any nonempty surviving consecutive run, retain the path points of that run and one full witnessing relation tuple for each consecutive pair, together with all named points. This induced substructure satisfies $U$. The witnesses contain no named points. Use a column per path point of the run. Place the additional points of each tuple at its left endpoint, assigning any repeated side point only at its first occurrence. A witness cannot contain a third path point, by geodesicity. Each column uses at most $a$ slots and every point of it lies within distance one of its designated point in the original model. If two column points occur together in a relation tuple, the corresponding path indices thus differ by at most three. This gives an accepted word for the run, including for a one-point run.

Infinitude of the regular language is decidable by the accepting-path cycle test. If a deterministic automaton with $Q$ states has finite language, all accepted lengths are less than $Q$. At most $3p$ deleted path positions leave at most $3p+1$ runs, so
$$
 d+1\le 3p+(3p+1)(Q-1).
$$
A component size bound is therefore $M=\sum_{i=0}^{(3p+1)Q}\max(1,\Delta)^i$. The argument only needs finite models; also any connected finite witness from a larger structure can be retained together with its witnessing tuples and names by universality.

If some language is infinite we have case 3. Indeed, from an arbitrarily large component grow a connected induced piece by adding intersecting relation tuples, each time gaining between one and $a$ points, until within a bounded distance below $n-p$. Retain the names and fill up to $n$ arbitrarily. Fixing the $O(1)$ extra points, an automorphism on the connected piece is determined by the image of a root and choices along a spanning tree, at most $n\max(1,\Delta)^n$ possibilities. Dropping the fixing costs at most a polynomial. This gives $g_j(n)\ge n!\exp(-O(n))$ at every large order, sufficient by (1).

## 4. The exact lower exponent

Otherwise all the auxiliary classes have explicit component bounds. For each, enumerate the finitely many possibilities for the union of components meeting the names (at most $pM$ points), the nullary data, and all types of connected unnamed components of order at most $M$. A structure is their disjoint union with multiplicities for the unnamed types, where no relation tuple meets different components. Fixing the named part and nullaries, truth of $U$ depends only on multiplicities clipped at $b=\max(1,\text{number of variables in a universal prefix for }U)$. Indeed a counterassignment touches at most $b$ unnamed components, and can be copied in either direction by distinct type-preserving choices. Test each clipped vector by evaluating its finite representative. A coordinate clipped at $b$ in a passing vector can grow without bound.

If no passing vector has a clipped coordinate in any auxiliary class, we have case 1 with a computable bound. Otherwise take $k$ to be the maximum size of a component at a clipped coordinate in any passing vector. In a passing family all but $O(1)$ vertices belong to components of size at most $k$. With $t$ such components of finitely many types of multiplicities $m_i$, the labelled count for fixed data is at most $n!/\prod_i m_i!$. We have $\prod_i m_i!\ge t!/D^t$ for $D$ types, and $t\ge(n-O(1))/k$. There are at most polynomially many multiplicity vectors. Stirling's formula and (1) give the asserted upper estimate.

For the lower estimate retain the fixed data in a family attaining $k$, take as many copies of its chosen $k$-component as fit, and fill the remainder by part of one further copy. This is permitted by taking an induced substructure retaining all names. There are $t=n/k+O(1)$ whole copies and $O(1)$ other points. Permuting labels on just those copies gives at least $(kt)!/((k!)^t t!)$ different structures since the component partition is visible. Apply (1) and Stirling again to obtain case 2, including $k=1$ where a model at every large order suffices.

This completes the algorithm. Its only unbounded proof search follows a negative finite test and has a termination proof; after a code cover is found all word automata and multiplicity bounds are constructed effectively.
