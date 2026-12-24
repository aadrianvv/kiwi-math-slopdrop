# A growth gap for finitely homogenizable structures

Research draft. Proposed proof, pending independent review.

## 1. The result

Write $f_M(n)$ for the number of orbits of $\operatorname{Aut}(M)$ on $n$-element subsets. A countable structure is **finitely homogenizable** here if it is first-order interdefinable, without parameters, with a homogeneous structure in some **finite relational language**. Homogeneous means every isomorphism of finite induced substructures extends to an automorphism. No binary restriction is made.

**Theorem.** Let $M$ be countably infinite and finitely homogenizable. Then the following are equivalent:

1. $\operatorname{Th}(M)$ is monadically NIP: every expansion of a model by unary predicates is NIP.
2. $f_M(n)\le C^n$ for some constant $C$ and all $n$.

If these fail, then for some $c>0$ and all sufficiently large $n$,
$$
 f_M(n)\ge \left(\frac{c n}{(\log n)^2}\right)^n. \tag{1}
$$

In particular this gives the exponential-to-factorial gap for homogeneous structures over finite relational languages: in the second regime the growth eventually exceeds $\lfloor n/k\rfloor!$ for every fixed $k>1$. For a homogeneous relational structure $f_M(n)$ counts isomorphism types in the age. The result proves the growth equivalence in Braunfeld–Laskowski [BL, Conjecture 1] for **arbitrary finite relational signatures**, and Braunfeld [Br, Conjecture 2] for finitely homogenizable structures. For the connection with Macpherson [M, Conjecture 3.5] we use the formulation of the gap in [BL, Remark 5.4]. We do not assert the positive implication for all $\omega$-categorical structures of potentially unbounded relational complexity. Nor does this proof settle the well-quasi-ordering clauses in arity greater than two.

The implication $2\Rightarrow1$ was known by [BL, Theorem 5.3]. The new direction here is the upper bound, for which we give a finite-palette decomposition. We include a direct quantitative argument for (1). This proof uses no companion research drafts.

## 2. Model-theoretic input

For the upper bound we work in a finite homogeneous presentation, which is legitimate since interdefinability preserves automorphisms and monadic NIP. Let $T$ be its complete theory. The finite relational language and homogeneity give quantifier elimination: at each fixed tuple length only finitely many full atomic diagrams occur, and each determines the truth of every formula on the tuple by homogeneity. Fix $r\ge2$ at least the arity of every relation. All types below are ordinary complete types in $T$, equivalently full atomic diagrams over the indicated parameters. In particular:

* Two tuples of the same length with different types over a set are distinguished by an atomic formula using at most $r$ parameters from that set, with equality allowed.
* Indiscernibility of a sequence of fixed-length tuples over a parameter set can be tested on the atomic diagrams of increasing sublists of length at most $r$ over that set. A sequence is indiscernible over the set if any increasing sublists of equal length have equal types over it.

Assume $T$ monadically NIP. We use the **corrected** [BL, Theorem 1.1(6), Definition 3.8 and Appendix A.1]. The two consequences needed are:

* **Endless triviality.** An indiscernible sequence indexed by an infinite linear order without endpoints, indiscernible over each member of a parameter set separately, is indiscernible over the entire set.
* **Single break.** Given two mutually indiscernible endless sequences (each indiscernible over all entries of the other), no singleton destroys indiscernibility of both.

The second is the mutual-sequence form of dp-minimality. To see it directly from [DGL, Fact 2.7], for each sequence take two increasing sublists distinguished over the singleton. Take a fresh sublist of the same length beyond both; one of the first two differs from this fresh one on the distinguishing formula. Use that earlier sublist and the fresh sublist as the first two consecutive blocks, continuing with further disjoint blocks in increasing order. For the two resulting mutually indiscernible sequences of blocks, the same singleton witnesses both formula changes, impossible by that fact. In the first consequence we never use the uncorrected assertion for sequences with endpoints.

For sets $A,B$ in a model of $T$ put
$$
 n_p(A/B)=|\{\operatorname{tp}(\bar a/B):\bar a\in A^p\}|.
$$
Tuples may repeat elements. Bounds on these numbers below are uniform across the models and sets to which they apply.

## 3. A cut from an endless sequence

Let $I$ be an endless indiscernible sequence of distinct singletons, and in its ambient model partition the elements into
$$
 L=\{u:I\text{ is not indiscernible over }u\},\qquad R=\text{the rest}.
$$
All entries of $I$ lie in $L$ by equality. By endless triviality, $I$ is indiscernible over **all** of $R$.

**Lemma 1.** For each fixed $p\ge1$ there is a uniform finite bound on $n_p(R/L)$.

**Proof.** Suppose instead that these numbers are unbounded. We can find arbitrarily long lists of $p$-tuples in $R$ with pairwise distinct types over $L$, indiscernible as lists over **all of $I$**. Here and below a finite indiscernible list satisfies the same increasing-sublist condition as an infinite one. To obtain them, fix any $r$ increasing entries of $I$. For any finite tuple of elements of $R$, its atomic data over this fixed set determine all its atomic data over $I$: any at most $r$ distinct entries of $I$ used in an atom can be moved to the fixed entries in order, since $I$ is indiscernible over $R$. Apply finite Ramsey for increasing sublists of sizes $1,\ldots,r$ over the fixed entries, with finitely many colours independent of $I$. Quantifier elimination gives the claim.

In each such list $J$, take two consecutive central terms. They differ over $L$ on an atomic formula with a tuple $\bar u$ of at most $r$ entries of $L$. For each $u$ in this tuple choose an atomic witness that $I$ is not indiscernible over $u$: two increasing sublists of $I$ of equal length at most $r$ whose values on an atom over $u$ differ. There are boundedly many marked entries altogether. Fix all these finite choices of formula patterns, lengths, and relative order and coincidences of the marked indices along a sequence with $|J|$ tending to infinity. We do not need to fix the actual parameters.

Compactness now gives mutually indiscernible endless sequences $I',J'$ and a parameter tuple $\bar u'$ with the same witnesses. Explicitly index each new sequence by $\mathbb Z$, place the marked entries of $I'$ in successive positions in their given order and the two middle terms of $J'$ at $0,1$. Impose mutual indiscernibility and the finitely many witnessing atoms and negations. Each finite fragment is realized by the corresponding two lists above: $I$ has arbitrarily many entries on both sides of its marked entries and $J$ has arbitrarily many on either side of its central pair. They are mutually indiscernible since $J$ is indiscernible over $I$ and $I$ over $R$.

Now $J'$ fails indiscernibility over $\bar u'$. By endless triviality some singleton in $\bar u'$ already destroys its indiscernibility. This same singleton destroys indiscernibility of $I'$ by the retained witness, contradicting single break. $\square$

In particular there is a fixed $K$ such that
$$
 n_1(R/L),\ n_1(L/R)\le K. \tag{2}
$$
Indeed the first follows from the lemma. For the other, for each $1\le p\le r$ choose one representative per type of $R^p$ over $L$, a bounded list. The atomic type of $x\in L$ over $R$ is determined by its unary diagram and its atomic data against these representatives, since in each atom the tuple from $R$ can be replaced by its representative over all of $L$. This gives a uniform finite bound as claimed.

**Lemma 2.** For each $t\ge1$ there is $b_t$ such that every finite induced substructure $V$ and every $W\subseteq V$ of size at least $b_t$ admit a partition $V=S\sqcup S'$ with
$$
 |W\cap S|,|W\cap S'|\ge t,\qquad
 n_1(S/S'),\ n_1(S'/S)\le K .
$$

**Proof.** There are finitely many possible templates of indiscernible lists of distinct elements of length at least $r$, as their increasing diagrams of lengths at most $r$ suffice. Discard the templates of bounded realizable length by taking a list longer than all their bounds. Finite Ramsey therefore provides in any sufficiently large $W$ an indiscernible sublist of length $2t$ whose template has unbounded realizable length: first find the longer list, then restrict.

In an elementary extension put these $2t$ entries, in order, on a single indiscernible sequence of order type $\mathbb Z+\mathbb Z$, the first $t$ in the first copy and the last $t$ in the second copy. This follows by compactness, since any finite length can be realized with the same template and the marked entries then aligned by homogeneity. If the longer realizations were initially obtained in another model, transfer each finite diagram by completeness. Apply (2) to the first copy $I$. The second copy is in $R$, since the first is an initial segment of an indiscernible sequence. Restrict $L,R$ to $V$. Restriction cannot increase either count in (2). $\square$

## 4. From exterior unary types to tuple colours

**Lemma 3.** For fixed $b,p$ there is $D_{b,p}<\infty$ such that, for disjoint finite $U,Z$,
$$
 n_1(Z/U)\le b\quad\Longrightarrow\quad n_p(U/Z)\le D_{b,p}.
$$

**Proof.** Choose at most $b$ representatives in $Z$ for the unary types over $U$. If the conclusion fails we can find arbitrarily long lists of $p$-tuples from $U$ pairwise distinct in type over $Z$, indiscernible over the representatives, by finite Ramsey on atomic diagrams over this bounded parameter set for sublists of sizes through $r$. Such a list is indiscernible over **each** $z\in Z$ separately. Indeed replacing $z$ by its representative in any atom with entries of $U$ does not change that atom. This does not assume that several parameters can be replaced jointly.

The two central terms of the list are distinguished by an atom using at most $r$ parameters from $Z$. Pass to fixed formula pattern and parameter length on arbitrarily long lists. Compactness with the middle pair at indices $0,1$ of a $\mathbb Z$-sequence gives an endless indiscernible sequence indiscernible over each of those parameters separately but not jointly, contradicting endless triviality. $\square$

We construct a rooted plane binary tree on the elements of each finite nonempty $V$ with the following invariant on its subtrees $U$:
$$
 n_1((V\setminus U)/U)\le b, \tag{3}
$$
where $b\ge b_{K+1}$ is fixed. The root satisfies this trivially. A singleton may be treated as a terminal without (3), or enlarge $b$ at the outset by the finite bound on unary types over a singleton.

For a nonsingleton $U$ with fewer than $b$ exterior types, peel off one element. On the remaining subtree, restriction cannot increase the old type count and the newly exterior vertex contributes at most one. Otherwise take one representative for each of the $b$ exterior types, forming $W\subseteq V\setminus U$. Apply Lemma 2 on **all of $V$** with $t=K+1$. The cut splits $U$: if $U\subseteq S$, the $K+1$ or more representatives in $S'$ would have distinct types over $S$, and symmetrically if $U\subseteq S'$.

Use children $U\cap S$ and $U\cap S'$. For the first child all vertices of $S'$ together contribute at most $K$ exterior unary types by restriction. These include every old exterior class with representative in $S'$, even where that class also has members in $S$, because old equality of types over $U$ persists on $U\cap S$. All remaining exterior vertices are covered by old classes with representatives in $S$, at most $b-(K+1)$ of them. Thus the first child has at most $b-1$ exterior types. The second child uses all of $S$ at cost $K$ and the old classes represented in $S'$ at cost at most $b-(K+1)$. This proves (3) recursively, without submodularity of any higher-order flattening rank.

By Lemma 3 each subtree $U$ now has boundedly many colours for its tuples of each length $p=1,\ldots,r$: use their exact types over $V\setminus U$. Equip the empty tuple with a single colour. For each length use a fixed palette large enough for every subtree, indexing its realized colours injectively. The indices need not be canonical.

If the children are $U_0,U_1$, the colour of a tuple of length $p$ at their parent is determined by the following data:

* the subset of its $p$ positions in $U_0$;
* the colours of the ordered subtuples in $U_0$ and $U_1$ at the respective children.

Indeed one can change the first subtuple to any other of the same colour while fixing the second subtuple and all exterior parameters, since all of these lie outside $U_0$. Then change the second while fixing the new first and the exterior. This preserves the parent type, including **all mixed atoms**, and works also for tuples with repetitions or one empty subtuple. Hence there is a finite table for each length and position subset giving this upward transfer. Unused arguments may be filled arbitrarily.

Store all these tables at each binary node. At each leaf store the colour of the constant tuple for each length. At the root store for each colour the atomic diagram on its tuple, and also the nullary data. These records have fixed finite ranges. To decode any relation on any tuple, split the tuple down the tree, use the upward tables to find its root colour and read the corresponding atomic diagram. Thus a description determines the induced structure up to isomorphism. There are fewer than $4^n$ plane full binary tree shapes with $n$ leaves and $2n-1$ nodes in each. The additional records multiply this count by at most a constant to the power $n$. This proves $1\Rightarrow2$.

## 5. The other direction

The quantitative lower bound uses only the corrected [BL, Theorem 1.1(3), Definition 3.9], not its withdrawn 4-wqo argument. In fact it works for orbit growth for **any** countable $\omega$-categorical structure that is not monadically NIP.

There is a formula $\phi$ with a fixed parameter tuple and sequences of tuples $\bar a_i,\bar b_j$ and **singletons** $c_{kl}$ satisfying
$$
 \phi(\bar a_i,\bar b_j,c_{kl})\quad\Longleftrightarrow\quad (i,j)=(k,l).
$$
Use finite rectangles of this pattern in the given structure, by completeness. Put $m=\lfloor n/\log n\rfloor$, take $m$ rows and $m$ columns, and put all entries of their tuples and the parameters in a list of length $\ell=O(m)$ with $s\le\ell$ distinct entries. The $m^2$ witnesses are distinct by the formula. Discard any in the list, leaving at least $m^2-s$.

Select any $n-s$ remaining witnesses and take their union with the entries of the list. If two such $n$-sets are carried to one another by an automorphism respecting the list in order, then the same cells were selected, by evaluating $\phi$ in the ambient structure on the vertices outside the list. Each orbit of $n$-sets admits at most $n^\ell$ orbits of named lists within the set. Consequently
$$
 f_M(n)\ \ge\ n^{-\ell}\binom{m^2-s}{n-s}
 \ \ge\ n^{-\ell}\left(\frac{m^2-s}{n-s}\right)^{n-s}
 \ \ge\ \left(\frac{c n}{(\log n)^2}\right)^n .
$$
Indeed the base in the middle is at least a positive constant times $n/(\log n)^2$, and both $\ell\log n$ and $s\log n$ are $O(n)$. This proves (1) for all sufficiently large $n$, completing the theorem. $\square$

## References

* [BL] S. Braunfeld and M. C. Laskowski, [Characterizations of monadic NIP, corrected text](https://www.math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf), Trans. Amer. Math. Soc. Ser. B 8 (2021), 948–970; [corrigendum](https://doi.org/10.1090/btran/209). See Conjecture 1, Theorem 1.1(3),(6), Definitions 3.8–3.9, Theorem 5.3, Remark 5.4 and Appendix A in the corrected text.
* [Br] S. Braunfeld, [Monadic stability and growth rates of $\omega$-categorical structures](https://arxiv.org/pdf/1910.04380#page=12), Proc. London Math. Soc. (2022), Conjecture 2.
* [DGL] A. Dolich, J. Goodrick and D. Lippel, [Dp-minimality: basic facts and examples](https://arxiv.org/pdf/0910.3189#page=3), Notre Dame J. Formal Logic 52 (2011), 267–288, Fact 2.7.
* [M] H. D. Macpherson, [Infinite Permutation Groups of Rapid Growth](https://doi.org/10.1112/jlms/s2-35.2.276), J. London Math. Soc. (2) 35 (1987), 276–286. For the growth-gap formulation used here see [BL, Remark 5.4].
