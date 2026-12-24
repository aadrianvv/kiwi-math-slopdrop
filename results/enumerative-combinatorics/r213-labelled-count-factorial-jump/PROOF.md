# Factorial jumps and modular periodicity for arbitrary counting MSO classes

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r213.md)

Let $\mathcal C$ be the class of all finite models of a fixed counting monadic second-order sentence in a fixed finite relational vocabulary. Second-order variables range over **sets of domain elements**. We allow predicates $|X|\equiv a\bmod m$ for fixed moduli; equivalently, one can use first-order modulo-counting quantifiers by introducing sets of their solutions. All relation arities are allowed, and there is no heredity hypothesis. All relation interpretations on the labelled set are counted; there is no built-in order or arithmetic. Put
$$
 f(n)=|\{A\in\mathcal C:\operatorname{dom}(A)=[n]\}|,\qquad
 \rho=\limsup_{n\to\infty}\frac{\log(1+f(n))}{n\log n}.
$$

**Theorem.** If $\rho<1$, then:

1. There is an integer $k\ge1$ such that $\rho=1-1/k$. All these exponents occur already in first-order logic. More precisely, for some fixed period $P$, on each residue class modulo $P$ the count is eventually zero or
$$
 f(n)=n^{(1-1/j)n}\exp(O(n))
$$
for some $1\le j\le k$ depending on the residue.
2. There is a bounded list of finite templates for the models. Each has a bounded exceptional set and finitely many families of interchangeable blocks of at most $k$ elements each. Their multiplicities can vary independently above fixed cutoffs in fixed congruence classes. The exponential generating function is a finite sum of terms $c z^a\exp(Q(z))$ with algebraic coefficients and $\deg Q\le k$. For ordinary MSO one can take rational coefficients and polynomials $Q$ with nonnegative coefficients. An exact integer counting rule is given below.
3. For **every** fixed modulus $m\ge1$, the sequence $f(n)\bmod m$ is ultimately periodic. The speed threshold $\rho<1$ for this arity-independent Specker–Blatter statement is sharp even for first-order logic.
4. If $f(n)$ is positive and strictly increasing for $n\ge1$, it is the increasing enumeration of a first-order spectrum. This answers the forward direction of [Durand–Jones–Makowsky–More, Open Question 10](https://webusers.imj-prg.fr/~arnaud.durand/papers/DJMMbsl11.pdf#page=12) under these additional hypotheses, not for unrestricted counts.

## Prior work and what is new

The hereditary speed jumps in arbitrary finite relational languages are due to [Laskowski and Terry, Theorem 1.3](https://arxiv.org/pdf/1803.10575#page=2). We do not assume heredity. One cannot simply assume the growth hypothesis passes to the hereditary closure: for arbitrary classes, take every graph on $t$ vertices padded by isolated vertices to order $2^t$. The number at that order is at most $\binom{2^t}{t}2^{\binom t2}$, yet the hereditary closure contains every graph. This example concerns arbitrary classes, not a claim about the definable classes of the theorem.

Here the step is to force a finite list of intrinsic templates using just the labelled count bound and the fixed sentence, and to recover exact counts despite automorphisms. This gives the residue-wise classification. In contrast, the Specker–Blatter theorem gives modular periodicity without speed restrictions in arity at most two. [Fischer and Makowsky](https://doi.org/10.1007/3-540-45071-8_11) also proved it in arbitrary arity for bounded Gaifman degree. We use the labelled speed instead of either restriction. The counterexample at the threshold uses Fischer's known iterated matchings. No new counterexample to unrestricted modular periodicity is claimed.

The proof works at a fixed integer cutoff $k$. We will show that
$$
 \rho<1-\frac{1}{k+1}
 \quad\Longrightarrow\quad
 \text{the asserted template decomposition with block sizes at most }k.
 \tag{1}
$$
In particular, $k=1$ gives the jump from exponential-polynomial counts to at least $n^{n/2}\exp(-O(n))$ along a subsequence. The main obstacle beyond $k=1$ is that large permutation groups can act simultaneously, with twists, on several systems of blocks. We also need the decomposition to be intrinsic, rather than a collection of certificates counted with unknown multiplicity.

## 1. Interchangeable sets and their minimal pieces

Fix $k\ge1$, and let $r\ge1$ bound the relation arities. Two disjoint nonempty sets $B,C$ of the same size are **exchangeable** if some bijection $B\to C$ and its inverse together give an automorphism interchanging them and fixing every other point. Call such an automorphism a swap. In a pairwise exchangeable family of disjoint sets one can label each set by the same ordered list of slots so that arbitrary permutations of the sets, carrying corresponding slots to corresponding slots, are automorphisms fixing the rest. Indeed choose the bijections from one reference member using swaps. The reference swaps in these labels generate all the stated permutations.

Take positive integer thresholds
$$
 L_j=L+4kj\quad(1\le j\le k),\qquad L\ge r+2k+4,
$$
where $L$ will be increased for the logical argument. A set of size $j\le k$ is *frequent* if it belongs to a disjoint pairwise exchangeable family of at least $L_j$ members. Call an inclusion-minimal nonempty frequent set an **atom**. All of these definitions are invariant under isomorphism.

**Overlap lemma.** Distinct atoms are disjoint.

Suppose two frequent sets $B,C$ of sizes at most $k$ have intersection $X$ nonempty and proper in both. Choose a mate $D$ of $C$ disjoint from $B\cup C$ in a witnessing family for $C$. Let $\tau$ swap $C,D$. In a witnessing family for $B$, retain all mates $B_i$ disjoint from $C\cup D$, losing at most $2k$ members including $B$. Let $\sigma_i$ swap $B,B_i$. The two supports intersect exactly in $X$. The commutator
$$
 \sigma_i\tau\sigma_i^{-1}\tau^{-1}
$$
is the product of the disjoint cycles $(x,\sigma_i(x),\tau(x))$ for $x\in X$ and fixes everything else. In the labels transported from $X$, these permutations generate the alternating group on the collection of sets
$$
 X,\quad \tau(X),\quad \sigma_i(X)\text{ for all retained }i,
$$
acting on corresponding slots. We use here that the cycles $(1,2,j)$ for $3\le j\le t$ generate $A_t$: conjugation and inversion first give all triples containing 1, which generate all 3-cycles.

This collection has at least $L_{|X|}$ members by the threshold spacing. In particular there are at least $r+2$. On any relation tuple of arity at most $r$ the effect of an odd permutation of the sets agrees with that of an even permutation: compose on the right with a swap of two sets not used by the tuple. Thus the whole symmetric group acts by automorphisms. This proves that $X$ is frequent. Two distinct minimal frequent sets can neither intersect properly in both nor contain each other, proving the lemma.

Exchangeability, with equality allowed, is an equivalence relation on the atoms: transitivity follows by conjugating swaps of disjoint atoms. We call its classes **families**. Every atom of size $j$ has at least $L_j$ atoms in its family, because automorphisms preserve minimality.

We need one further observation. If a set $B$ of size at most $k$ contains an atom $X$, and $\sigma$ swaps $B$ with $B'$, then $\sigma(X)$ is in the **same family** as $X$. Indeed choose an atom $D$ in the family of $X$ disjoint from $B\cup B'$, possible since there are more than $2k$ choices. Conjugate a swap of $X,D$ by $\sigma$ to see that $\sigma(X),D$ are exchangeable. In particular a pairwise exchangeable family of at least $L_k$ sets of any one size at most $k$ forces an atom family at least as large: take an atom inside the first set and transport it to each other set.

## 2. A permutation bound when large interchangeable families are absent

**Lemma.** For any fixed positive integers $k,r,R$, an $n$-point relational structure $A$ of arity at most $r$ having no pairwise exchangeable disjoint family of $R$ sets of the same positive size at most $k$ satisfies
$$
 \log|\operatorname{Aut}(A)|\le \frac{n}{k+1}\log n+O_{k,r,R}(n).
 \tag{2}
$$

We use the Praeger–Saxl bound: a primitive permutation group of degree $m$ not containing $A_m$ has order at most $4^m$. See [Maróti, p. 1](https://www.renyi.hu/~maroti/primitive.pdf#page=1). For related use of primitive sections and diagonal alternating factors under a minimal-degree hypothesis see [Kempe, Pyber and Shalev, §5](https://ems.press/content/serial-article-files/29484#page=16). Here small supports are allowed; what is excluded is a large interchangeable family. We give the other group details, in particular the argument lifting permutations from child sets to points.

Let $G=\operatorname{Aut}(A)$. On each $G$-orbit of size at most $k$ the total cost is at most $k!$, absorbed in $\exp(O_k(n))$. In a larger orbit of size $v$, take a maximal chain of permutation blocks through one fixed point, from the singleton to the whole orbit. Here a permutation block is a nonempty set whose translates are equal or disjoint. Let $P$ be the first block of size $p>k$ and $B$ its immediate predecessor, of size $b\le k$. The translates of $P$ partition the orbit into $v/p$ parts, called parents. In each parent the translates of $B$ give $m=p/b$ children of size $b$. The induced action of each parent stabilizer on its children is primitive: it is transitive, and a proper intermediate block system would give a permutation block strictly between $B$ and $P$.

The total log-cost of the action on parents is at most
$$
 \sum_{\text{parents }P}\log(n/p)
 \le \sum_P\frac{p}{k+1}\log(n/p),
 \tag{3}
$$
by bounding each orbit's parent action by $(v/p)!$. We now count inside the normal subgroup $K$ fixing each parent setwise and fixing points of the small orbits. The kernel of its action on all child sets has size at most $(k!)^n$.

Call a parent **large alternating** if the stabilizer's action on its $m$ children contains $A_m$ and $m$ exceeds a sufficiently large constant $M=M(k,r,R)$, to be fixed below. On all other parents the orders of the child actions have product $\exp(O_M(n))$ by the primitive bound or bounded degree. Let $K_0$ be the subgroup of $K$ acting trivially on the child **sets** of the other parents and evenly on the child sets of each large alternating parent. Its index in $K$ is at most $\exp(O_M(n))$, counting also the sign choices, and it is normal in $G$. On the children of each large alternating parent its projection is normal in the stabilizer action and contained in $A_m$, hence trivial or all of $A_m$ by simplicity.

The nontrivial child projections of $K_0$ together give a subdirect product of nonabelian simple groups. It decomposes as a direct product of diagonal copies over a partition of the factors, possibly with automorphism twists. Indeed, project off the last coordinate. The kernel there is normal in the last simple group. If full, that factor splits off; if trivial, the last coordinate is a surjective homomorphism of the preceding projection, which by induction is a product of simple groups. Exactly one of these maps nontrivially, since the images are commuting normal subgroups of a nonabelian simple group. Its map is an isomorphism.

For each diagonal copy all the degrees $m$ are equal by the group orders. After relabelling children it acts by the **same** even permutation of $[m]$ in all its parents. Here is a justification avoiding any exceptional small degrees. For $m$ large, every subgroup of index $m$ in $A_m$ is a point stabilizer. If intransitive, the smallest orbit has size one by the binomial index bound, and equality of orders finishes. A transitive primitive proper subgroup has order at most $4^m<(m-1)!/2$. In the imprimitive case it preserves a partition into equal parts of size $2\le u\le m/2$. The alternating group acts transitively on these partitions, since their stabilizer in the symmetric group contains an odd permutation. Their number exceeds $m$: for $u\ge3$ choose the part containing a fixed point in $\binom{m-1}{u-1}$ ways; for $u=2$ choose the partner of that point and then the partner of the first remaining point. This proves the index assertion. An isomorphism of two alternating factors therefore maps their point stabilizers bijectively to one another; conjugation on the stabilizers identifies the actions as claimed.

Consider a single diagonal copy, with parents indexed by $i$ and sizes $p_i=mb_i$. Its **fibers** $F_a$, $a\in[m]$, are the unions of the children numbered $a$ across these parents. Their common width is $w=\sum_i b_i$. We claim
$$
 w\ge k+1.
 \tag{4}
$$
Crucially, the diagonal action so far is only on child sets, not necessarily a split action on the points.

Suppose $w\le k$. Fix an odd prime $\ell>k$ and $D=\max(R,r+2,4)$. Choose $M$ so large that the preceding index argument holds and that there exist $D-1$ cycles of length $\ell$ on $[m]$ sharing just one common letter $a_0$ and otherwise having disjoint supports. For each cycle lift its action in this diagonal copy, with identity child action in all other copies, to an element of $K_0$. On every child fixed as a set the lift has order dividing $k!$ in that child. Raise the lift to a positive power divisible by $k!$ and congruent to 1 modulo $\ell$. Thus its prescribed cycle is unchanged and **every point outside its moved fibers is fixed**. Call the resulting lifts $g_1,\ldots,g_{D-1}$.

Their supports intersect pairwise exactly in $F_{a_0}$. For $i\ne j$ the commutator $g_i g_j g_i^{-1}g_j^{-1}$ acts by the disjoint cycles
$$
 (x,g_i(x),g_j(x)),\qquad x\in F_{a_0},
$$
and is the identity elsewhere. This is checked by following the four maps: $g_i$ and $g_j$ move the common fiber into disjoint private fibers, and the same is true of their inverses. In particular a point in the private support of $g_i$ outside $g_i(F_{a_0})$ returns unchanged because its inverse image under $g_i$ is still private. No assumption on the internal maps through the rest of the cycles is needed. The chosen bijections from $F_{a_0}$ to $g_i(F_{a_0})$ give coherent slot labels. These commutators generate the alternating group on the $D$ indicated fibers and fix all other points. By the unused-set argument of Section 1 we have full interchangeability, contradicting the hypothesis. This proves (4), including for imprimitive wreath products and twisted lifts.

The log-order contributed by this diagonal copy to the child action is at most
$$
 m\log m\le \sum_i\frac{p_i}{k+1}\log p_i
$$
by (4). Summing this bound over the disjoint groups of parents and adding (3), all remaining factors being at most exponential in $n$, proves (2).

## 3. Logical truncation preserving the canonical families

Let $h$ be the quantifier rank of the fixed sentence after writing all modulo predicates as predicates on sets. Let $d$ be a common multiple of its moduli, or 1 for ordinary MSO. Define $T_0=1$, $T_i=2^k(T_{i-1}+d)$, and increase $L$ in Section 1 so that also $L\ge T_h$.

In any model $A$, label each family coherently as in Section 1. Its blocks are its atoms, of some width $w\le k$. From a family of $m$ blocks keep an arbitrary
$$
 t=L_w+((m-L_w)\bmod d)
 \tag{5}
$$
of them, keeping all their slots. Keep every element outside the atoms, called the core. Truncate all families this way simultaneously and take the induced structure $A_0$. The core is not yet known to be bounded.

**Logical preservation.** A relation on a tuple is determined by the core entries, the family and slot of each other entry and the equality pattern of the blocks used within each family. Indeed the full slot-preserving symmetric actions on the families are independent because they have disjoint supports. In particular every pattern on at most $r$ arguments present before truncation still has a realization afterwards.

To see that the sentence is preserved, use the monadic second-order comparison game. Match core points by identity. Every block touched by a point move is paired with an entire corresponding block in the same family, with slots identified. Keep these pairings one-to-one and copy every chosen-set membership exactly on paired blocks and the core. For every family, classify the remaining blocks by the pattern of memberships in all selected sets on all their slots. With $i$ moves remaining require corresponding counts in each such part to be equal, or both at least $T_i$ and congruent modulo $d$. This holds initially by (5).

A point move into a previously unpaired block can be matched by pairing one block of the corresponding type, subtracting one from both counts. On a set move an old part splits into at most $2^k$ subparts, according to the new slot membership vector. If the two original counts are equal, copy the split. Otherwise copy exactly the subcounts less than $T_{i-1}$, and for each larger subcount allocate the smallest integer at least $T_{i-1}$ in its residue class modulo $d$. The total so allocated is at most $T_i$. At least one subcount is large because the old count was at least $T_i$. The remaining surplus on the responding side is a nonnegative multiple of $d$; assign it to one of the large subparts. These choices for all parts assemble into a single answering set. Atomic membership, point relations, equality, and cardinalities of selected sets modulo the prescribed moduli are preserved, the latter by summing the slot contributions in all parts. If set equality is primitive, it too is preserved since the counts of each membership pattern vanish simultaneously. This proves agreement by the game, equivalently by induction on formulas. In particular $A_0\in\mathcal C$.

**No new small supported automorphisms.** If a permutation of the retained points supported on at most $2k$ elements is an automorphism of $A_0$, it extends by the identity to an automorphism of $A$. Otherwise a violating tuple in $A$ could be brought into $A_0$ by permuting whole blocks within each family while fixing every point of the support. Indeed at most $2k$ retained blocks per family are touched by the support and at most $r$ blocks occur in the tuple. There are enough untouched retained blocks by $L\ge r+2k+4$. These transporting automorphisms commute with the extended permutation, giving a contradiction in $A_0$.

Consequently any frequent set in $A_0$ is frequent in $A$: each witnessing swap moves at most $2k$ points. Every retained atom remains frequent by (5) and remains minimal, since a smaller frequent subset would lift. Conversely any atom in $A_0$ contains an old atom by lifting frequency and taking a minimal subset in $A$. That old atom is retained in full, so minimality forces equality. The equivalence classes of atoms are also exactly the surviving parts of the old families, by lifting swaps and by restriction of the old ones. Thus the truncated structure is intrinsic up to isomorphism: the choices in (5) differ only by automorphisms.

By the last observation of Section 1 there is now **no** family of $L_k+d$ pairwise exchangeable disjoint sets of the same size at most $k$ in $A_0$. Indeed such a family would force an atom family at least as large, contrary to (5). If the orders of the truncated structures are unbounded, (2) and the orbit–stabilizer formula give, at arbitrarily large orders $n$,
$$
 f(n)\ge\frac{n!}{\exp(O(n))n^{n/(k+1)}}
       =n^{(1-1/(k+1))n}\exp(-O(n)).
 \tag{6}
$$
This contradicts the hypothesis of (1). Thus only finitely many truncated structures occur up to isomorphism. The argument does not require the structures at successive orders to form any coherent chain.

## 4. Expansions and intrinsic templates

Let $T$ be one of these finitely many truncated structures. Its core has size $c$, and its atom families are indexed by $i$, with widths $w_i$ and multiplicities $t_i$ as in (5). Choose once and for all coherent slot labels and enumerate the blocks of each family in $T$. Replace the multiplicities by any
$$
 m_i\ge L_{w_i},\qquad m_i\equiv t_i\pmod d .
 \tag{7}
$$
In particular $m_i\ge t_i$. Retain the old blocks and add copies. Define every relation on a tuple using the corresponding core, family, slot and block-equality pattern in $T$. Such a pattern is realizable there because each family has more than $r$ blocks. The interpretation is well-defined by the symmetric actions in $T$. The expanded structure $T(\mathbf m)$ has all the slot-preserving block permutations and satisfies the sentence by the same game as in Section 3.

We verify that the displayed blocks are its **actual atoms**, with no new families or merging. The support observation in Section 3 works for $T\subseteq T(\mathbf m)$ using the displayed blocks, even before minimality is verified: any automorphism of $T$ supported on at most $2k$ points still acts on the expansion fixing all new vertices. Conversely a swap supported on retained points restricts to $T$.

Every displayed block is frequent. Suppose a displayed block $B$ has a proper nonempty frequent subset $X$. By a block permutation take $B$ retained in $T$. For every other retained block $B'$ of that family, let $\sigma$ be its slot-preserving swap with $B$. Choose a mate $D$ of $X$ disjoint from $B\cup B'$ using the large size of a witnessing family for $X$. A swap of $X,D$ conjugated by $\sigma$ gives a swap of $\sigma(X),D$. Conjugating this last swap by the original swap of $X,D$ yields a swap of $X,\sigma(X)$ fixing all other points. It restricts to $T$, regardless of whether $D$ was retained. Hence in $T$ the corresponding subsets in all $t_i$ blocks are pairwise exchangeable, and $t_i\ge L_{w_i}\ge L_{|X|}$. This contradicts minimality of $B$ in $T$. The displayed blocks therefore are atoms.

Any other atom must lie in the core by the overlap lemma. All members of its family are atoms. If they all lie in the core, their swaps restrict to $T$, contradicting the definition of its core. If one is a displayed block, transport that block to a retained one in its family. A swap with the core atom then restricts to $T$ and makes this core subset exchangeable with all the retained blocks of that family, the same contradiction. Finally, any swap merging two different displayed families can be transported onto retained blocks and restricted to $T$, impossible. This proves the claimed canonicity.

It follows that truncating $T(\mathbf m)$ gives $T$ itself. Every original model is obtained by this construction from its truncation, since swapping blocks shows that the tuple patterns of its truncation determine all its relations. Choices of coherent slot labels cause no ambiguity in this last assertion. Fixing one reference block and its labels in each family only renames the slots. For two slot alignments from that reference block to another block, the two swaps differ by an internal permutation on each of these two blocks. The permutation on either block acts by itself as an automorphism: move the other block by a block permutation to avoid any given relation tuple, fixing the first. There are more than $r+1$ blocks. Thus changing the alignments amounts to independent internal automorphisms, which also extend when blocks are added. Equivalently, one can relabel all new copies from the same reference block while retaining the identity on the original $T$.

## 5. Counting without overcounting

Let $H_i\le S_{w_i}$ be the group of slot permutations acting on **one** block of family $i$ and fixing all other points, and let $h_i=|H_i|$. It is the same in all blocks of that family and in all expansions by conjugation and the small-support argument.

Define a finite group $\Gamma^*$ of automorphisms of $T$ as follows. Its elements may permute the core and the families, taking $i$ to a family $\pi(i)$ of the same width and truncated multiplicity. Require that block number $j$ in family $i$ goes to block number $j$ of $\pi(i)$ and that the same slot permutation is used in all blocks of each source family. The product $\prod_i H_i$, applied uniformly on each family, is normal in $\Gamma^*$ since conjugation transports single-block automorphisms. Put $\Gamma=\Gamma^*/\prod_i H_i$. Both groups act on the allowed multiplicity vectors by the indicated family permutations.

An isomorphism $T(\mathbf m)\to T(\mathbf m')$ must induce a permutation of the families taking $\mathbf m$ to $\mathbf m'$, with the corresponding widths and truncated multiplicities preserved, by Section 4. We check that it is uniform in the slots up to the stated independent internal actions. In a source family suppose blocks $a,b$ use slot maps $\sigma_a,\sigma_b$ into their respective target blocks. Conjugate the slot-preserving source swap of $a,b$ by the isomorphism and compose with the slot-preserving target swap. This gives an automorphism supported on the two target blocks, acting by $\sigma_a\sigma_b^{-1}$ and its inverse there, up to interchanging the two names. Each action separately lies in $H_{\pi(i)}$: for each relation tuple transport the companion block to some block not in the tuple, keeping the block under consideration fixed. The resulting automorphism agrees on that tuple with the single-block action. Thus every slot map in a family differs from one fixed map by left composition with an element of $H_{\pi(i)}$.

After correcting these independent actions and permuting the target blocks freely, the isomorphism is uniform and takes retained blocks in order to retained blocks. Restriction then gives an element of $\Gamma^*$. Conversely such a uniform element extends whenever it takes $\mathbf m$ to $\mathbf m'$, by the tuple-pattern rule. In particular two multiplicity vectors yield isomorphic expansions exactly when in the same $\Gamma$-orbit. For a fixed vector the automorphism order is
$$
 |\operatorname{Aut}(T(\mathbf m))|
   =|\Gamma_{\mathbf m}|\prod_i m_i!\,h_i^{m_i},
 \tag{8}
$$
where $\Gamma_{\mathbf m}$ is its stabilizer. Indeed a coset of uniform elements specifies the core map, family map and the slot-map cosets, leaving arbitrary block bijections and independent choices of one internal action on every block. The quotient by the uniform $\prod_i H_i$ prevents repeating the same slot cosets.

Different isomorphism types of truncated $T$ have disjoint expansions. Summing $z^n/|\operatorname{Aut}|$ over isomorphism types and applying orbit–stabilizer on the vectors in (8) gives the contribution to $\sum_n f(n)z^n/n!$ of one $T$:
$$
 \boxed{\displaystyle
 \frac{z^c}{|\Gamma|}
 \prod_i \sum_{\substack{m\ge L_{w_i}\\m\equiv t_i\pmod d}}
 \frac{(z^{w_i}/h_i)^m}{m!}.}
 \tag{9}
$$
For $d=1$ the sums are exponentials minus initial polynomials. For general $d$, filter exponential series by the $d$th roots of unity and remove the finitely many terms below the cutoff. This proves part 2.

## 6. Consequences

**Growth.** Choose any $k$ fulfilling the hypothesis of (1). For a template with at least one family let $j$ be the largest width. A term at total size $n$ in (9) has $\sum_i m_i\ge(n-c)/j$. There are at most polynomially many vectors for a given $n$. The product of their factorials satisfies
$$
 \prod_i m_i!\ \ge\ (\textstyle\sum_i m_i)!/u^{\sum_i m_i}
$$
for $u$ families, by the multinomial bound. Hence the labelled count from this template is at most $n^{(1-1/j)n}\exp(O(n))$.

In any residue class modulo $dj$ where a vector occurs, fix one such vector and increase only a width-$j$ multiplicity by multiples of $d$. This reaches every sufficiently large size in that residue. Stirling's formula in that single term of (9) gives the matching lower bound $n^{(1-1/j)n}\exp(-O(n))$. Templates without families have finite support. Taking a common period over the finitely many templates and, in each residue, the largest contributing width proves part 1, replacing $k$ by the largest width actually used (or 1 for finite support). Equivalence relations with all classes of size exactly $k$ have $n!/((k!)^{n/k}(n/k)!)$ labelled models at multiples of $k$ and none elsewhere, realizing each claimed exponent.

**Modular periodicity.** We avoid divisions in rings of positive characteristic. For a fixed template first count the blocks without the core or the factor $1/|\Gamma|$. They form labelled set partitions into types $i$ of width $w_i$, with $w_i!/h_i$ decorations on each such block, an integer. The number for a prescribed vector $\mathbf m$ on $N=\sum_i w_i m_i$ labels is $N!/\prod_i(m_i!h_i^{m_i})$ as in (9).

To impose (7), keep a finite state for each multiplicity, recording it exactly below the cutoff and by its residue modulo $d$ thereafter. Increment of type $i$ is a deterministic transition $\delta_i$ on the combined state. Let $F_s(N)$ count all decorated partitions with state $s$, starting with the empty partition in the zero state and using zero counts for negative arguments. The block containing the first label gives, for $N\ge1$,
$$
 F_s(N)=\sum_i\binom{N-1}{w_i-1}\frac{w_i!}{h_i}
 \sum_{\delta_i(s')=s} F_{s'}(N-w_i).
 \tag{10}
$$
For fixed $a$, $\binom{N-1}{a}$ is periodic modulo any integer $M>0$ for $N\ge1$: the falling factorial modulo $M a!$ determines the quotient modulo $M$. Consequently (10) iterates a deterministic finite state modulo $M$, storing a bounded window of counts and a coefficient phase. All its sequences are ultimately periodic modulo $M$.

Multiply the sum of accepting states at $N=n-c$ by the falling factorial $(n)_c$ accounting for the ordered core. This is $|\Gamma|$ times the labelled count for the template. Apply the result with $M=m|\Gamma|$ and divide the congruence by $|\Gamma|$ in the integers. Summing the finitely many templates proves ultimate periodicity modulo $m$.

For sharpness recall Fischer's iterated-matching construction, also described in [Fischer–Makowsky, §9](https://drops.dagstuhl.de/storage/00lipics/lipics-vol288-csl2024/LIPIcs.CSL.2024.26/LIPIcs.CSL.2024.26.pdf#page=13). Here is a quaternary version giving the exact growth. A quaternary relation is a total preorder on ordered pairs, invariant in rank under reversing a pair, with the diagonal pairs precisely the minimum rank. For each rank require that the pairs of that rank or lower form an equivalence relation. At consecutive ranks require each class at the higher rank to be the union of exactly two classes at the preceding rank. These are first-order tests, using pairs as rank representatives and absence of an intermediate rank to test consecutiveness. The maximum rank gives the universal relation. Thus for $n>0$ a model exists exactly when $n$ is a power of two. At each step pair all the current classes, starting from singletons. This specifies the whole preorder uniquely, since the rank of a pair is the first step at which its entries are equivalent. Multiplying the perfect matching counts for $n,n/2,\ldots,2$ gives $n!/2^{n-1}$, an odd number since $\sum_{j\ge1}\lfloor n/2^j\rfloor=n-1$ on powers of two. The count has $\rho=1$ and is not ultimately periodic modulo 2. Thus the strict threshold in part 3 cannot be replaced by $\rho\le1$.

**Spectrum enumeration.** Formula (10) and the finite core correction evaluate $f(n)$ exactly in deterministic time polynomial in $n$: there are fixed numbers of states and widths, and the counts have $O(n\log(n+2))$ bits, by (9) or by counting decorated partitions. This is a nonuniform-in-the-sentence existence argument; the finitely many templates and constants are fixed for the class. If $f$ is positive and strictly increasing from $n=1$, test membership of an integer $y$ in its range by evaluating $f(1),\ldots,f(y)$. The time is polynomial in $y$, hence single exponential in its binary length. The [Jones–Selman theorem](https://doi.org/10.2307/2272354) makes this range a first-order spectrum, whose increasing enumeration is $f$. This proves part 4. $\square$

## References

* A. Durand, N. D. Jones, J. A. Makowsky and M. More, [*Fifty years of the spectrum problem: survey and new results*](https://arxiv.org/abs/0907.5495), Bulletin of Symbolic Logic **18** (2012), 505–553, §3.3; [journal version](https://doi.org/10.2178/bsl.1804020).
* E. Fischer and J. A. Makowsky, [*The Specker–Blatter theorem revisited*](https://doi.org/10.1007/3-540-45071-8_11), COCOON 2003, 90–101.
* E. Fischer and J. A. Makowsky, [*Extensions and Limits of the Specker–Blatter Theorem*](https://doi.org/10.4230/LIPIcs.CSL.2024.26), CSL 2024, in particular §9 for the iterated matching sequences and their encoding in smaller arity.
* N. D. Jones and A. L. Selman, [*Turing machines and the spectra of first-order formulas*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/turing-machines-and-the-spectra-of-firstorder-formulas/0F873BEDB7C37066E586748F5847D624), Journal of Symbolic Logic **39** (1974), 139–150.
* J. Kempe, L. Pyber and A. Shalev, [*Permutation groups, minimal degrees and quantum computing*](https://ems.press/content/serial-article-files/29484#page=16), Groups Geom. Dyn. **1** (2007), 553–584, Lemma 10 and Proposition 11.
* M. C. Laskowski and C. A. Terry, [*Jumps in speeds of hereditary properties in finite relational languages*](https://arxiv.org/abs/1803.10575), Journal of Combinatorial Theory B **154** (2022), 93–135.
* C. E. Praeger and J. Saxl, [*On the orders of primitive permutation groups*](https://doi.org/10.1112/blms/12.4.303), Bulletin of the London Mathematical Society **12** (1980), 303–307; see also A. Maróti, [*On the orders of primitive groups*](https://www.renyi.hu/~maroti/primitive.pdf), Journal of Algebra **258** (2002), 631–640.

## Reproducibility

This is a nonuniform existence theorem for each fixed sentence. The proof uses no computer search. Equations (8)–(10) specify the automorphism factor, generating function and integer recurrence once the finitely many templates are known.
