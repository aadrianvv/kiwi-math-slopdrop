# The first factorial jump for labelled counts of monadic second-order classes

**Research draft.** Let $\varphi$ be a fixed monadic second-order sentence in a finite relational vocabulary of arbitrary fixed arities. Its labelled count is
$$
 f(n)=|\{A:\operatorname{dom}(A)=[n],\ A\models\varphi\}|.
$$
We count interpretations on a specified set, not isomorphism classes. Second-order variables range over **sets of elements**, not relations of higher arity. First-order sentences are included. There is no assumption of closure under induced substructures.

**Theorem.** Exactly one of the following holds:

1. There are finitely many rational polynomials $P_j$ such that, for all sufficiently large $n$,
$$
 f(n)=\sum_{j=1}^b P_j(n)j^n .
$$
In fact the exponential generating function is a polynomial in $z,e^z$ over $\mathbb Q$.
2. For some constant $C$ and arbitrarily large $n$,
$$
 f(n)\ge n^{n/2}\exp(-Cn).
$$

The first alternative holds exactly when the numbers of transposition classes of the models are bounded. The exponent $1/2$ is sharp. The second alternative need not hold at all large sizes.

This concerns arbitrary definable classes. The corresponding jumps for **hereditary** classes in all finite relational languages are due to [Laskowski and Terry](https://arxiv.org/abs/1803.10575). For a nonhereditary class it is not enough to pass to its hereditary closure, whose labelled counts can be much larger.

An application concerns [Durand, Jones, Makowsky and More, §3.3, Open Question 10 and the converse immediately following it](https://webusers.imj-prg.fr/~arnaud.durand/papers/DJMMbsl11.pdf#page=13). They ask in the forward direction about realizing increasing labelled counts as the increasing enumeration of a first-order spectrum, and in discussing the converse single out the sequence $p_n$ of successive primes. We obtain the forward implication in the first alternative, and show that the prime sequence **cannot** be a labelled count. The unrestricted forward question is not asserted here.

## 1. Cutting large transposition classes

In a finite structure $A$, elements are twins if they coincide or if their transposition, fixing every other point, is an automorphism. This is an equivalence relation by conjugating transpositions, and all permutations within one class fixing everything else are automorphisms. Every isomorphism preserves the partition.

Let $r\ge1$ bound all relation arities, $h$ be the quantifier rank of $\varphi$, and $L=\max(r+2,2^h)$. In each class retain $\min(L,|C|)$ arbitrary members and take the induced structure $A_0$. Simultaneous truncation of arbitrarily many classes has both of the following properties.

* The twin classes of $A_0$ are exactly the surviving parts of the old classes. Within a class this is immediate. For two survivors $x,y$ in different classes some relation tuple witnesses that swapping them changes membership. Besides $x,y$ there are at most $r$ distinct elements to retain as witnesses. In each class independently, use an internal permutation fixing $x,y$ to bring all these elements into the retained portion. This is possible by the choice of $L$, and the permutation commutes with the swap. Thus non-twins remain non-twins.
* $A$ and $A_0$ agree on $\varphi$. In the monadic second-order game, match previously selected points within corresponding classes, preserving equality and all selected-set memberships. With $i$ moves remaining, partition the unselected points in each class by membership vectors for the selected sets. Require each pair of corresponding counts to agree or both to be at least $2^i$. This holds initially. A new point move can be matched in the corresponding part, since removing one from both large counts leaves at least $2^{i-1}$ in each. For a set move copy its membership on matched points. In every unselected part with equal counts copy the split sizes. If both counts are large, copy any side smaller than $2^{i-1}$ exactly and leave at least $2^{i-1}$ on the other side; if neither side is small give both sides at least $2^{i-1}$. These choices in disjoint parts give **one** answering set. At zero moves the point map preserves all atomic relations since each depends just on equality and the classes of its arguments. Emptiness of any membership part is preserved as well. This proves the game claim, or equivalently the assertion by induction on formulas.

The same arguments apply to expansion: replace each class of size $L$ in a truncated model by any number at least $L$ of elements, independently. Define its relations on a tuple by any realization of the same equality and class pattern in the truncated model. Such a realization exists since $L>r$, and within-class permutations ensure independence of the choice. No different classes merge: for chosen elements in two classes transport a witnessing tuple from the truncated model. The same game proves the expanded structure still satisfies $\varphi$.

## 2. Bounded numbers of classes

Suppose there are at most $b$ classes in every model. There are then only finitely many truncated models up to isomorphism. For one of them $T$, remember its twin classes as distinct parts, with their truncated sizes $l_i$. Let $a_T$ be the order of the permutation group on these parts induced by automorphisms of $T$, **not** the order of the full automorphism group on its points.

For this $T$ assign the labels in $[n]$ to the parts with sizes exactly $l_i$ when $l_i<L$ and at least $L$ otherwise. Each assignment gives exactly one structure by the expansion rule. Every resulting labelled structure is counted by exactly $a_T$ assignments: its actual classes are intrinsic, and the bijections from the parts of $T$ to them compatible with the truncated sizes and relation patterns differ precisely by the induced group just described. This is true even when two classes with the same truncated size have different expanded sizes. No structure occurs for two nonisomorphic truncations. The exponential generating function is therefore
$$
 \sum_T \frac{1}{a_T}
 \prod_{i:l_i<L}\frac{z^{l_i}}{l_i!}
 \prod_{i:l_i=L}
 \left(e^z-\sum_{v=0}^{L-1}\frac{z^v}{v!}\right).
$$
A term $z^m e^{jz}$ for $j>0$ contributes $n(n-1)\cdots(n-m+1)j^{n-m}$ to the labelled count for $n\ge m$; the terms with $j=0$ affect only finitely many $n$. This proves the stated first alternative.

## 3. Automorphism groups with small transposition classes

We show that every $n$-element relational structure of arity at most $r$ with all twin classes of size at most $L$ satisfies
$$
 |\operatorname{Aut}(A)|\le \exp(C_1 n)\, n^{n/2},
 \tag{1}
$$
where $C_1$ depends only on $r,L$.

We use the classical primitive-group bound of Bochert: a primitive subgroup of $S_t$ not containing $A_t$ has index at least $\lfloor(t+1)/2\rfloor!$ (see [Maróti, p. 1](https://www.renyi.hu/~maroti/primitive.pdf#page=1)). In particular its order is at most $\exp(O(t))t^{t/2}$. We will account separately for large alternating groups whose actions in different places can be coupled.

Let $G=\operatorname{Aut}(A)$. In each nonsingleton orbit of size $m$ choose a system of blocks of imprimitivity of smallest block size $t>1$, allowing the whole orbit as one block. The setwise stabilizer of a block acts primitively on that block: transitivity follows from the block property, and any smaller nontrivial block for the stabilizer would also be a block for $G$. Within the orbit there are $m/t$ blocks, and the cost of the action on them is at most $(m/t)!$. Let $K$ be the normal subgroup fixing every chosen block setwise in every orbit. Fixed points make no contribution.

Call a block of size $t>\max(L,r+1,5)$ large alternating if its induced stabilizer contains $A_t$. On every other block the induced stabilizer has size at most $\exp(C_2 t)t^{t/2}$ by Bochert or bounded size. Let $K_0\le K$ act trivially on all these other blocks and evenly on each large alternating block. This is normal in $G$, since $G$ transports blocks and preserves the chosen classification. Thus
$$
 [K:K_0]\le
 2^{\#\{\text{large alternating blocks}\}}
 \prod_{\text{other blocks}}\exp(C_2 t)t^{t/2}.
$$

On a large alternating block, the projection of $K_0$ is normal in its induced stabilizer and lies in $A_t$. By simplicity it is trivial or all of $A_t$. Ignoring trivial projections, $K_0$ is consequently a subdirect product of nonabelian simple groups. Such a subgroup is a product of diagonal copies, with possible automorphism twists, over a partition of the factors. To see this, project off the last coordinate. The kernel in that coordinate is normal in its simple group, so either the full factor splits off, or the subgroup is the graph of a surjective homomorphism from the preceding projection onto the last factor. By induction the preceding projection is a direct product of simple groups, and exactly one of these maps nontrivially: their images are commuting normal subgroups of a nonabelian simple group. The nontrivial map is an isomorphism, proving the description.

No diagonal copy can involve just one block. Otherwise $G$ would contain all even permutations on that block fixing the rest of the universe. On any relation tuple of arity at most $r$, the effect of any odd permutation of the block is also realized by an even one, by composing on the right with a swap of two unused block elements. Thus every permutation of the block would be an automorphism, contradicting $t>L$. Each diagonal copy therefore involves at least two isomorphic simple factors. Regardless of twists,
$$
 |K_0|\le\prod_{\text{large alternating blocks}}|A_t|^{1/2}
 \le\prod_{\text{large alternating blocks}} t^{t/2}.
$$
Combining the estimates, the contribution from each orbit, apart from factors exponential in its size, is at most
$$
 (m/t)!\ t^{m/2}
 \le (m/t)^{m/2}t^{m/2}=m^{m/2},
$$
where $t\ge2$. Multiplying proves (1); independence of different orbit actions was not assumed.

## 4. The jump and the spectrum consequences

If the number of twin classes is unbounded, take models with arbitrarily many classes and truncate them as in Section 1. The truncated models have unbounded orders $n$, all class sizes at most $L$, and they still satisfy $\varphi$. At each such order the orbit of this one structure on $[n]$ supplies at least
$$
 \frac{n!}{\exp(C_1 n)n^{n/2}}
 \ge n^{n/2}\exp(-C_3 n)
$$
labelled models. This proves the second alternative and excludes the first. In particular there is no assumption that the large structures at different orders belong to a coherent infinite family. The exponent is attained by perfect matchings, definable in first-order logic, with count $n!/(2^{n/2}(n/2)!)$ for even $n$ and zero otherwise.

Suppose $f(n)$ is strictly increasing and positive on $n\ge1$ and the first alternative holds. Its range is a first-order spectrum. Indeed, given a binary integer $m$, test $n=1,\ldots,m$ for $f(n)=m$, using the fixed expression and a finite table of initial values. Exact evaluation uses $O(m+1)$-bit integers after clearing a fixed common denominator, hence deterministic time polynomial in $m$, single exponential in its bit length. Apply the Jones–Selman characterization of first-order spectra by nondeterministic single-exponential time on binary inputs. The increasing enumeration of this spectrum is exactly $f$. In particular this gives the forward answer whenever $\limsup \log f(n)/(n\log n)<1/2$.

Conversely the prime sequence $p_n$ is not a labelled count even eventually. Its growth $p_n\sim n\log n$ excludes the second alternative, so it would be eventually a sum of the indicated exponential polynomials. A nonzero highest base greater than one forces exponential growth; with highest base one this is an ordinary polynomial, again impossible. In fact no eventually strictly increasing function of the first alternative can take only prime values eventually. For otherwise take a prime value $p=f(n)$ greater than every base and not dividing a common denominator of the polynomials. Then $f(n+p(p-1))\equiv f(n)\pmod p$ by Fermat's theorem and polynomial congruences, contradicting strict increase and primality.

## References

* A. Durand, N. D. Jones, J. A. Makowsky and M. More, [*Fifty years of the spectrum problem: survey and new results*](https://arxiv.org/abs/0907.5495), Bulletin of Symbolic Logic **18** (2012). See [§3.2 and Definition 3.4](https://webusers.imj-prg.fr/~arnaud.durand/papers/DJMMbsl11.pdf#page=10) for the enumeration and labelled-count conventions, and [the discussion immediately following Question 10](https://webusers.imj-prg.fr/~arnaud.durand/papers/DJMMbsl11.pdf#page=13) for the prime example. The forward question is distinct from its converse.
* N. D. Jones and A. L. Selman, *Turing machines and the spectra of first-order formulas*, Journal of Symbolic Logic **39** (1974), 139–150.
* M. C. Laskowski and C. A. Terry, [*Jumps in speeds of hereditary properties in finite relational languages*](https://arxiv.org/abs/1803.10575), Journal of Combinatorial Theory B **154** (2022), 93–135.
* A. Maróti, [*On the orders of primitive groups*](https://www.renyi.hu/~maroti/primitive.pdf), Journal of Algebra **258** (2002), 631–640. The first page recalls Bochert's bound.
