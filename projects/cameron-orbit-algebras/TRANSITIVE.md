# Two transitive extensions: the random two-graph and the sector actions

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r436.md). This is not peer review or formal verification.

Proposed proofs, not externally verified. No dependency on a conjectural classification of permutation groups or their reducts.

## 1. Questions and answers

For a permutation group $G$ write $A(G)$ for its orbit algebra. In degree $n$ these are invariant functions on unordered $n$-element subsets. Multiplication sums over splittings of the argument into two disjoint parts, of the prescribed sizes, first part going to the first function. The field has characteristic zero.

Cameron's [*The algebra of an age*](https://www.cambridge.org/core/books/abs/model-theory-of-groups-and-automorphism-groups/algebra-of-an-age/39EE665D747C7B6176562ECADC879330) (1997), final section on transitive extensions, poses two polynomiality problems in the continuations of Examples 1 and 3. See also the [author text as reproduced here](https://www.academia.edu/98010990/The_algebra_of_an_age), printed manuscript pp. 6–7.

* **Yes** for the countable universal homogeneous two-graph: an explicit polynomial generator for each unlabelled connected even graph, including the singleton.
* **No** for $H(q)$ for every $q\ge2$, including the homogeneous local order. In fact the algebra is not even an ungraded polynomial algebra. The one-sector exception has one polynomial generator.

An additional application to the global palette question of [Tarzi, *Multicoloured Random Graphs: Constructions and Symmetry*, Ch. 5, printed pp. 97–98](https://arxiv.org/pdf/1406.7870#page=127) is given in §6. These questions concern polynomiality, not just absence of zero-divisors.

## 2. Generators for the two-graph

Take the countable random graph $R$ and declare a triple to be in $T$ when it has an odd number of edges. Two labelled graphs have the same triple parities precisely when they differ by a cut switch (flip each edge/nonedge across a cut). Indeed the edgewise differences modulo two satisfy $d_{ij}=d_{io}+d_{jo}$ on choosing a root $o$, putting $d_{oo}=0$. This works also on sets of size at most two. Every two-graph, i.e. triple system of even parity on every four-set, is so represented: set root edges to zero and read the others off from triples with the root. In particular every finite one is realized.

A finite partial isomorphism of $T$ extends over any new point. The source graph on the enlarged set can be switched to match the target on old vertices; realize its new adjacencies by the random graph property. Back-and-forth gives homogeneity. Thus in degree $n$ we need precisely the functions on labelled graphs on $n$ vertices invariant under relabelling and switching. This also identifies the model with the universal homogeneous one in the question.

For a graph $F$ on the same vertices as $B$ put
$$
\chi_F(B)=(-1)^{|E(F)\cap E(B)|}.
$$
These characters are a basis by ordinary sign orthogonality, summing over all labelled $B$. A switch at vertex $i$ acts on $\chi_F$ by $(-1)^{\deg_F(i)}$, so switching invariance retains exactly the **even** $F$ (every degree even). Relabellings just permute these characters. The sum $P_F$ over all distinct labelled versions of $F$ therefore gives a basis indexed by unlabelled even graphs. Evaluate it on $R$ restricted to the input subset.

In $P_F P_J$, a splitting and a labelled graph of each type on its side specify exactly a labelled disjoint union with its components assigned to the two factors; cross edges of the input receive no test. Consequently, if $F$ has $m_C$ components of each connected type $C$, then
$$
\prod_C P_C^{m_C}=\left(\prod_C m_C!\right)P_F .
$$
All monomials in the proposed generators thus form a basis. This uses the standard cycle-space/cut-space duality. The equality of the numbers of two-graphs and even graphs is classical (Mallows and Sloane, 1975); the point is to give actual functions whose product respects the component decomposition, as requested also in [Cameron's lecture notes, p. 19](https://webspace.maths.qmul.ac.uk/p.j.cameron/csgnotes/ipgn.pdf#page=19).

## 3. The twisted cyclic shuffle description of $H(q)$

Use the circle of circumference $q$, and a countable dense subset $D$ with no two points congruent modulo $1$, as in Cameron's construction. Preserve circular order and, on ordered pairs of distinct points, the sector $\lfloor(z'-z)\bmod q\rfloor$ in $\mathbb Z/q$. The automorphism group is $H(q)$. If $q=1$, there is one orbit per size and the constant singleton function generates freely. Now let $q\ge2$.

From a cut $\theta$ avoiding the points and their integer shifts, write each point as $\theta+c+t$ modulo $q$, with colour $c\in\mathbb Z/q$ and $0<t<1$. Read any finite subset in order of increasing $t$. The possible words are all words on the $q$ colours. Moving the cut across the first fractional position acts on a word by
$$
c_1 c_2\cdots c_n\longmapsto c_2\cdots c_n\,\sigma(c_1),\qquad \sigma(c)=c-1 .
\tag{1}
$$
For nonempty words repeating the move $n$ times decrements all colours. The orbit of the word under this move exactly parametrizes the orbit of the subset:

* If two words agree after moving cuts, match their points in that order. In each cut presentation the fractional interval is a countable dense order with each colour dense (on the subset of fractional positions). A colour-preserving back-and-forth extends the match. The resulting bijection preserves all sectors and circular order.
* Conversely read starting at a chosen member $z$ of the finite subset, in colour zero at fractional position zero. This is equivalent to cutting just before $z$, hence is a representative in (1). The other colours are the sectors from $z$. Within a colour the order is read by circular order from $z$; for different colours $c_i,c_j$ the sector from $i$ to $j$ is $c_j-c_i-\mathbf 1_{t_j<t_i}$ modulo $q$, distinguishing the two orders. So corresponding marked points under an automorphism give identical words.

For the product use a common cut. Each splitting of a word distributes its positions between two subwords keeping the internal orders, i.e. gives exactly the shuffle product on word coefficients, with multiplicities. Thus the desired algebra consists of the finite linear combinations of coefficient functions constant under (1) on words of each length.

## 4. Untwisting conjugation

We explain an algebraic change of variables for this shuffle problem. We can extend scalars to include the $q$-th roots of unity: polynomiality would persist and every graded piece is finite dimensional, given by word-orbit indicators. Use the completed tensor algebra of noncommuting series on $q$ letters with length grading and the coproduct determined multiplicatively by
$$
\Delta x=x\otimes1+1\otimes x
$$
on letters. All operations below are interpreted degree by degree, completing also in the tensor product. Let $U$ consist of series of constant term one with $\Delta g=g\otimes g$, and let $\mathfrak l$ consist of primitive series ($\Delta u=u\otimes1+1\otimes u$). The usual formal exponential and logarithm are inverse bijections between $\mathfrak l$ and $U$, by applying $\Delta$ and using commutativity between the two tensor factors. In particular $U$ is a group, and the bracket of primitives is primitive. The linear permutation $\sigma$ extends to all of this.

Polynomial functions here mean polynomials in finitely many word coefficients. The shuffle algebra identifies with these functions on $U$: multiplying two coefficients gives the shuffle by the coproduct identity. Linear independence is seen by evaluating on $\exp(t_1 x_1)\cdots\exp(t_n x_n)$ for letters $x_i$ (repetition allowed) and extracting the coefficient of $t_1\cdots t_n$, which picks out exactly the given word. The empty word is read at the identity.

Writing $F$ also for the coefficient functional on the tensor algebra, (1) says $F(ab)=F(b\,\sigma(a))$ for words $a,b$, hence for all series by linearity and finite support. Conversely it suffices to have this identity on $U\times U$, by the same separate coefficient extraction on the two inputs. So the orbit algebra is precisely the polynomial functions invariant under
$$
x\longmapsto g^{-1}x\,\sigma(g),\qquad g\in U .
\tag{2}
$$
The untwisted conjugation-invariant/cyclic shuffle correspondence is well known; see [Diehl, Preiß and Reizenstein, Theorem 2.11](https://arxiv.org/pdf/2412.19670). The twist in (1) cannot simply be dropped.

**Restriction lemma.** Restriction to $U^\sigma$ is an isomorphism from the invariants in (2) to the polynomial functions on $U^\sigma$ invariant under ordinary conjugation by $U^\sigma$.

**Proof.** Decompose $\mathfrak l$ by the averaging projection $P=q^{-1}\sum_{j=0}^{q-1}\sigma^j$; $1-\sigma$ is invertible on $\ker P$ in each degree. Each $x\in U$ has a unique presentation
$$
x=\exp(-u)\exp(v)\exp(\sigma u),\qquad
u\in\ker P,\quad v\in\mathfrak l^\sigma.
$$
Indeed in degree $d$ of the logarithm the right side gives $v_d+(\sigma-1)u_d$ plus terms polynomial in strictly lower degrees. This correction is primitive, since the lower-degree inputs alone give a product in $U$. Thus solve uniquely in each degree and polynomially in the input through that degree. In particular every orbit meets $U^\sigma$, via a choice polynomial in each finite truncation.

Two fixed elements $a,b$ in the same twisted orbit are ordinarily conjugate **within** $U^\sigma$. If $b=g^{-1}a\sigma(g)$, multiply all $q$ successive $\sigma$-translates to get $b^q=g^{-1}a^q g$. Powers have unique $q$-th roots by logarithms, so $b=g^{-1}ag$ and consequently $g=\sigma(g)$. This proves both injectivity and surjectivity: any ordinary invariant extends by evaluation at $\exp(v)$ in the presentation above, independently of the fixed representative. $\square$

## 5. Four effective letters even for two sectors

Use an eigenbasis of letters for $\sigma$, with $x$ fixed and $y$ of eigenvalue a primitive $q$-th root. All word coefficients below are in this basis. For $i=1,2,3,4$, let
$$
n_i=2i-1,\qquad w_i=y^{q-1}x^{n_i}y .
$$
On $U^\sigma$ write $v_i(g)$ for the coefficient of $w_i$, $b_{ij}(g)$ for that of $w_iw_j$, and use the standard basis $e_1,\ldots,e_4$ to put
$$
v=\sum_i v_i e_i,\qquad
B=\sum_{i<j}(b_{ij}-b_{ji})e_i\wedge e_j,\qquad
T=v\wedge B .
$$
A coefficient on a word in $x,y$ vanishes on fixed elements unless its number of $y$'s is a multiple of $q$. Every proper nonempty prefix of $w_i$ fails that condition; in $w_iw_j$ the only proper nonempty prefix satisfying it is $w_i$. Thus
$$
v(gh)=v(g)+v(h),\qquad
b_{ij}(gh)=b_{ij}(g)+b_{ij}(h)+v_i(g)v_j(h),
$$
and $B(gh)=B(g)+B(h)+v(g)\wedge v(h)$. Conjugation preserves $v$ and changes $B$ only by a wedge with $v$. Hence $v_i$ and the four coordinates $T_{ijk}$ for $i<j<k$ are invariant. They satisfy
$$
v_1T_{234}-v_2T_{134}+v_3T_{124}-v_4T_{123}=0 .
\tag{3}
$$
This is the familiar four-letter signed-volume relation (see [Diehl–Preiß–Reizenstein, Remark 2.14](https://arxiv.org/pdf/2412.19670#page=11), crediting Adin–Gessel–Reiner–Roichman, *Cyclic quasi-symmetric functions*, p. 496). The issue is to realize it on the fixed subgroup for the twist and prove it obstructs freeness **inside the full invariant algebra**.

Write $\mathfrak m$ for the ideal of ordinary invariants on $U^\sigma$ vanishing at the identity. We claim the eight functions are independent modulo $\mathfrak m^2$. Take the fixed primitives
$$
P_i=q^{-1}\operatorname{ad}_y^{q-1}\operatorname{ad}_x^{n_i}(y),\qquad
\operatorname{ad}_a(b)=ab-ba .
$$
The coefficient of $w_i$ before division by $q$ is $1+(-1)^{n_i+1}(q-1)=q$: the final $y$ comes either from the inner word or from one right multiplication by $y$ in the outer bracket. The other $w_j$ have different lengths. Thus the linear term of $v(\exp(sP_i))$ is $s e_i$. The coordinates of $T$ have no linear term and neither does any product from $\mathfrak m^2$.

For every ordinary invariant its differential at the identity kills any bracket $[P_j,P_k]$, by conjugating $\exp(tP_k)$ by $\exp(sP_j)$ and comparing the mixed coefficient $st$. Consequently on the curve
$$
\exp\big(sP_i+t[P_j,P_k]\big)
$$
every element of $\mathfrak m^2$ has zero mixed coefficient: in each product both factors have zero constant term and both have zero linear coefficient in $t$. But the linear coefficient in $t$ of $B$ is $2e_j\wedge e_k$: multiply the two primitives in each order and use the unique admissible split of $w_a w_b$ proved above, noting that primitives have zero constant term. The linear coefficient of $v$ in $t$ is zero by the unsplittability of $w_a$. Therefore the mixed coefficient of $T$ is $2 e_i\wedge e_j\wedge e_k$. Varying increasing triples proves the claimed independence.

In a polynomial algebra, even with infinitely many variables, at a field-valued point the map
$$
\operatorname{Sym}^2(\mathfrak m/\mathfrak m^2)\ \longrightarrow\ \mathfrak m^2/\mathfrak m^3
$$
is injective: subtract the values of the variables and read ordinary quadratic terms. The nonzero quadratic form (3) contradicts this. The restriction lemma proves the negative answer for every $H(q)$ with $q\ge2$.

## 6. Global colour permutations

For completeness let $R_m$ be the random complete graph with $m$ possible colours on an unordered pair, and let $H\le\operatorname{Sym}(m)$. Allow automorphisms which permute the colours by a single element of $H$ simultaneously everywhere. Denote the resulting permutation group on vertices by $D_H$. We claim
$$
A(D_H)\text{ is polynomial}\quad\Longleftrightarrow\quad H=1.
$$
In particular this answers the question in [Tarzi, p. 98](https://arxiv.org/pdf/1406.7870#page=127) for $H$ fixing a designated transparent colour, negatively for the proposed extra case of a single transposition. The simultaneous action on several families of variables matters, not just the action on each family separately. This is not local switching.

Let $W$ be the zero-sum subspace of functions on the palette. Decompose the function space on each edge as constants plus $W$. The tensor product over pairs is the function space of labelled coloured graphs. Choosing a basis of $W$, its tensor basis is indexed by a support graph (the nonconstant edges), decorated at those edges by basis elements. Take sums over distinct relabellings. As in §2, products of connected decorated sums are factorial multiples of the sums for the corresponding disjoint unions. Thus the algebra before allowing $H$ is polynomial on the vector space of connected sums, a standard form of the connected-graph description. This identification is equivariant: palette permutations preserve constants and $W$, and the subspace for each fixed unlabelled support graph. Every finite colour-permuting isomorphism with one prescribed global palette permutation extends by back-and-forth. Consequently the desired algebra is the $H$-invariants of this polynomial algebra.

Among the generators, the single-edge and triangle summands together give the representation
$$
M=W\oplus\operatorname{Sym}^3 W
$$
since all six permutations of the triangle edges occur. Both are faithful: $W$ together with the trivial summand gives the permutation representation; any element trivial on $\operatorname{Sym}^3 W$ has all its eigenvalues on $W$ cube roots of one and, when there are two eigenvalues $\lambda,\mu$, also $\lambda^2\mu=1$, forcing them all equal. The scalar is real by the rational representation, hence one. We may argue over $\mathbb C$, or after adjoining roots of unity (the same eigenvalue test uses that the rational permutation matrix on $W$ cannot be a nonrational scalar). Thus every nonidentity element moves at least two dimensions on $M$.

The invariant subalgebra $\operatorname{Sym}(M)^H$ is an augmentation-preserving algebra retract by putting all other generator summands equal to zero. If the large invariant algebra were polynomial, so would be this retract: the retraction gives a split injection on cotangent spaces at the augmentations, so the maps from symmetric powers of the cotangent space to the associated graded pieces of the retract are injective, as they are in the polynomial ring. Homogeneous lifts of a basis of the retract's cotangent space then generate by induction in the positive grading (give every variable of $M$ degree one), and have no relation by taking the smallest ordinary polynomial degree of any proposed relation.

Finally put $d=\dim M$. For a finite group acting as above the Hilbert series of this retract, using ordinary polynomial degree, is
$$
\frac1{|H|}\sum_{h\in H}\frac1{\det(1-t h\mid M)}
$$
by averaging traces on symmetric powers. At $t=1$ only the identity contributes a pole of order $d$ and the coefficient at order $d-1$ is zero, since each other fixed space has codimension at least two. A polynomial presentation by homogeneous generators must have finitely many of them (transcendence degree at most $d$), then exactly $d$ by the pole. For their degrees $a_i$ the series $\prod_i(1-t^{a_i})^{-1}$ has ratio of the next Laurent coefficient to the leading one in powers of $1-t$ equal to $\sum_i(a_i-1)/2$. Hence every $a_i=1$ and $|H|=1$ by the leading coefficient, proving the claim. The trivial case is already covered by the connected generators.
