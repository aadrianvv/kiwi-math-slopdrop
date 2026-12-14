# The labelled orbital spectrum through the ordered Bell rate

Research draft. Proposed proof, not externally verified.

## 1. Statement

Let $G$ be an oligomorphic permutation group on a countably infinite set $M$, and let $F_n(G)$ be its number of orbits on **ordered tuples of $n$ distinct points**. Write
$$
 \ell(G)=\liminf_{n\to\infty}\left(\frac{F_n(G)}{n!}\right)^{1/n}.
$$
For $m=1,2,\ldots,\infty$ put
$$
 W_m(z)=\sum_{j=1}^{m}\frac{z^j}{j!},\qquad
 W_m(\rho_m)=1,\quad \rho_m>0,\qquad \lambda_m=\rho_m^{-1}.
$$
Here $W_\infty(z)=e^z-1$ and $\log$ is natural.

**Theorem.** If $\ell(G)\le 1/\log 2$, then the liminf is a limit. Its possible values, all attained, are exactly
$$
 0,\quad \lambda_1=1,\quad \lambda_2=\frac{1+\sqrt3}{2},\quad
 \lambda_3,\quad\ldots,\quad \lambda_\infty=\frac1{\log 2}.
$$
The finite-indexed positive values are strictly increasing to the last one. There is a structural criterion and a formula for the index $m$, below.

This treats the low end of the **labelled**, factorial-normalized limit and spectrum questions in [Cameron, Oberwolfach Report 37/2007, p. 2231](https://publications.mfo.de/bitstream/handle/mfo/3023/OWR_2007_37.pdf?isAllowed=y&sequence=1#page=59). We do not settle existence of the limit in general. The gap from 0 to 1 and the characterization of zero are already in [Bodor–Braunfeld–Hanson, Theorem 3.21](https://arxiv.org/pdf/2509.12656#page=9), abbreviated BBH. Our focus is the spectrum from 1 onwards, including the ordered Bell endpoint, with no primitivity assumption. The proof uses no other proposed results from this project.

### The structural criterion

Pass to the closure of $G$ for the topology of pointwise convergence, which does not change tuple orbits; henceforth $G$ is closed.

1. Identify two points if they are equal or their transposition belongs to $G$. Call the equivalence classes **twin blocks**; write $D$ for the block set and $P$ for its induced permutation group.
2. On $D$ take all infinite subsets $U$ carrying a linear order such that, for some finite tuple $B$ from $D$, the pointwise stabilizer $P_B$ preserves $U$ and this order, and acts transitively on $U$. Call these **ordered patches**. Join points of $D$ in a common patch and take the connected components, including isolated singletons. Let $C$ be the component set, and $Q$ the closure of the induced permutation group on $C$.

Write $P[U]$ for the subgroup fixing $D\setminus U$ pointwise and call an action *highly homogeneous* if transitive on subsets of each given finite size. For an infinite oligomorphic set we refer to the structure naming all tuple orbits; for $Q$ this is $\omega$-categorical with automorphism group $Q$. Monadic stability means stability under arbitrary expansions by unary predicates.

**Structural form.** The inequality $\ell(G)\le 1/\log 2$ is equivalent to both of the following conditions:

* For each nonsingleton component $U$, the action of $P[U]$ on $U$ is highly homogeneous.
* $C$ is finite, or the orbit structure of $Q$ is monadically stable.

When there are no nonsingleton components the limit is 0. Otherwise it is $\lambda_m$, where $m$ is the largest twin-block size occurring in a nonsingleton component, with infinite size denoted by $\infty$. Each such component has a single block size by transitivity, and there are only finitely many sizes by oligomorphicity. No splitting of the whole group over $Q$ is asserted.

## 2. Inputs, rates and counts

We record the external growth inputs.

* For a primitive oligomorphic subgroup preserving a linear order, either the group is highly homogeneous or its number of orbits on $n$-element subsets is at least $2^n/p(n)$ for a polynomial $p$. Indeed pass to the closed group with the same tuple orbits and use [Simon, *On $\omega$-categorical structures with few finite substructures*, Theorem 1.3](https://arxiv.org/pdf/1810.06531#page=2): the strictly stable case is impossible since the invariant linear order is definable, and the five reducts there are highly homogeneous.
* If an infinite $\omega$-categorical structure has finite $\ell$ and is not monadically stable, there is a definable map (allowing parameters) **from a set of single real elements** onto an infinite linearly ordered set, possibly imaginary. In fact non-NIP is excluded by Macpherson's bound [BBH, Fact 3.17](https://arxiv.org/pdf/2509.12656#page=8), and stability without monadic stability by BBH Lemma 3.19, since both give $\ell=\infty$. In the remaining NIP unstable case use [Simon, Fact 2.6](https://arxiv.org/pdf/1810.06531#page=5), or [*Linear orders in NIP structures*, Theorem 5.13](https://arxiv.org/pdf/1807.07949v3#page=16) for one quasi-order and quotient by ties. We may name finite real representatives for parameters.
* In the monadically stable case $F_n/n!$ has $n$th root tending to zero, by BBH Theorem 3.21. In particular the exponential generating series is entire.

A subgroup $H$ of $G$ containing a pointwise stabilizer $G_A$ of $d$ distinct points is called open. It is oligomorphic, and
$$
 \ell(H)\le \ell(G).
 \tag{2}
$$
Indeed the number of ways in which the tuple entries can coincide with specified parameters is at most $(n+1)^d$; append the remaining entries to the list of parameters. By monotonicity of $F_j(G)$ in $j$ this gives $F_n(H)\le (n+1)^d F_{n+d}(G)$. Shift the liminf subsequence by $d$, noting the factorial ratio costs only a polynomial. These inequalities hold for any infinite induced action on an invariant part or quotient of $H$ as well, by taking tuple representatives. We use stabilizers of finitely many quotient points: fixing representatives suffices to fix them, so these are open.

We will use a counting observation. Suppose the weights $b_j$ on positive integer parts are nonnegative, $b_1>0$. The total product-weight $u_n$ of compositions of $n$, with $u_0=1$, has generating series
$$
 \sum_{n\ge0}u_nz^n=\frac1{1-\sum_{j\ge1}b_jz^j}.
 \tag{3}
$$
For finite support with largest index $s$ and positive root $\rho$ of $\sum b_j\rho^j=1$, one has $u_n^{1/n}\to1/\rho$: for $n\ge s$ the recurrence makes $u_n\rho^n$ a convex combination of its previous $s$ values, bounded above and away from zero. Thus whenever the weight sum at $z=\log 2$ is **strictly greater than 1**, a finite truncation already gives lower rate strictly above $1/\log 2$. For weight series $W_\infty$ the rate is $1/\log 2$ by truncating from below and testing the series at every real $0<z<\log 2$ from above. This also proves $\lambda_m\uparrow\lambda_\infty$; strict increase is immediate.

Assume now
$$
 \ell(G)\le 1/\log 2.
 \tag{4}
$$

## 3. Ordered charts

Use a chart consisting of an open subgroup $H\le G$, an invariant domain $X\subset M$, and an $H$-invariant equivalence relation on $X$ whose quotient $V$ is infinite, linearly ordered, and acted on transitively and order-preservingly by $H$. Call the equivalence classes fibres $X_v$ for $v\in V$; they have a common size $m$. We do not assume transitivity on $X$ itself.

**Lemma 1.** $H$ is transitive on the increasing tuples of $V$ of every fixed length.

**Proof.** First its action on $V$ is primitive. Otherwise consider an invariant nontrivial proper equivalence on $V$. All its classes are infinite, since an order-preserving transitive action on a finite class forces it to be a singleton. There are infinitely many classes: if finitely many, every class is cofinal, as one can move a finite set of representatives above any point by moving its minimum. Arbitrary binary words on two fixed classes could then be read off increasing tuples up to a finite permutation of the classes. Since all $n!$ reorderings have different relative orders, this contradicts (2)–(4).

With infinitely many infinite classes, realize every composition of $n$ into 1 and 2 by an increasing tuple, taking a fresh class for each part. Indeed to get a fresh pair above a bound with $a$ classes already used, move a finite set containing pairs in $a+1$ classes above the bound and use a fresh one. The compositions are recoverable from equality of classes. With the $n!$ orderings this gives normalized rate at least $(1+\sqrt5)/2>1/\log2$, by (3). This too is impossible.

For the resulting primitive action, use Simon's bound in §2. Each set orbit gives exactly $n!$ injective tuple orbits, since order is preserved. Thus the action is highly homogeneous, giving the assertion. $\square$

In particular the linear order is dense without endpoints: transitivity excludes endpoints and transitivity on increasing pairs excludes both adjacent and nonadjacent pairs occurring together.

**Lemma 2 (exterior test).** On adding one arbitrary parameter $y\in M\setminus X$, the stabilizer $H_y$ still acts transitively on $V$.

**Proof.** Otherwise take a proper nonempty $H_y$-orbit $S$ on $V$. For $Y=Hy$ the sets $S_{gy}=gS$ form an equivariant family of subsets of $V$, called columns. There must be infinitely many different columns: otherwise equal membership signatures partition $V$ into finitely many classes in a nontrivial invariant equivalence, impossible by the primitivity in Lemma 1.

Any $k$ distinct columns can be distinguished on a set of $k$ nodes. Start with no nodes and repeatedly split a nonsingleton family of still indistinguishable columns by adding one node; at most $k-1$ suffice. Pad to $k$ and take one real representative in $X$ per node. Let $r=\lfloor n/3\rfloor$ and $k=n-r$. In tuples of $k$ representatives and $r$ points of $Y$ the positions of the two sets and the order of the $k$ nodes are visible, as are the traces of the $r$ columns on the sorted nodes. Taking distinct columns among the $k$ distinguished ones gives
$$
 F_n(H)\ \ge\ \binom nk k!\,\frac{k!}{(k-r)!}
   =n!\binom{k}{r}.
$$
Since $\binom{k}{r}\ge \binom{2r}r\ge4^r/(2r+1)$, this forces $\ell(H)\ge4^{1/3}>1/\log2$, a contradiction. $\square$

By iterating, **any fixed finite list of exterior real parameters** can be added while retaining a chart, and hence also Lemma 1. No claim of transitivity of the pointwise stabilizer of an infinite exterior set is needed for this iteration.

**Lemma 3 (inside a fibre).** For each $v\in V$, the action of $H_v$ on $X_v$ is transitive on injective tuples of each length $j\le m$.

**Proof.** Suppose two orbits occur at size $j$. Transport these labels by $H$ to every fibre; this is well defined on the local tuple orbits. To form an injective $n$-tuple, take any composition $i_1+\cdots+i_k=n$ with $1\le i_a\le m$, choose $k$ increasing nodes, and allocate the $n$ positions to their fibres in
$$
 \frac{n!}{\prod_a i_a!}
$$
ways. In each part of size $j$ choose one of the two labels independently (read the local tuple in order of its original positions). All the data are recoverable under $H$. This lower bound uses independent **choices of points**, not independence of the group actions. Thus $F_n(H)/n!$ dominates the composition count with weight series $W_m(z)+z^j/j!$.

At $z=\log2$ the sum exceeds 1 even when $m$ is finite and $j=m$. Indeed
$$
 \sum_{i>m}\frac{z^i}{i!}
 \le \frac{z^m}{m!}\sum_{a\ge1}\left(\frac{z}{m+1}\right)^a
 < \frac{z^m}{m!}\le\frac{z^j}{j!}.
$$
For $m=\infty$ this is immediate. Apply (3) to contradict (4). $\square$

## 4. Full support and genuine twin blocks

**Lemma 4.** In a chart, every permutation acting as the identity outside $X$, inducing an order automorphism of $V$, and using arbitrary bijections between corresponding fibres, belongs to $H$.

**Proof.** Approximate the specified permutation on a finite set. First fix its exterior points, retaining the chart by Lemma 2. Match the selected fibres and their selected entries one fibre at a time. Suppose some have been matched. The next current node and its required image lie in the same open interval between previously matched nodes, allowing end intervals or the whole order. The subgroup fixing the previously matched nodes, as nodes, is open and transitive on that interval by Lemma 1 (applied after the exterior points were fixed).

Over this interval we have a new chart by restricting to its fibres. Add all previously matched **real points** individually as parameters: they are exterior to this new chart. By Lemma 2 the subgroup remains transitive on the interval. Move the current node to its target, then adjust the tuple inside that fibre by Lemma 3 for the new subgroup. This does not undo previous matches. Unmatched nodes may have moved, but their order relative to all matched nodes is still correct.

Thus every finite restriction is attained. The open subgroup $H$ is also closed in the closed group $G$, proving the claim. $\square$

The transposition relation in §1 is indeed an equivalence, by conjugating transpositions, and is invariant. Moreover $G$ contains the full product of the symmetric groups on its twin blocks, by finite approximation.

**Lemma 5.** Each fibre of a chart is a whole twin block.

**Proof.** Points in a fibre are twins by Lemma 4. Fix a finite set $A$ with $G_A\le H$. The set $A$ may intersect $X$, since $G_A$ may be smaller than $H$. Only finitely many fibres can meet $A$.

If a twin block meets two different fibres, take its intersection with $X$. Since each fibre is contained in a twin block, equality of their twin blocks induces an invariant equivalence on $V$. By primitivity it would be universal. But a transposition between two fibres disjoint from $A$ would then lie in $G_A$ and violate the order or the fibre partition. Hence distinct fibres have distinct twin blocks.

An outside twin of a point in a fibre disjoint from $A$ must belong to $A$, or its transposition would violate invariance of $X$ under $G_A$. If one fibre has any outside twin then every fibre has one by transitivity of $H$ on $V$, and these outside twins must be distinct by the preceding paragraph. This is impossible for infinitely many fibres disjoint from $A$. $\square$

## 5. Passing to the patch components

The induced group $P$ on $D$ is closed. Indeed a permutation in its closure preserves block sizes; choose a bijective lift. To approximate the lift on a finite set, first realize the required node images and then correct the finitely many prescribed point images inside their blocks, using the full symmetric kernel. Thus the lift lies in $G$. By the same argument, $P_B$ lifts while fixing any chosen finite list of points in the blocks of $B$.

Every ordered patch $U\subset D$ lifts to a chart for the inverse image of $P_B$, which is open by choosing representatives for $B$. By Lemma 4, $P[U]$ contains all order automorphisms on this dense order without endpoints, and hence is highly homogeneous there. In fact $B$ is disjoint from $U$ by transitivity of $P_B$ on $U$.

Two patches cannot have a nonempty finite intersection $T$. Indeed for patches $U,V$ choose $g\in P[U]$, $h\in P[V]$ moving $T$ off itself and off the finite parameter set $B$ of $U$, by high homogeneity. Then $ghg^{-1}h^{-1}$ acts as the three-cycles $(t,gt,ht)$ for $t\in T$ and is otherwise the identity: the two supports overlap only at $T$, with the moved copies in their respective differences. The commutator fixes $B$ but sends $gt\in U$ to $ht\notin U$, impossible.

The union of two sets supporting highly homogeneous actions and meeting in an infinite set also supports a highly homogeneous action. Move the portion of a finite subset in the first set into the intersection using the first support, then move the resulting subset inside the second set. This lets one carry any two equicardinal finite subsets of the union to one another. Along any finite connected family of patches one can iterate, since each new intersection along the chain is infinite. Any two finite subsets of a nonsingleton component are covered by such a finite family. Hence each component supports a highly homogeneous action, proving the first structural condition. In particular the bound on a component comes from a group **fixing the other components pointwise**, not merely from the projection of its setwise stabilizer.

## 6. The final quotient

We show that if $C$ is infinite then its orbit structure for $Q$ is monadically stable. Its labelled liminf is at most that of $G$ by lifting representatives twice; taking closure changes no finite tuple orbit. If it were not monadically stable, §2 supplies a map from a parameter-definable subset of $C$ onto an infinite linear order.

Take representatives $B$ in $D$ of its finitely many parameter components. Pull back the domain and the ordered equivalence given by the map to $D$. The pullback is invariant under $P_B$, which has finitely many orbits on $D$. Thus some orbit $U$ in this domain has infinite ordered image. Pull $U$ back to $M$ under the twin quotient and act by the inverse image of $P_B$: this is a chart with nodes given by that ordered image. By Lemma 5 its fibres are single twin blocks. Hence the map on $U$ is injective, so $U$ itself is an ordered patch. This would put all of $U$ in one component, contradicting its infinite image under a map factoring through $C$. This proves the second condition.

## 7. Converse and exact rates

Now assume the two structural conditions, without (4). Put
$$
 B_Q(w)=\sum_{k\ge0}F_k(Q)\frac{w^k}{k!},
$$
with $F_0=1$ and entries beyond the degree set to zero for finite actions. This function is entire by §2 or finiteness.

If all components are singletons, then $Q=P$. An injective tuple is determined up to $G$ by its partition of positions into twin blocks, and the $P$-orbit of the distinct blocks. This gives the coefficientwise upper bound
$$
 \sum_{n\ge0}F_n(G)\frac{z^n}{n!}\ \preceq\ B_Q(e^z-1).
$$
The bound is entire and the limit is zero.

Otherwise let $m$ be the largest active twin-block size as in §1, and write
$$
 U_m(z)=\sum_{k\ge1}W_m(z)^k=\frac{W_m(z)}{1-W_m(z)}.
$$
Within a nonsingleton component, $j$ positions using $k$ distinct twin blocks are specified by partitioning them into $k$ nonempty sets of size at most $m$ and choosing an orbit of the corresponding list of distinct blocks under the supported group. There are at most $k!$ such orbits by high homogeneity. Thus $j![z^j]U_m(z)$ bounds the number of internal choices: the factor $k!$ is absorbed by ordering the parts. A singleton component, even if its twin block is larger than $m$, contributes at most one choice, also within this bound.

For $k$ components occupied by a tuple, order them by first position, match their $Q$-orbit first, then use the internal supported actions independently; the resulting block-level maps lift, with arbitrary adjustments on twin blocks. This proves
$$
 \sum_{n\ge0}F_n(G)\frac{z^n}{n!}\ \preceq\ B_Q(U_m(z)).
$$
Indeed the factor $1/k!$ for partition into components compensates for the $k!$ orderings in a product of series; for any given unordered partition the first-position ordering is fixed. Testing at real $0<z<\rho_m$ gives the upper rate $\lambda_m$.

For the lower bound some ordered patch lies in a component of size parameter $m$. In its lifted chart the order of the occupied nodes and allocation of their entries give at least
$$
 n![z^n]U_m(z)
$$
orbits under the associated open subgroup, by the count in Lemma 3 with just one choice per part. This gives lower rate $\lambda_m$ for $G$ by (2) and (3). The limit follows.

Finally, the full symmetric group realizes zero. For each $m$ take a rational dense linear order of blocks of size $m$, allowing all order automorphisms on the block set and arbitrary permutations inside corresponding blocks. Its exponential generating series is exactly $1/(1-W_m(z))$, by ordered partition of the tuple positions. The infinite-block-size option gives the ordered Bell numbers. This proves attainability and the theorem.
