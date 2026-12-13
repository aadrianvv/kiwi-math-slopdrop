# Coincidence of independence polynomials and face vectors

*Research draft, 13 December 2026. For independent review.*

**Theorem.** Under deterministic polynomial-time many-one reductions, each of the following problems is $\mathsf C_{=}\mathsf P$-complete.

1. Do two bipartite graphs have the same independence polynomial?
2. Do two facet-listed pure simplicial complexes of codimension two have the same entire $f$-vector? This holds even when the omitted pairs of each complex form a bipartite graph.

The graphs in the first problem may have equal corresponding part sizes. The same construction proves completeness for comparing the values of the two independence polynomials at any fixed positive rational argument.

The distinction between two-instance comparison and checking a supplied target is important. The [companion note](PROOF.md) handles verification of a supplied **total** face count, the decision question in Kaibel and Pfetsch [1]. The theorem here concerns equality of **all** entries for a pair of inputs, not verification of a supplied vector. Scharpfenecker and Torán [2, Theorem 7 and Corollary 3] established many-one completeness for 2-CNF total-count coincidence using interpolation and addition. Chan and Pak [3, Theorem 1.4(2)] give a non-PH result, subject to noncollapse, for total independent-set coincidence on planar bipartite graphs. We do not preserve planarity. Here one pair of unweighted bipartite graphs must encode the entire desired identity in the indeterminate, with no numerical evaluation.

## 1. Symbolic interpolation

Write $p_G(x)=\sum_{S\text{ independent}}x^{|S|}$. Fix an input to an arbitrary language in $\mathsf C_{=}\mathsf P$, so that membership means $f=g$ for two counts of polynomial-length Boolean witnesses satisfying polynomial-time predicates.

For either predicate, construct a polynomial-size Boolean circuit of bounded fan-in, with the input hardwired. Form a graph $G$ with a clique for each gate, each witness bit (including unused bits), and one output test. The vertices in a clique are locally valid assignments to the wires appearing in its constraint; the output test forces the output to be one. Between different cliques join assignments inconsistent on any common wire. If $b$ is the number of cliques, an independent set of size $b$ chooses one assignment per clique and therefore corresponds bijectively to an accepting witness, since the wire assignment extending an input to a circuit is unique. Thus $f=[z^b]p_G(z)$ for the first predicate, and likewise for $g$.

Let $n=|V(G)|$. Replacing each vertex by a clique of size $j$ and each edge by the complete join of its endpoint cliques gives a graph $G_j$ with $p_{G_j}(x)=p_G(jx)$. Interpolating $p_G(y/x)$ in $y$ at $j=1,\ldots,n+1$ gives rational numbers $\alpha_j$ such that

$$
x^{-b} f=\sum_{j=1}^{n+1}\alpha_j p_{G_j}(1/x).
$$

If $b>n$ use the zero expression. This step takes place over $\mathbb Q(x)$.

Next, for any graph $H$ on $N$ vertices with $m$ edges form a bipartite graph $B_i$ with the vertices of $H$ on the left and $i$ copies of each edge on the right, each copy adjacent to the edge's endpoints. For $i=0,\ldots,m$ we have

$$
p_{B_i}(x)=Q((1+x)^i),\qquad
Q(y)=\sum_{T\subseteq V(H)} x^{N-|T|}y^{|E(H[T])|}.
$$

Indeed $T$ records the unchosen left vertices. The selectable right vertices are exactly the copies of edges induced by $T$. Interpolation in $y$ at these distinct points of $\mathbb Q(x)$ recovers

$$
Q(0)=x^N p_H(1/x).
$$

Applying this with $H=G_j$ and clearing all denominators for both predicates gives an identity

$$
\Lambda(x)(f-g)=\sum_i C_i(x)p_{B_i}(x),\qquad
0\ne\Lambda,C_i\in\mathbb Z[x], \tag{1}
$$

where zero terms are omitted. We may choose $\Lambda$ nonvanishing at every positive real argument: apart from nonzero constants and powers of $x$, the required denominator factors are differences $(1+x)^a-(1+x)^b$ with $a\ne b$.

The entire list is computable without any counting oracle. There are polynomially many interpolation points; each graph has polynomial size; each Lagrange numerator or denominator is a product of polynomially many polynomials of polynomial degree and polynomial coefficient bit length. Clearing all denominators by their product is still polynomial in degree and bit length, since the sum of absolute coefficients is submultiplicative. Finally expand each $C_i(x)$ in the basis $(1+x)^j$ by substituting $x=t-1$ and taking coefficients of $t^j$. This also increases bit lengths only polynomially.

## 2. A two-terminal binary multiplier

A positive power $(1+x)^j$ is realized by adding $j$ isolated vertices. Integers of large binary magnitude require a different device, since isolated vertices do not multiply a polynomial by two.

For a graph $T$ with distinguished vertices $u,v$, let $M_T$ be the two-by-two matrix in which entry $(a,b)$ counts independent sets by size, with the two terminal membership bits exactly $a,b\in\{0,1\}$. Include the terminals in the size statistic. Use these two bipartite graphs:

* In $A$ the terminals have one common neighbor and one private leaf each.
* In $B$ both terminals are joined to both $c,d$, and an extra leaf is attached to $c$.

Both graphs have five vertices. Directly conditioning on the terminal choices gives

$$
M_A=\begin{pmatrix}(1+x)^3&x(1+x)\\x(1+x)&x^2\end{pmatrix},
\qquad
M_B=\begin{pmatrix}(1+2x)(1+x)&x(1+x)\\x(1+x)&x^2(1+x)\end{pmatrix}.
$$

Consequently, for $q(x)=x^3(1+x)^2$,

$$
\det M_A=q(x),\qquad \det M_B=2q(x).
$$

Take $L\ge1$ disjoint gadgets, exactly $b$ of type $B$, and join the second terminal of each gadget to the first terminal of the next by a single edge. The resulting chain $T$ is bipartite: alternate the side containing each gadget's terminals. Its signature for the two outer terminals $u,v$ is

$$
M_T=M_1 K M_2 K\cdots K M_L,\qquad K=\begin{pmatrix}1&1\\1&0\end{pmatrix},
$$

by summing over the compatible choices at each joining edge. Thus

$$
\det M_T=(-1)^{L-1}2^b q(x)^L.
$$

On the other hand, expanding the two-by-two determinant yields

$$
\det M_T=p_T p_{T-\{u,v\}}-p_{T-u}p_{T-v}.
$$

Since disjoint union multiplies independence polynomials, this is a difference of two bipartite graph polynomials, on $T\sqcup(T-\{u,v\})$ and $(T-u)\sqcup(T-v)$. Their corresponding part sizes match: on either side of the identity take two copies of $T$ and remove one copy of each terminal.

Choose a common $L\ge1$ at least as large as every binary bit index in the integer coefficients from Section 1. For each nonzero bit $2^b$ in the absolute value of the coefficient of $(1+x)^j p_{B_i}$, make one such pair, disjointly adding $B_i$ and $j$ isolated vertices to both members. Swap members if necessary to supply the desired sign. The sum of the resulting pairwise differences is precisely $q(x)^L\Lambda(x)(f-g)$.

## 3. Adding polynomial differences

For a list of disjoint bipartite blocks $G_i=(L_i,R_i)$, keep their internal edges and add every edge between $L_i$ and $R_j$ for $i\ne j$. In the resulting bipartite graph $J$, every independent set meeting both sides belongs to a single block. Writing $s(l,r)=(1+x)^l+(1+x)^r-1$ for the contribution confined to one side or the other gives

$$
p_J=s\left(\sum_i|L_i|,\sum_i|R_i|\right)+
\sum_i\left(p_{G_i}-s(|L_i|,|R_i|)\right).
$$

Apply this operation separately to the two lists of matched blocks. All corrections cancel because corresponding part sizes agree. We have constructed in polynomial time a pair $J^+,J^-$ with equal corresponding part sizes and

$$
p_{J^+}(x)-p_{J^-}(x)=q(x)^L\Lambda(x)(f-g). \tag{2}
$$

An empty list yields the empty graph on each side. The number of blocks and the chain length are polynomial because the number of coefficient bits is polynomial. Since the multiplier in (2) is nonzero and does not vanish at positive real arguments, this proves both the polynomial and fixed-positive-rational hardness claims.

## 4. Face vectors and membership

Add two disjoint isolated edges to each output graph. The common multiplier $(1+2x)^2$ preserves polynomial equality. For either resulting graph $H$ with $N$ vertices use the facets

$$
V(H)\setminus\{u,v\}\qquad(uv\in E(H)).
$$

All facets have size $N-2$, and the two disjoint edges ensure every vertex occurs in a facet. Nonfaces are precisely vertex covers, whose complements are independent. Hence the face enumerator, including the empty face, is

$$
\sum_{F\in\Delta_H} x^{|F|}=(1+x)^N-x^N p_H(1/x).
$$

Since the two vertex counts coincide, equality of $f$-vectors is equivalent to equality of the independence polynomials.

For membership in $\mathsf C_{=}\mathsf P$, let $n$ bound both vertex counts and put $D=2^{n+1}$. Each coefficient is at most $2^n$, so polynomial equality is equivalent to equality at $D$. This evaluation is a witness count: guess the subset, test it, and allow $(n+1)$ free bits per selected vertex, fixing unused bits to zero. The same argument applies to faces, which can be tested by scanning the facet list. At a fixed positive rational $a/b$ the integer $b^n p_G(a/b)$ is likewise a witness count, assigning $a$ choices per selected position and $b$ per unselected position, with padded positions forced unselected. $\square$

## References

1. V. Kaibel and M. E. Pfetsch, [*Some Algorithmic Problems in Polytope Theory*, Problem 32](https://arxiv.org/pdf/math/0202204#page=19), 2002; [online catalogue, Problem 33](https://www2.mathematik.tu-darmstadt.de/~pfetsch/apropo/f_vector_of_simplicial_complexes.html).
2. P. Scharpfenecker and J. Torán, [*Solution-Graphs of Boolean Formulas and Isomorphism*](https://doi.org/10.3233/SAT190113), Journal on Satisfiability, Boolean Modeling, and Computation **10** (2019), 37–58.
3. S. H. Chan and I. Pak, [*Computational complexity of counting coincidences*](https://doi.org/10.1016/j.tcs.2024.114776), Theoretical Computer Science **1015** (2024), 114776. [Preprint](https://arxiv.org/abs/2308.10214).
