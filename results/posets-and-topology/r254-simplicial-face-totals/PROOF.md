# One-rank verification of simplicial face vectors and bipartite independence polynomials

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r254.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

The independence polynomial of a graph counts independent vertex subsets by size, including the empty set. For an abstract simplicial complex with $N$ vertices, we index its face counts by cardinality, so the coefficient at $j$ is the usual $f_{j-1}$. Pure codimension two means every facet has size $N-2$. Dimension is not fixed. All input lists are explicit and the entries of a proposed coefficient list are encoded in binary.

**Theorem.** Under deterministic polynomial-time many-one reductions, each problem below is $\mathsf C_{=}\mathsf P$-complete.

1. Given a bipartite graph and a proposed independence polynomial with binary-encoded integer coefficients, is the polynomial correct?
2. Given the facet list of a pure simplicial complex of codimension two and a proposed $f$-vector with binary-encoded entries, is the vector correct? This holds even when the omitted pairs of its facets form a bipartite graph.

Hardness holds even if the target is guaranteed realizable by another instance with the same number of vertices, and all coefficients outside one specified rank are guaranteed correct. The coefficient at that rank may or may not agree. The reduction can supply that other instance as well. Membership is for the unrestricted verification problems; no promise recognition is needed. In particular it proves the same completeness for two-instance equality, for verifying the **total** face count, and for verification and coincidence of the numbers of independent sets of bipartite graphs.

Kaibel and Pfetsch [1, Problem 32] ask whether verifying the total number of faces of a complex specified by its facets is in NP. Their hardness result for computing a rank does not itself settle this verification question. The theorem implies that membership in NP would force $\mathsf{NP}=\mathsf{coNP}$, since $\mathsf{coNP}\subseteq\mathsf C_{=}\mathsf P$. It is a classification, not an unconditional separation. Scharpfenecker and Torán [2, Theorem 7 and Corollary 3] established many-one completeness for 2-CNF total-count coincidence. Chan and Pak [3, Theorem 1.4(2)] give a non-PH result, subject to noncollapse, for total independent-set coincidence on **planar** bipartite graphs; see also their discussion of reduction strength in §6.18. We do not preserve planarity.

A weaker conditional obstruction for total verification already follows from [3]. Given a bipartite graph $H$, adjoin two disjoint isolated edges. On the resulting $N$ vertices take the edge complements as facets. As in §5 below, the number of faces is $2^N-9p_H(1)$ including the empty face. If total verification were in NP, one could guess a common independent-set count for two planar bipartite graphs and verify the two transformed totals in NP. By [3] this would collapse the polynomial hierarchy. The stronger result here is the exact many-one classification with a constructible target and only one possible discrepancy rank.

We prove a stronger encoding statement. For any difference $f-g$ of polynomial-time witness counts, one can construct a bipartite graph $G$, an explicitly computable reference polynomial $K$, and positive integers $C,k$ such that

$$
p_G(x):=\sum_{S\text{ independent}}x^{|S|}
=K(x)+C(f-g)x^k. \qquad (1)
$$

The reference polynomial is itself the independence polynomial of a second bipartite graph with the same part sizes. The proof uses a cycle of transitions. One distinguished transition removes all unwanted dependence on the constraints except for a single one-dimensional component of the transfer matrices.

## 1. Expressing a witness gap by linear forms

We first produce $m$ linear forms $\ell_j$ in $n$ variables $y_i$, all coefficients in $\{-1,0,1\}$, and a computable positive integer $D$ such that

$$
\sum_{y\in\{-1,1\}^n}\prod_{j=1}^m\ell_j(y)=D(f-g). \qquad (2)
$$

Two copies of the form $y_i$ occur for each $i$. Thus the product vanishes on a vector in $\{-1,0,1\}^n$ if any coordinate is zero.

Take witnesses of a common length by requiring any extra padding bits to be zero. Construct a bounded fan-in Boolean circuit on a selector bit $s$ and the witness bits, computing the first predicate if $s=0$ and the second if $s=1$. Require its output to equal one. Encode the circuit by integer linear equations on Boolean variables. For each gate introduce one auxiliary bit for each allowed local assignment to its input and output wires. Require the sum of these auxiliary bits to equal one, and for each wire in the gate require the sum over local assignments assigning it one to equal that wire's bit. Hardwired constants and the output test are unary equations. Within a gate use the set of distinct wires; any repeated inputs are read from their single bit. Each accepting input has a unique extension, and the sum of $(-1)^s$ over solutions is $f-g$.

Represent each Boolean bit $b_i$ by $(1-y_0y_i)/2$, with one common reference sign $y_0$. Multiplying an equation $\sum_i c_i b_i=d$ by $2y_0$ gives the equivalent homogeneous equation

$$
H(y)=\left(\sum_i c_i-2d\right)y_0-\sum_i c_i y_i=0.
$$

Here each $c_i$ is $0,1$ or $-1$ and the equation has bounded size. Choose a positive integer $B$ at least the sum of the absolute coefficients of every $H$. For each equation include the linear factors

$$
\prod_{a=1}^B (a y_0+H)(a y_0-H).
$$

For signs $y_i$, this product is $(B!)^2$ if $H=0$ and zero otherwise, since any nonzero value of $H$ has absolute value between one and $B$.

Only the coefficient of $y_0$ can have magnitude greater than one. Replace each multiple by a sum of distinct copies with the appropriate sign, sharing a pool of $2B$ new signs $z$ across forms. The coefficient being split has magnitude at most $2B$, and no copy is used more than once in any single form. Include $(y_0+z)^2$ for every new sign to force it to equal $y_0$, contributing a factor of four when it does. Include also the two individual factors $y_0,y_s$, whose product is $(-1)^s$, and two copies of every individual coordinate as promised. Every coefficient is now in $\{-1,0,1\}$. Each Boolean solution has two sign representations, so with $h$ equations we may take $D=2\cdot4^{2B}(B!)^{2h}$. This proves (2). All sizes and bit lengths are polynomial.

## 2. A bipartite graph for a product of linear forms

Reindex the $n$ sign coordinates by $\mathbb Z/n\mathbb Z$ and write $\ell_j(y)=\sum_i\epsilon_{ji}y_i$. Put $q=4n$ and use the state alphabet

$$
\Omega=(\mathbb Z/n\mathbb Z)\times\{0,1\}\times\{0,1\}.
$$

The left side of the graph consists of two literal vertices $(i,0),(i,1)$ for each coordinate, and $m+1$ disjoint state blocks in cyclic order, each containing one vertex for each symbol of $\Omega$. There are $m$ controlled steps $j=1,\ldots,m$ from block $j$ to block $j+1$, and a final reset step from block $m+1$ to block $1$.

All remaining vertices lie on the right, one per transition defined below. A transition from a source symbol to a target symbol is adjacent to every vertex in the corresponding two state blocks **except** those two symbols. A controlled transition labeled $(i,a)$ is additionally adjacent to the literal vertex $(i,1-a)$. There are no further edges.

At controlled step $j$ include, for every $i$ and $a\in\{0,1\}$, the following transitions out of every $(c,d,e)\in\Omega$:

* The target color is $c+i$ modulo $n$.
* If $\epsilon_{ji}\ne0$, its second bit is $d'=d\oplus a\oplus[\epsilon_{ji}=-1]$ and its third bit $e'$ is arbitrary.
* If $\epsilon_{ji}=0$, its third bit is $e'=e\oplus a$ and its second bit $d'$ is arbitrary.

Here $\oplus$ is addition modulo two. For a given ordered pair of symbols there is exactly one controlled transition at that step: the color difference determines $i$ and the applicable bit condition determines $a$. In particular two distinct labels can never give the same ordered pair. For a fixed label there are two targets per source and two sources per target.

At the reset step include one transition per ordered pair with $d'=d$, with no literal condition. Each row and column has $2n$ such transitions. The graph has $2n+q(m+1)$ left vertices and $4nqm+2nq$ right vertices. These counts do not depend on the coefficients.

## 3. Separating the reference polynomial

Fix the selected literal vertices, say $r$ in number. A label $(i,a)$ is available if $(i,1-a)$ is absent. There are $z=2n-r$ available labels, and set

$$
y_i=\mathbf 1_{(i,0)\text{ selected}}-\mathbf 1_{(i,1)\text{ selected}}.
$$

This is also the difference of the availability indicators for labels $(i,0)$ and $(i,1)$.

For each step let $M$ be the zero-one matrix of transitions remaining after the literal test, indexed by source and target symbols. At a controlled step its row and column sums are $2z$; at the reset both sums are $2n$, so for purposes of row sums the reset uses $z=n$.

Put $t=1+x$. For subsets $S,T$ of the source and target state blocks, respectively, let $a(S,T)$ be the number of remaining transitions whose source and target singletons contain $S,T$, respectively. The step's transfer matrix is

$$
W(S,T)=x^{|T|}t^{a(S,T)}.
$$

Indeed, those $a(S,T)$ right vertices can be selected independently. Summing over the cyclic choices of state subsets counts each selected state once, giving the conditional generating polynomial $\mathrm{tr}(W_1\cdots W_m W_*)$, before multiplication by $x^r$ for the literals. Here $*$ denotes the reset.

Although indexed by subsets, these matrices have a short common decomposition. Every row for $|S|\ge2$ is the same, since $a(S,T)=0$. Thus the image lies in the space of functions constant on subsets of cardinality at least two; the quotient contributes zero trace. This image-containing space is a direct sum of:

* functions constant within each of the three classes empty, singleton, and larger;
* functions supported on singletons with sum zero there.

Both summands are invariant. For the first, the matrix in the order just given, with $R=t^q-1-qx$, is

$$
B_z=\begin{pmatrix}
t^{2qz}&qx\,t^{2z}&R\\
t^{2z}&x(q+2zx)&R\\
1&qx&R
\end{pmatrix}. \qquad (3)
$$

Indeed there are $2qz$ transitions in all, $2z$ when one endpoint is fixed and the other unrestricted, and either zero or one for a prescribed pair. For the second summand the singleton-to-singleton block is $x(J+xM)$, where $J$ is the all-ones matrix. On zero-sum functions this reduces to $x^2M$. Constant row and column sums give the stated invariance, including zero output on the nonsingleton rows.

The three-class contribution summed over literal choices is therefore the explicit polynomial

$$
K(x)=\sum_{r=0}^{2n}\binom{2n}r x^r
\mathrm{tr}\left(B_{2n-r}^m B_n\right). \qquad (4)
$$

It is computable in polynomial time by ordinary univariate polynomial and three-by-three matrix arithmetic. All exponents, the number of products and the logarithms of the coefficient sums are polynomially bounded: each factor in (3) has nonnegative coefficients and coefficient sum at most exponential in a polynomial in $n$, and a product has polynomially many factors.

## 4. The only other contribution

Let $v(c,d,e)=(-1)^d$. On zero-sum functions on $\Omega$, the reset matrix $M_*$ has image the line spanned by $v$: it sums over all target symbols with the prescribed bit $d$, and the two such sums are negatives of one another. We have $M_*v=2n\,v$.

At controlled step $j$, the two targets for an available label $(i,a)$ contribute $2\epsilon_{ji}(-1)^a v(c,d,e)$ to $(M_jv)(c,d,e)$, including zero when $d'$ is arbitrary. Hence

$$
M_j v=2\ell_j(y)v.
$$

The product on the zero-sum summand has image in this line, so its trace equals its action there. Including the $x^2$ factors, it is

$$
2n\,2^m x^{2(m+1)}\prod_{j=1}^m\ell_j(y).
$$

If any literal pair has neither or both vertices selected, the corresponding $y_i$ is zero and this term vanishes by the repeated individual factors. Otherwise $r=n$ and the literal selections correspond bijectively to sign vectors. Summing and applying (2) proves (1), with

$$
k=n+2(m+1),\qquad C=2n\,2^mD.
$$

Moreover replacing any one controlled form by the identically zero form leaves (3) and (4) unchanged while killing the other trace. This gives the promised reference graph.

## 5. Facets, comparisons and membership

For each edge $uv$ of $G$ on $N$ vertices use the facet $V(G)\setminus\{u,v\}$. The facets have equal size $N-2$, and the graph contains two disjoint edges, so every vertex belongs to a facet. Indeed two distinct right vertices of a single step each have at least $q-1\ge3$ neighbors in its source block, hence can be matched to distinct vertices there. A subset is a nonface exactly when it is a vertex cover, equivalently when its complement is independent. The resulting face enumerator satisfies

$$
H_\Delta(x)=\sum_{F\in\Delta}x^{|F|}
=(1+x)^N-x^N p_G(1/x).
$$

The proposed target is computed by the same coefficient transform applied to $K$. Its difference from the actual enumerator is confined to cardinality $N-k$, with discrepancy $-C(f-g)$ for actual minus target. Both $k$ and $N-k$ are positive, and $k\ge2$, by the vertex counts in §2. Thus this rank is present in the proposed vector. This gives hardness for the supplied $f$-vector. Evaluating at one gives hardness for the supplied total; including or omitting the empty face makes no difference. Since the reference instances are also constructible, the corresponding pairwise equality problems inherit the reductions.

For membership in $\mathsf C_{=}\mathsf P$, reject malformed target vectors and coefficients outside the trivial bounds $[0,2^N]$. Evaluating at $2^{N+1}$ encodes the whole polynomial without carries. This value is a witness count: guess the subset, test independence or containment in a listed facet, and allow $N+1$ free bits per selected vertex, fixing unused bits to zero. A supplied integer of polynomial bit length is a witness count by guessing integers below it. Total counts use the same test without extra bits. Pairwise comparison can use the larger vertex count for the base. This proves membership and completes the theorem. $\square$

The same argument gives completeness for verifying or comparing independence-polynomial values at **any fixed positive rational** $a/b$: (1) has a nonzero monomial discrepancy whenever $f\ne g$, and $b^N p_G(a/b)$ is a witness count by allowing $a$ choices per selected position and $b$ per unselected one, padding shorter inputs with forced unselected positions. When verifying a supplied rational value, clear its positive denominator as well by multiplying the first witness count by that known integer.

## 6. The two sides separately and order ideals

The encoding actually isolates a single **bidegree**. Give a selected left vertex weight $u$ and a selected right vertex weight $v$. In Section 3 take $t=1+v$, use $u^{|T|}$ and $u^r$ for state and literal weights, and use $R=(1+u)^q-1-qu$. The singleton block becomes $u(J+vM)$, acting on zero-sum functions as $uvM$. In (3), replace $qx$ by $qu$ in the first and last rows and the middle entry by $u(q+2zv)$. Thus the difference from the reference graph is

$$
p_G(u,v)-p_{\mathrm{ref}}(u,v)=C(f-g)u^{n+m+1}v^{m+1}.
$$

Now let $L,R'$ be the two parts of the graph and form the height-two poset whose strict comparisons are the edges oriented from $L$ to $R'$. Its antichain polynomial is $p_G(x)$. An order ideal $I$ instead corresponds bijectively to the independent set $(L\setminus I)\cup(R'\cap I)$. Its cardinality generating polynomial is therefore $x^{|L|}p_G(1/x,x)$, with discrepancy $C(f-g)x^{|L|-n}$. The rank vector of order ideals of a height-two poset consequently has the same one-undecided-rank hardness. Membership follows by the same subset test as before.

## Finite check

The accompanying [checker](checks/verify.py) checks the graph identity on 17 small systems of linear forms. It constructs the actual graph and independently enumerates subsets of the left side, merging partial choices with identical forbidden neighborhoods among still-relevant right vertices and identical counts of forgotten forbidden vertices. Each left subset with $a$ available right vertices contributes $(1+x)^a$ times its left weight. The resulting polynomial is compared at base $2^{N+1}$, which distinguishes all coefficients. The 332-vertex cases give discrepancies $256x^{12}$, $-256x^{12}$ and zero; the 476-vertex case gives $2048x^{16}$. These finite tests check the transfer construction, not the general complexity reduction, which is proved above. See [replay instructions and output](checks/REPLAY.md).

## References

1. V. Kaibel and M. E. Pfetsch, [*Some Algorithmic Problems in Polytope Theory*, Problem 32](https://arxiv.org/pdf/math/0202204#page=19), 2002; [online catalogue, Problem 33](https://www2.mathematik.tu-darmstadt.de/~pfetsch/apropo/f_vector_of_simplicial_complexes.html).
2. P. Scharpfenecker and J. Torán, [*Solution-Graphs of Boolean Formulas and Isomorphism*](https://doi.org/10.3233/SAT190113), Journal on Satisfiability, Boolean Modeling, and Computation **10** (2019), 37–58.
3. S. H. Chan and I. Pak, [*Computational complexity of counting coincidences*](https://doi.org/10.1016/j.tcs.2024.114776), Theoretical Computer Science **1015** (2024), 114776. [Preprint](https://arxiv.org/abs/2308.10214).
