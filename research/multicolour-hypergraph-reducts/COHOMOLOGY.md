# Local switching tests and first cohomology for all multicoloured random graph reducts

Research draft. Proposed proof, pending independent review.

## 1. The question and the answer

Near the end of §6 of [Cameron–Tarzi, *Switching with more than two colours*](https://doi.org/10.1016/S0195-6698(03)00097-0), *European Journal of Combinatorics* 25 (2004), 169–177, the authors ask for analogues for other reducts of their finite random graph theorem, Theorem 6.1(b), and for cohomological interpretations. In their example, red edges stay red and blue and green may be interchanged by vertex switches. The local test checks the red graph and parity on blue-green triangles. It suffices for almost all finite inputs against **every** other colouring, even though sparse blue-green cycles show it need not suffice on all inputs.

We give explicit bounded local identities, a first cohomology group measuring the obstruction, and the corresponding almost-all assertion for **every** reduct of the generic complete graph with finitely many named edge colours. The comparison is on the same labelled vertex set (equivalently pull one graph back by the proposed vertex bijection). All conclusions concern the given reduct's orbit relations; no isomorphism of unrelated finite structures is being assumed.

### Switching data

Use the classification by Bennett, *The reducts of some infinite homogeneous graphs and tournaments*, Rutgers PhD thesis, as recalled by Cameron and Tarzi, §§5–6. Equivalently one can use the $r=2$ case of the [gauge description](PROOF.md): the commutator of two vertex switches on different vertices acts on one edge only, hence is trivial after quotienting interchangeable colours. We describe the data explicitly.

Project the original palette to a partition into blocks, viewed as reduced colours forming a set $D$. Use an abelian group $B\le\operatorname{Sym}(D)$ for vertex switches and a group $A\le\operatorname{Sym}(D)$ of global permutations normalizing $B$. Two reduced diagrams $X,Y$ on the set $V$ are equivalent under these operations if
$$
Y_{uv}=a\big((b_u+b_v)X_{uv}\big)
\qquad (u\ne v) \tag{1}
$$
for some $a\in A$ and $b_v\in B$. Here $B$ is written additively and juxtaposition denotes its action. This is exactly the finite-word action: collect global permutations on the left, then combine the switches at each vertex. On a countably infinite $V$ use simultaneous choices, or equivalently the closure on finite restrictions by compactness. We use only the indicated data, not their uniqueness.

Let $s$ be the number of $B$-orbits on $D$, and put
$$
k=\max(4,2+s,1+2s).
$$

**Theorem.** For every such choice of data, there is a local equivalence test using only edges, quadrangles, collections of two-edge paths and collections of triangles on at most $k$ vertices for any one fixed global permutation. Trying the finitely many global permutations gives an equivalence relation on diagrams, necessary for (1). If the input edge colours are independent with a fixed full-support law on the original palette, then with probability $1-\exp(-\Omega(n))$ on $n$ vertices this test suffices for (1) **simultaneously for every target**. It also suffices for the countable generic input. Equivalently on such inputs, requiring (1) locally on each set of at most $k|A|$ vertices, even with its own global permutation on each set, suffices.

For a fixed global permutation passing the edge test, the remaining local conditions say that an explicit cochain is a cocycle; realizability says it is a coboundary. The resulting first cohomology vanishes on the same high-probability event. This is a cochain-complex interpretation with quotient groups on edges; we do not require ordinary simplicial cohomology with one constant coefficient group in all cases.

## 2. The cochains and the local test

Write $O_1,\ldots,O_s$ for the orbits of $B$ on $D$. Since $B$ is abelian, all points of $O_i$ have the same stabilizer $H_i\le B$, and
$$
Q_i=B/H_i
$$
acts regularly on $O_i$. Write $\rho_i:B\to Q_i$ for projection, $Q=\prod_i Q_i$, and $\rho=(\rho_i)_i$. In the reduced input let $G_i$ be the graph of pairs whose colour belongs to $O_i$, and $i(e)$ the index of the graph containing a pair $e$.

Fix $a\in A$. First check that $(a^{-1}Y)_e\in O_{i(e)}$ on every edge. If so there is a unique $\delta_e\in Q_{i(e)}$ with
$$
(a^{-1}Y)_e=\delta_e X_e.
$$
Define the first differential
$$
C^0=B^V \xrightarrow{\ d^0\ } C^1=\prod_{e\in[V]^2} Q_{i(e)},
\qquad
(d^0 b)_{uv}=\rho_{i(uv)}(b_u+b_v).
$$
Equation (1) for the given $a$ is exactly $\delta\in\operatorname{im}d^0$.

Define $d^1:C^1\to C^2$ by the following coordinates, with $C^2$ the product of the displayed target groups over all occurrences. Use all choices satisfying the indicated incidences.

1. For a quadrangle $u,w,v,w'$ on four distinct vertices in $G_i$, use
$$
\delta_{uw}-\delta_{vw}-\delta_{uw'}+\delta_{vw'}\in Q_i.
$$
2. For two distinct vertices $u,v$ and a common neighbour $w_i$ of them in each $G_i$, use
$$
(\delta_{uw_i}-\delta_{vw_i})_{i=1}^s \pmod{\rho(B)}
\quad\text{in }Q/\rho(B).
$$
3. For a vertex $u$ and a triangle $u,v_i,w_i$ in each $G_i$, use
$$
(\delta_{uv_i}+\delta_{uw_i}-\delta_{v_iw_i})_{i=1}^s
\pmod{2\rho(B)}
\quad\text{in }Q/2\rho(B).
$$

Substitution gives $d^1d^0=0$: the second test gives the image of $b_u-b_v$ and the third the image of $2b_u$. We ask for $d^1\delta=0$. The obstruction for a locally passing target with this $a$ is its class in
$$
H^1_X=\ker d^1/\operatorname{im}d^0.
$$
Conversely every such class is realized by a locally passing target for this $a$, by applying a cocycle to $X$ edge by edge and then applying $a$.

For $a=1$ the test defines an equivalence relation: the orbit graphs are fixed, and the differences for successive changes add in $C^1$. Every element of $A$ preserves this relation, since conjugation permutes the orbit and stabilizer data and induces the corresponding isomorphisms on the coefficient groups. Thus allowing any one global $a$ gives an equivalence relation too. The test for each $a$ uses at most $k$ vertices at once.

## 3. Exactness on rich orbit graphs

Suppose in each $G_i$ every set of one, two or three vertices has a common neighbour outside it. We prove $H^1_X=0$. Take any $\delta\in\ker d^1$.

For $u\ne v$ put
$$
\Delta_i(u,v)=\delta_{uw}-\delta_{vw},
$$
using any common neighbour in $G_i$. The first test makes this well-defined. Put $\Delta_i(u,u)=0$. Using a common neighbour of three vertices gives
$$
\Delta_i(u,v)+\Delta_i(v,z)=\Delta_i(u,z).
$$
The second test says that the vector of these differences belongs to $\rho(B)$. Choose a base vertex $o$ and $b_u\in B$ with $\rho_i(b_u)=\Delta_i(u,o)$ for every $i$. Then the residual cochain $\epsilon=\delta-d^0 b$ has equal values on any two $G_i$-edges incident to one vertex, since their other endpoints have that common neighbour. Each $G_i$ is connected, so $\epsilon$ has a single value $t_i$ on $G_i$.

Every vertex belongs to a triangle in each $G_i$: take a neighbour and then a common neighbour. Apply the third test to $\epsilon$ at $o$. It gives $(t_i)_i\in 2\rho(B)$, so there is $b_*\in B$ with $\rho_i(2b_*)=t_i$ for every $i$. The potential $u\mapsto b_u+b_*$ realizes $\delta$. This proves exactness.

For a countable generic input the common-neighbour condition holds by extension. In the random finite model the probability $p_i$ of a pair belonging to $G_i$ is positive. For a fixed set of size $j\le3$ the probability of no common neighbour in $G_i$ is $(1-p_i^j)^{n-j}$. Summing over the finitely many indices and all such sets gives exponentially small failure probability. This condition on $X$ does not involve $Y$ or $a$. If all $a$ fail the test for a particular $Y$, take one failure witness per $a$. Their union has size at most $k|A|$ and cannot satisfy (1) even on that set. This proves the theorem. $\square$

## 4. The motivating special case

In the red/blue/green example with $B$ generated by the blue-green interchange, the red quotient is trivial and the other quotient is $\mathbb Z/2$. The second test is vacuous. On a graph rich as above the third is precisely the triangle parity requirement on the blue-green graph. If every four vertices have a common blue-green neighbour as well, the quadrangle test follows by summing the four triangle tests from that neighbour. This extra richness also has exponentially small failure probability. Thus the tests recover the local criterion of Cameron and Tarzi in their random setting. In general the simultaneous lift through $\rho$ and the obstruction in $Q/2\rho(B)$ distinguish different orbit actions and groups with elements of order greater than two.

The result is not a bounded local criterion for every finite colouring. For example the blue-green cycle with all other pairs red, and only one blue-green edge changed, passes the original triangle tests but cannot be obtained by switching. On cycles of length at least five the quadrangle tests are absent as well. These are the finite obstructions already illustrated in [Cameron–Tarzi, §6](https://doi.org/10.1016/S0195-6698(03)00097-0).
