# Chromatic and Tutte equivalence by exact counting reductions

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r253.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

The two constructions below reduce **equality of witness counts** to equality of graph polynomials by a single graph pair. Part I addresses Chromatic Equivalence under a one-edge replacement. Part II gives a different, bipartite construction for the Tutte polynomial and its specializations. The promises on the two families are separate; in particular the bipartite inputs do not have chromatic number seven. In both parts the reductions are for decision problems, not parsimonious evaluations. Equation and reference numbers are local to each part.

## I. Chromatic equivalence after one edge replacement

**Theorem.** Deciding whether two finite simple graphs have identical chromatic polynomials is $\mathsf C_{=}\mathsf P$-complete under deterministic polynomial-time many-one reductions. Hardness holds for graphs of chromatic number seven and diameter two, on the same vertex set, differing only by replacing one edge by another incident with the same vertex.

Bukovac, Farr and Morgan [1, §4.1, pp. 233–234] ask whether **Chromatic Equivalence** belongs to the polynomial hierarchy, in particular to NP. The theorem rules out membership in the polynomial hierarchy unless it collapses. The membership argument is for unrestricted inputs; the restrictions describe the output of the hardness reduction. In particular, unless $\mathsf{NP}=\mathsf{coNP}$, their algebraic certificates of equivalence do not admit a universal polynomial length bound, by [1, Theorem 1(a)]. This does not classify **Chromatic Uniqueness** or **Chromatic Factorisation**.

The difficulty with a reduction based on a fixed palette is that a polynomial identity must also hold when arbitrarily many additional colors become available. We arrange that every coloring using an additional color on any logical vertex contributes zero to a difference of two chromatic polynomials.

### 1. A signed Boolean count

Use the witness-count characterization of $\mathsf C_{=}\mathsf P$. Fix the input to an arbitrary language in the class. Membership is equality of the numbers $f,g$ of accepting witnesses for two polynomial-time predicates. Use a common witness length by requiring any extra bits to be zero. Construct a polynomial-size bounded fan-in Boolean circuit on a selector $s$ and the witness bits, computing the first predicate for $s=0$ and the second for $s=1$.

Encode it by a CNF formula $\Phi$ including the output-one condition. For each gate one may forbid each invalid local assignment by a clause. Include all input bits among the variables, even unused ones. An accepting input has a unique extension to the internal wires, so

$$
\sum_{\sigma\models\Phi}(-1)^{\sigma(s)}=f-g. \qquad (1)
$$

### 2. Logical vertices and named colors

Start with a clique of seven anchors labeled

$$
A,B,C,\ p_0,p_1,\ q_0,q_1.
$$

For an integer $k\ge7$, fix a coloring of this clique. Its seven colors inherit the anchor names. Write $X$ for the remaining set of $x=k-7$ colors. Giving a vertex a **palette** $D$ means joining it to every anchor outside $D$. Its allowed colors after the clique is fixed are therefore $D\cup X$, not just $D$.

For every Boolean variable create two adjacent literal vertices, one for each of its literals, with palette $\{A,B\}$. Create a vertex for each clause with palette $\{C,A\}$ and join it to the literal vertices of that clause. These are the logical vertices.

Give each logical vertex an ordered pair of labels $(a_0,a_1)$: use $(B,A)$ for literals, $(C,A)$ for clauses. For a coloring $\tau$ put

$$
\eta_\tau(w)=
\begin{cases}
1&\tau(w)=a_0,\\
-1&\tau(w)=a_1,\\
0&\tau(w)\in X.
\end{cases}
$$

Make a list $w_1,\ldots,w_m$ in which each logical vertex occurs twice, **except** that each clause vertex and the positive literal vertex of $s$ occur once. Then, summing over proper colorings of the logical vertices with the anchor colors fixed,

$$
\sum_\tau\prod_{j=1}^m\eta_\tau(w_j)=f-g. \qquad (2)
$$

Indeed every coloring using an extra color has zero weight. For the others, opposite literal vertices have opposite truth values, with $A$ meaning true. For any assignment, a satisfied clause forces its vertex to be $C$, contributing one. An unsatisfied clause allows both $C$ and $A$, which cancel in the signed sum independently of all other clause choices. The remaining sign is exactly $(-1)^{\sigma(s)}$, proving (2).

### 3. Implementing the signs by ordinary edges

Introduce state vertices $u_0,\ldots,u_m$ whose ordered pairs of named colors alternate between $(p_0,p_1)$ and $(q_0,q_1)$, starting with the former. Internal state vertices have both names in their palette. The final state vertex has just the first name in its palette. Construct two graphs $G_0,G_1$ by giving $u_0$ the singleton palette $\{p_0\}$ or $\{p_1\}$, respectively. All these vertices still allow all colors of $X$.

For test $j$, let $(r_0,r_1)$ and $(t_0,t_1)$ be the ordered pairs of $u_{j-1}$ and $u_j$, and $(a_0,a_1)$ the ordered pair of the logical vertex $w_j$. For each $b,c\in\{0,1\}$ add a vertex with palette

$$
\{r_b,t_c,a_{b\oplus c}\},
$$

where $\oplus$ denotes addition modulo two. Join this vertex to $u_{j-1},u_j,w_j$. There are no edges among any of the added test vertices and no further edges. The three pairs used at a test are disjoint.

Fix a proper logical coloring $\tau$. The transfer matrix $M_j$ has rows indexed by $(r_0,r_1,X)$ and columns by $(t_0,t_1,X)$, listing the two named colors first. An entry counts the colorings of the four test vertices conditional on the specified state colors. It is the product of their four numbers of available colors. Write $h=(1,-1,0,\ldots,0)$ as a row vector in these coordinates. We claim

$$
hM_j=(-2x-3)\,\eta_\tau(w_j)\,h. \qquad (3)
$$

If the target color is extra, the first two rows agree in that column: the permutation $(b,c)\mapsto(1-b,1-c)$ preserves $b\oplus c$ and interchanges the named source colors. If the logical color is extra, those rows also agree in every named target column, by $(b,c)\mapsto(1-b,c)$.

It remains to consider a logical color $a_e$ and named endpoints $r_\alpha,t_\beta$. If $\alpha\oplus\beta=e$, one test vertex loses all three named colors and each of the others loses exactly one. Otherwise three vertices lose two named colors each and one loses none. Thus the entry is respectively

$$
U=x(x+2)^3,\qquad V=(x+1)^3(x+3).
$$

Since $U-V=-2x-3$, subtracting the first two rows gives (3).

For the difference between $G_0$ and $G_1$, the initial state-color indicators subtract to $h$, because their extra-color entries cancel. The final state indicator has first entry one and second entry zero, so its pairing with $h$ is one. Multiplying (3) along the chain, summing (2), and restoring the $(k)_7=k(k-1)\cdots(k-6)$ choices of the anchor coloring, gives

$$
\boxed{P_{G_0}(k)-P_{G_1}(k)=(k)_7(11-2k)^m(f-g).} \qquad (4)
$$

This holds for every integer $k\ge7$, hence as a polynomial identity. The multiplier is nonzero. The construction is polynomial in the circuit size, so this is a many-one reduction.

Both graphs contain the anchor clique and are seven-colorable. To see the latter, use only named colors, assign the Boolean bits arbitrarily and give all clause vertices color $C$. At $x=0$ the two entries $U,V$ are $0,3$. Thus each step permits precisely one named target for each named source, with index $\beta=\alpha\oplus e\oplus1$. The final index is the initial one plus $m$ and the selector bit modulo two, since all other literal contributions occur twice. The selector can be chosen to give final index zero in either graph. Finally, any two nonanchor vertices have a common anchor neighbor, since each palette omits at least four of the seven anchors. An anchor and a nonadjacent vertex are at distance two through another anchor. Both graphs have diameter two. The only changed edges are $u_0p_0$ and $u_0p_1$.

### 4. Membership and consequences

If both input graphs have at most $M$ edges, inclusion-exclusion gives

$$
P_G(z)=\sum_{F\subseteq E(G)}(-1)^{|F|}z^{c(V(G),F)},
$$

where $c$ counts connected components, including isolated vertices. Every coefficient of the difference has absolute value at most $2^{M+1}$. Thus equality at $z=2^{M+2}$ is equivalent to polynomial equality: otherwise divide by the lowest occurring power and reduce modulo $z$. A coloring at this argument is specified by $M+2$ bits per vertex and is checkable in polynomial time. This proves membership in $\mathsf C_{=}\mathsf P$.

To spell out the hierarchy consequence, if this complete problem belonged to a fixed level of the polynomial hierarchy, so would exact verification of any $\#\mathsf P$ value, since a supplied integer can itself be counted by guessing integers below it. A polynomial-time computation with a $\#\mathsf P$ oracle could then guess all oracle responses, simulate the computation and verify the guesses within a fixed level of the hierarchy. By Toda's theorem [2], this would collapse the polynomial hierarchy. Also $\mathsf{coNP}\subseteq\mathsf C_{=}\mathsf P$, giving the stated NP consequence. $\square$

Formula (4) gives the same completeness for comparing the numbers of proper $k$-colorings for any fixed $k\ge7$, and for comparing numbers of acyclic orientations: by Stanley [3] the latter number is $(-1)^{|V|}P_G(-1)$, and the graphs have equal order. These comparisons belong to the class by direct witness counting.

### Finite check

The accompanying [checker](checks/verify.py) builds both graphs and counts proper colorings by generic elimination of vertex variables, fixing the clique colors pointwise. It does not use (3) for that count. For ten formulas, including positive, negative and zero signed gaps, it checks (4) at $k=7,8,9,10$. All 40 checks pass, on graphs of up to 75 vertices. This is supplementary to the polynomial identity proof. See [replay instructions](checks/REPLAY.md).

### References

1. Z. Bukovac, G. Farr and K. Morgan, [*Short certificates for chromatic equivalence*](https://doi.org/10.7155/jgaa.00490), Journal of Graph Algorithms and Applications **23** (2019), 227–269. [Question and Theorem 1](https://researchmgt.monash.edu/ws/portalfiles/portal/283140893/283140202_oa.pdf#page=8).
2. S. Toda, [*PP is as Hard as the Polynomial-Time Hierarchy*](https://doi.org/10.1137/0220076), SIAM Journal on Computing **20** (1991), 865–877.
3. R. P. Stanley, [*Acyclic orientations of graphs*](https://doi.org/10.1016/0012-365X(73)90108-8), Discrete Mathematics **5** (1973), 171–178.

## II. Tutte equivalence and connected spanning subgraphs

**Theorem.** Under deterministic polynomial-time many-one reductions, deciding whether two graphs have the same Tutte polynomial is $\mathsf C_{=}\mathsf P$-complete. Hardness holds for connected simple bipartite graphs with every vertex in one part of degree three. The two graphs have identical labeled degrees and differ only by interchanging the endpoints of four edges at a single pair of state vertices.

The same graph pairs prove the same classification for equality of chromatic polynomials, equality of all-terminal reliability polynomials, and coincidence of the numbers of connected spanning subgraphs. In particular this gives a bipartite version of the hardness result for **Chromatic Equivalence**, the question in Bukovac, Farr and Morgan [1, §4.1]. Computing an invariant and deciding whether two instances have equal invariants are different complexity questions; evaluation hardness alone [2] does not give such a comparison reduction.

We use the random-cluster polynomial [3]

$$
Z_G(q,v)=\sum_{F\subseteq E(G)}q^{c(V(G),F)}v^{|F|}
=\sum_{\sigma:V(G)\to[q]}\prod_{ij\in E(G)}(1+v[\sigma(i)=\sigma(j)]), \qquad (1)
$$

where $c$ counts connected components, including isolated vertices. The second expression holds for positive integer $q$ by expanding the product. For a connected graph on $N$ vertices,

$$
Z_G(q,v)=q v^{N-1} T_G(1+q/v,1+v).
$$

Our reduction encodes any difference $f-g$ of polynomial-time witness counts as a nonzero polynomial multiple of that difference in $Z_{G^+}-Z_{G^-}$. The main issue is that edges do not force different colors in (1). We first build a cancellation mechanism that enforces color inequalities exactly.

### 1. A four-star transfer

A state is an ordered pair of colors on two distinct vertices. Between an incoming pair of vertices and an outgoing pair, with a further ordered pair of **control vertices**, insert four new vertices labeled $(i,j)\in\{0,1\}^2$. The new vertex $(i,j)$ has exactly three neighbors: incoming vertex $i$, outgoing vertex $j$ and control vertex $i\oplus j$. All incoming and outgoing vertices are distinct from the controls.

For fixed control colors $a,b$, let $T_{a,b}(u,z)$ count this step with incoming colors $u=(u_0,u_1)$ and outgoing colors $z=(z_0,z_1)$ under (1), summing only the four new colors. Write

$$
A=q+3v,\qquad B=A+v^2,\qquad C=A+3v^2+v^3,\qquad F=B^3-A^2C.
$$

A single new vertex contributes $A,B,C$ according as its three neighbors' colors are all distinct, exactly two equal, or all equal. Call this symmetric weight $W$. Thus

$$
T_{a,b}(u,z)=\prod_{i,j=0}^1 W(u_i,z_j,c_{i\oplus j}),\qquad (c_0,c_1)=(a,b).
$$

Simultaneously reversing both ordered pairs preserves this matrix, so it commutes with the operator $S$ that swaps the two state coordinates. Its restriction to the antisymmetric subspace has rows and columns indexed by two-element subsets of colors. Choose an ordering for each subset. In these coordinates the matrix is

$$
K_{a,b}(u,z)=T_{a,b}(u,z)-T_{a,b}(u,Sz). \qquad (2)
$$

Reversing either ordering negates the entry. When $a=b$, this matrix vanishes.

**Support lemma.** For $a\ne b$, (2) vanishes unless exactly one color of $\{a,b\}$ occurs in both $u$ and $z$. If that color is $t$ and the other entries $p,r$ are outside $\{a,b\}$, then

$$
K_{a,b}((p,t),(t,r))=\epsilon_{a,b}(t)\,F\,(A+v^2[p=r]), \qquad (3)
$$

where $\epsilon_{a,b}(a)=1$ and $\epsilon_{a,b}(b)=-1$.

*Proof.* Work temporarily over the rational functions in $v$, for any fixed integer $q\ge 3$. For colors $d,e$ the ratio $W(d,e,a)/W(d,e,b)$ equals

$$
(B/A)^{[d=a]+[e=a]-[d=b]-[e=b]}
( A^2 C/B^3)^{[d=e=a]-[d=e=b]}.
$$

This follows by checking the equality patterns of $d,e$. To obtain $T_{a,b}(u,z)/T_{a,b}(u,Sz)$, multiply these ratios over $(i,j)$ with exponents $(-1)^{i+j}$. The first factor cancels by rows and columns. The second factor has zero exponent if neither distinguished color is shared, or if both are shared: in the latter case the two matches have the same parity. This proves the support assertion. For (3), when $t=a$ the two products in (2) are $B^3(A+v^2[p=r])$ and $A^2 C(A+v^2[p=r])$. Interchanging $a,b$ reverses them. All identities are polynomial, so no nonvanishing assumption remains at specialization. $\square$

### 2. A twisted cycle and two signed sums

Arrange $L$ steps in a cycle with successive state pairs shared. Take $G^+$ with ordinary closure and $G^-$ with the last outgoing pair identified in reverse order with the first incoming pair. There are $L$ disjoint pairs of state vertices and $4L$ new degree-three vertices. A control vertex can be used in many steps; the control vertices are separate from all state and new vertices. No other vertices or edges are needed.

For fixed colors on all controls, write $C_i=(a_i,b_i)$ for the pair at step $i$ and use cyclic indices. The difference of conditional partition sums is

$$
\mathrm{tr}\left(T_1\cdots T_L(I-S)\right)
=2\mathrm{tr}(K_1\cdots K_L). \qquad (4)
$$

In particular equal colors on **any** control pair kill the difference, without any further hypothesis.

Suppose now that every pair has distinct colors and consecutive control pairs have disjoint color sets, including at the wraparound. In any nonzero term of the trace in (4), step $i$ has a unique shared color $t_i\in C_i$ by the support lemma. The state between $i-1$ and $i$ must be exactly $\{t_{i-1},t_i\}$ because these two colors are different. Conversely, any such choices specify the states uniquely. In each term we may order the intermediate pair as $(t_{i-1},t_i)$, since reversing its order changes two signs. Thus (3) turns (4) into

$$
2 F^L \sum_{t_i\in C_i}
\prod_{i=1}^{L}\epsilon_{C_i}(t_i)
\prod_{i=1}^{L}(A+v^2[t_{i-1}=t_{i+1}]). \qquad (5)
$$

Take $L=4h$. Make $h$ consecutive units of four steps each, in the order

$$
U_i,\quad P_i,\quad V_i,\quad P_i \qquad(1\le i\le h),
$$

where each symbol denotes an ordered control pair. Besides consecutive disjointness, require $V_i$ disjoint from $U_{i+1}$ and $P_i$ disjoint from $P_{i+1}$ in color sets. The interactions in (5) join only positions of the same parity. In the odd positions the blocks are $(U_i,V_i)$; in the even positions they are $(P_i,P_i)$. Between consecutive blocks the factor is the constant $A$ by disjointness. Within any block $(U,V)$ the sum is

$$
\sum_{s\in U,t\in V}\epsilon_U(s)\epsilon_V(t)(A+v^2[s=t])
=v^2\langle d_U,d_V\rangle,\qquad
d_{(a,b)}=\mathbf e_a-\mathbf e_b.
$$

Thus (5) equals

$$
2 F^{4h} A^{2h} v^{4h}
\prod_{i=1}^h \langle d_{U_i},d_{V_i}\rangle
\langle d_{P_i},d_{P_i}\rangle. \qquad (6)
$$

A repeated pair contributes two whenever its colors are different. These repeated blocks will be our inequality tests.

### 3. Encoding a signed Boolean count

Use a selector bit $s$ and a polynomial-size circuit computing the first of two predicates if $s=0$ and the second if $s=1$, with the original input hardwired. Use witnesses of the same length, requiring any padding bits to be zero. Convert the circuit into a CNF $\Phi$ by forbidding invalid local assignments for each bounded fan-in gate and requiring output one. Include all input bits among the variables. Each accepting input extends uniquely to the wires, so

$$
\sum_{\sigma\models\Phi}(-1)^{\sigma(s)}=f-g. \qquad (7)
$$

Use fourteen anchor vertices with names $\alpha,\beta,\gamma,\delta,E_1,\ldots,E_{10}$. There is **no** anchor clique. Introduce two logical vertices for the opposite literals of each variable, and one logical vertex per clause. The following list prescribes the odd-position blocks $(U,V)$. Each named pair means an ordered pair of control vertices.

* For every two anchors include a repeated pair of those vertices. For each logical vertex $w$ include a repeated pair $(w,D)$ for each $D\in\{\delta,E_1,\ldots,E_{10}\}$.
* Add a repeated pair for each pair of opposite literal vertices, and for each clause vertex and each of its literal vertices.
* For every literal vertex $w$ include the block $((w,\delta),(\beta,\alpha))$ twice, except for the positive literal of $s$, which gets it once. For every clause vertex $w$ include the block $((w,\delta),(\gamma,\alpha))$ once. Let $m$ be the number of these last, nonrepeated-pair blocks, counting copies.

Here and below, colors of vertices are used as subscripts of $d$ in (6). From (4), an assignment violating **any** repeated-pair inequality gives zero, irrespective of all other tests. We may therefore assume the anchors have distinct colors and no logical vertex uses the color of $\delta$ or a spare anchor $E_j$.

**Disjointness padding.** Insert a spacer block $(R,R)$ between every two consecutive listed blocks, cyclically. Take $R$ to be two distinct spare anchors avoiding the spare anchors in the two neighboring listed blocks. Each listed block uses at most two spare anchors across both of its pairs. This ensures $V_i$ disjoint from $U_{i+1}$. Now choose $P_i$ in each unit as two distinct spare anchors avoiding any spare anchors of $U_i,V_i,U_{i+1}$ and any already chosen neighboring $P$ pairs. At most $2+2+4=8$ spare anchors are excluded, so sequential choice works even at the last unit. All disjointness assumptions of Section 2 now hold for **every** assignment still under consideration: logical colors avoid all spare anchors by the initial tests. This order of argument avoids assuming any inequality before it is enforced. Let $h$ be the total number of units after padding.

For a literal vertex $w$, the inner product in the last bullet is $+1$ for color $\beta$, $-1$ for color $\alpha$ and zero otherwise. For a clause vertex it is $+1$ for $\gamma$, $-1$ for $\alpha$ and zero otherwise. Thus only these colors contribute. Opposite literals are assigned opposite truth values, with $\alpha$ true. A satisfied clause forces its vertex to be $\gamma$; an unsatisfied clause allows both colors, which cancel independently in the signed sum. The unsquared sign of the selector gives exactly (7).

There are $(q)_{14}=q(q-1)\cdots(q-13)$ assignments of distinct anchor colors. In (6) exactly $2h-m$ block factors are two. Consequently

$$
\boxed{Z_{G^+}(q,v)-Z_{G^-}(q,v)
=2^{2h-m+1}(q)_{14} F^{4h} A^{2h} v^{4h}(f-g).} \qquad (8)
$$

The derivation holds for every integer $q\ge14$, hence as a two-variable polynomial identity. The multiplier is nonzero: for instance $F(q,-1)=q^2-3q+1$.

### 4. Complexity and specializations

The graphs have polynomial size. The state vertices form a connected cyclic structure through the new vertices, since each step links every incoming vertex to every outgoing vertex by a two-edge path. Every control occurs in some step. The two parts consist of the state and control vertices on one side and the degree-three vertices on the other. The graphs are simple, connected, and have identical labeled degrees: only the four incidences at the last outgoing pair switch. Their equal order and connectedness give equivalence of $Z$-equality and Tutte equality: the change of variables is invertible in rational functions, with $v=y-1,\ q=(x-1)(y-1)$. This proves hardness by (8).

For membership, write $r(H)=|V|-c(V,H)$ for edge subsets. The coefficients in

$$
T_G(1+X,1+Y)=
\sum_{H\subseteq E(G)} X^{r(E)-r(H)}Y^{|H|-r(H)}
$$

count edge subsets. With $M$ an upper bound on the two edge counts and $D=2^{M+1}$, the evaluation $X=D^{M+1}$, $Y=D$ encodes them without carries. This value is a witness count: guess the edge subset, compute the exponents and permit the corresponding polynomial number of free auxiliary bits, fixing unused bits to zero. This proves membership in $\mathsf C_{=}\mathsf P$.

Setting $v=-1$ gives the chromatic polynomial by (1), and the multiplier in (8) remains nonzero. To count connected spanning subgraphs take $[q]Z_G(q,v)$. The multiplier there is nonzero since

$$
[q]\, (q)_{14}=-13!,\qquad A(0,v)=3v,\qquad F(0,v)=v^6.
$$

In particular it stays nonzero at $v=1$. Equality of the all-terminal reliability polynomials is equivalent, for equal edge counts, to equality of these connected-subgraph enumerators: the reliability polynomial is $(1-p)^{|E|}[q]Z_G(q,p/(1-p))$. The number of connected spanning subgraphs itself counts edge subsets with a polynomial-time connectivity test. For reliability membership with unequal edge counts, pad the smaller ground set by unconstrained dummy edge choices to a common size $M$. The coefficients in the basis $p^i(1-p)^{M-i}$ count successful subsets of size $i$ ignoring the dummies, and are again encoded by a single witness count using base $2^{M+1}$ since the basis polynomials have distinct orders at zero. Chromatic equality belongs to the class by evaluating at $2^{M+2}$: inclusion-exclusion bounds the absolute values of the difference coefficients by $2^{M+1}$, so a nonzero difference cannot vanish there, by reducing modulo the base after removing the lowest power. The evaluation counts ordinary colorings with polynomially many color bits. $\square$

### Finite check

The accompanying [checker](checks/verify_tutte.py) sums over the colors of the actual star centers. It tests the local support and amplitude implications across 225,140 ordered-pair entries for $3\le q\le 6$ and five integer values of $v$. It also computes 18 ordinary-minus-twisted traces on eight-step cycles with fixed control colors, using the full $q^2$-dimensional matrices, for $q=8,9,10$ and $v=-1,1,2$. Positive, negative, zero and equal-control cases all agree with (6) or the collision cancellation. These are local and short-cycle checks, not a substitute for the reduction. See [replay instructions](checks/REPLAY.md).

### References

1. Z. Bukovac, G. Farr and K. Morgan, [*Short certificates for chromatic equivalence*](https://doi.org/10.7155/jgaa.00490), Journal of Graph Algorithms and Applications **23** (2019), 227–269. [Question and Theorem 1](https://researchmgt.monash.edu/ws/portalfiles/portal/283140893/283140202_oa.pdf#page=8).
2. F. Jaeger, D. L. Vertigan and D. J. A. Welsh, [*On the computational complexity of the Jones and Tutte polynomials*](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-the-computational-complexity-of-the-jones-and-tutte-polynomials/0EA052341269A2816C36B15380B8AA02), Mathematical Proceedings of the Cambridge Philosophical Society **108** (1990), 35–53.
3. A. D. Sokal, [*The multivariate Tutte polynomial (alias Potts model) for graphs and matroids*](https://arxiv.org/abs/math/0503607), 2005.
