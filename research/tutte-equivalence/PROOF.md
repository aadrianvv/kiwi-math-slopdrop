# Tutte equivalence is $\mathsf C_{=}\mathsf P$-complete

*Research draft, 13 December 2026. For independent review.*

**Theorem.** Under deterministic polynomial-time many-one reductions, deciding whether two graphs have the same Tutte polynomial is $\mathsf C_{=}\mathsf P$-complete. Hardness holds for connected simple bipartite graphs with every vertex in one part of degree three. The two graphs have identical labeled degrees and differ by switching four edges across one cut.

The same graph pairs prove the same classification for equality of chromatic polynomials, equality of all-terminal reliability polynomials, and coincidence of the numbers of connected spanning subgraphs. In particular this gives a bipartite version of the hardness result for **Chromatic Equivalence**, the question in Bukovac, Farr and Morgan [1, §4.1]. Computing an invariant and deciding whether two instances have equal invariants are different complexity questions; evaluation hardness alone [2] does not give such a comparison reduction.

We use the random-cluster polynomial [3]

$$
Z_G(q,v)=\sum_{F\subseteq E(G)}q^{c(V(G),F)}v^{|F|}
=\sum_{\sigma:V(G)\to[q]}\prod_{ij\in E(G)}(1+v[\sigma(i)=\sigma(j)]), \tag{1}
$$

where $c$ counts connected components, including isolated vertices. The second expression holds for positive integer $q$ by expanding the product. For a connected graph on $N$ vertices,

$$
Z_G(q,v)=q v^{N-1} T_G(1+q/v,1+v).
$$

Our reduction encodes any difference $f-g$ of polynomial-time witness counts as a nonzero polynomial multiple of that difference in $Z_{G^+}-Z_{G^-}$. The main issue is that edges do not force different colors in (1). We first build a cancellation mechanism that enforces color inequalities exactly.

## 1. A four-star transfer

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
K_{a,b}(u,z)=T_{a,b}(u,z)-T_{a,b}(u,Sz). \tag{2}
$$

Reversing either ordering negates the entry. When $a=b$, this matrix vanishes.

**Support lemma.** For $a\ne b$, (2) vanishes unless exactly one color of $\{a,b\}$ occurs in both $u$ and $z$. If that color is $t$ and the other entries $p,r$ are outside $\{a,b\}$, then

$$
K_{a,b}((p,t),(t,r))=\epsilon_{a,b}(t)\,F\,(A+v^2[p=r]), \tag{3}
$$

where $\epsilon_{a,b}(a)=1$ and $\epsilon_{a,b}(b)=-1$.

*Proof.* Work temporarily over the rational functions in $v$, for any fixed integer $q\ge 3$. For colors $d,e$ the ratio $W(d,e,a)/W(d,e,b)$ equals

$$
(B/A)^{[d=a]+[e=a]-[d=b]-[e=b]}
( A^2 C/B^3)^{[d=e=a]-[d=e=b]}.
$$

This follows by checking the equality patterns of $d,e$. To obtain $T_{a,b}(u,z)/T_{a,b}(u,Sz)$, multiply these ratios over $(i,j)$ with exponents $(-1)^{i+j}$. The first factor cancels by rows and columns. The second factor has zero exponent if neither distinguished color is shared, or if both are shared: in the latter case the two matches have the same parity. This proves the support assertion. For (3), when $t=a$ the two products in (2) are $B^3(A+v^2[p=r])$ and $A^2 C(A+v^2[p=r])$. Interchanging $a,b$ reverses them. All identities are polynomial, so no nonvanishing assumption remains at specialization. $\square$

## 2. A twisted cycle and two signed sums

Arrange $L$ steps in a cycle with successive state pairs shared. Take $G^+$ with ordinary closure and $G^-$ with the last outgoing pair identified in reverse order with the first incoming pair. There are $L$ disjoint pairs of state vertices and $4L$ new degree-three vertices. A control vertex can be used in many steps; the control vertices are separate from all state and new vertices. No other vertices or edges are needed.

For fixed colors on all controls, write $C_i=(a_i,b_i)$ for the pair at step $i$ and use cyclic indices. The difference of conditional partition sums is

$$
\operatorname{tr}\left(T_1\cdots T_L(I-S)\right)
=2\operatorname{tr}(K_1\cdots K_L). \tag{4}
$$

In particular equal colors on **any** control pair kill the difference, without any further hypothesis.

Suppose now that every pair has distinct colors and consecutive control pairs have disjoint color sets, including at the wraparound. In any nonzero term of the trace in (4), step $i$ has a unique shared color $t_i\in C_i$ by the support lemma. The state between $i-1$ and $i$ must be exactly $\{t_{i-1},t_i\}$ because these two colors are different. Conversely, any such choices specify the states uniquely. In each term we may order the intermediate pair as $(t_{i-1},t_i)$, since reversing its order changes two signs. Thus (3) turns (4) into

$$
2 F^L \sum_{t_i\in C_i}
\prod_{i=1}^{L}\epsilon_{C_i}(t_i)
\prod_{i=1}^{L}(A+v^2[t_{i-1}=t_{i+1}]). \tag{5}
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
\langle d_{P_i},d_{P_i}\rangle. \tag{6}
$$

A repeated pair contributes two whenever its colors are different. These repeated blocks will be our inequality tests.

## 3. Encoding a signed Boolean count

Use a selector bit $s$ and a polynomial-size circuit computing the first of two predicates if $s=0$ and the second if $s=1$, with the original input hardwired. Use witnesses of the same length, requiring any padding bits to be zero. Convert the circuit into a CNF $\Phi$ by forbidding invalid local assignments for each bounded fan-in gate and requiring output one. Include all input bits among the variables. Each accepting input extends uniquely to the wires, so

$$
\sum_{\sigma\models\Phi}(-1)^{\sigma(s)}=f-g. \tag{7}
$$

Use fourteen anchor vertices with names $\alpha,\beta,\gamma,\delta,E_1,\ldots,E_{10}$. There is **no** anchor clique. Introduce two logical vertices for the opposite literals of each variable, and one logical vertex per clause. The following list prescribes the odd-position blocks $(U,V)$. Each named pair means an ordered pair of control vertices.

* For every two anchors include a repeated pair of those vertices. For each logical vertex $w$ include a repeated pair $(w,D)$ for each $D\in\{\delta,E_1,\ldots,E_{10}\}$.
* Add a repeated pair for each pair of opposite literal vertices, and for each clause vertex and each of its literal vertices.
* For every literal vertex $w$ include the block $((w,\delta),(\beta,\alpha))$ twice, except for the positive literal of $s$, which gets it once. For every clause vertex $w$ include the block $((w,\delta),(\gamma,\alpha))$ once. Let $m$ be the number of these last, nonrepeated-pair blocks, counting copies.

Here and below, colors of vertices are used as subscripts of $d$ in (6). From (4), an assignment violating **any** repeated-pair inequality gives zero, irrespective of all other tests. We may therefore assume the anchors have distinct colors and no logical vertex uses the color of $\delta$ or a spare anchor $E_j$.

**Disjointness padding.** Insert a spacer block $(R,R)$ between every two consecutive listed blocks, cyclically. Take $R$ to be two distinct spare anchors avoiding the spare anchors in the two neighboring listed blocks. Each listed block uses at most two spare anchors. This ensures $V_i$ disjoint from $U_{i+1}$. Now choose $P_i$ in each unit as two distinct spare anchors avoiding any spare anchors of $U_i,V_i,U_{i+1}$ and any already chosen neighboring $P$ pairs. At most $2+2+4=8$ spare anchors are excluded, so sequential choice works even at the last unit. All disjointness assumptions of Section 2 now hold for **every** assignment still under consideration: logical colors avoid all spare anchors by the initial tests. This order of argument avoids assuming any inequality before it is enforced. Let $h$ be the total number of units after padding.

For a literal vertex $w$, the inner product in the last bullet is $+1$ for color $\beta$, $-1$ for color $\alpha$ and zero otherwise. For a clause vertex it is $+1$ for $\gamma$, $-1$ for $\alpha$ and zero otherwise. Thus only these colors contribute. Opposite literals are assigned opposite truth values, with $\alpha$ true. A satisfied clause forces its vertex to be $\gamma$; an unsatisfied clause allows both colors, which cancel independently in the signed sum. The unsquared sign of the selector gives exactly (7).

There are $(q)_{14}=q(q-1)\cdots(q-13)$ assignments of distinct anchor colors. In (6) exactly $2h-m$ block factors are two. Consequently

$$
\boxed{Z_{G^+}(q,v)-Z_{G^-}(q,v)
=2^{2h-m+1}(q)_{14} F^{4h} A^{2h} v^{4h}(f-g).} \tag{8}
$$

The derivation holds for every integer $q\ge14$, hence as a two-variable polynomial identity. The multiplier is nonzero: for instance $F(q,-1)=q^2-3q+1$.

## 4. Complexity and specializations

The graphs have polynomial size. The state vertices form a connected cyclic structure through the new vertices, since each step links every incoming vertex to every outgoing vertex by a two-edge path. Every control occurs in some step. The two parts consist of the state and control vertices on one side and the degree-three vertices on the other. The graphs are simple, connected, and have identical labeled degrees: only the four incidences at the last outgoing pair switch. Their equal order and connectedness give equivalence of $Z$-equality and Tutte equality. This proves hardness by (8).

For membership, write $r(H)=|V|-c(V,H)$ for edge subsets. The coefficients in

$$
T_G(1+X,1+Y)=
\sum_{H\subseteq E(G)} X^{r(E)-r(H)}Y^{|H|-r(H)}
$$

count edge subsets. With $M$ an upper bound on the two edge counts and $D=2^{M+1}$, the evaluation $X=D^{M+1}$, $Y=D$ encodes them without carries. This value is a witness count: guess the edge subset, compute the exponents and permit the corresponding polynomial number of free auxiliary bits, fixing unused bits to zero. This proves membership in $\mathsf C_{=}\mathsf P$.

Setting $v=-1$ gives the chromatic polynomial by (1), and the multiplier in (8) remains nonzero. To count connected spanning subgraphs take $[q]Z_G(q,v)$. The multiplier there is nonzero since

$$
[q] (q)_{14}=-13!,\qquad A(0,v)=3v,\qquad F(0,v)=v^6.
$$

In particular it stays nonzero at $v=1$. Equality of the all-terminal reliability polynomials is equivalent, for equal edge counts, to equality of these connected-subgraph enumerators: the reliability polynomial is $(1-p)^{|E|}[q]Z_G(q,p/(1-p))$. For membership with unequal edge counts, pad the smaller ground set by unconstrained dummy edge choices to a common size $M$. The coefficients in the basis $p^i(1-p)^{M-i}$ count successful subsets of size $i$ ignoring the dummies, and are again encoded by a single witness count. Chromatic equality belongs to the class by evaluating at $2^{M+2}$: inclusion-exclusion bounds the absolute values of the difference coefficients by $2^{M+1}$, so a nonzero difference cannot vanish there, by reducing modulo the base after removing the lowest power. The evaluation counts ordinary colorings with polynomially many color bits. $\square$

## Finite check

The accompanying [verify-tutte-equivalence.py](verify-tutte-equivalence.py) sums over the colors of the actual star centers. It tests the local support and amplitude implications across 225,140 ordered-pair entries for $3\le q\le 6$ and five integer values of $v$. It also computes 18 ordinary-minus-twisted traces on eight-step cycles with fixed control colors, using the full $q^2$-dimensional matrices, for $q=8,9,10$ and $v=-1,1,2$. Positive, negative, zero and equal-control cases all agree with (6) or the collision cancellation. These are local and short-cycle checks, not a substitute for the reduction.

## References

1. Z. Bukovac, G. Farr and K. Morgan, [*Short certificates for chromatic equivalence*](https://doi.org/10.7155/jgaa.00490), Journal of Graph Algorithms and Applications **23** (2019), 227–269. [Question and Theorem 1](https://researchmgt.monash.edu/ws/portalfiles/portal/283140893/283140202_oa.pdf#page=8).
2. F. Jaeger, D. L. Vertigan and D. J. A. Welsh, [*On the computational complexity of the Jones and Tutte polynomials*](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-the-computational-complexity-of-the-jones-and-tutte-polynomials/0EA052341269A2816C36B15380B8AA02), Mathematical Proceedings of the Cambridge Philosophical Society **108** (1990), 35–53.
3. A. D. Sokal, [*The multivariate Tutte polynomial (alias Potts model) for graphs and matroids*](https://arxiv.org/abs/math/0503607), 2005.
