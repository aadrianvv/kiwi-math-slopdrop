# Chromatic equivalence is $\mathsf C_{=}\mathsf P$-complete

*Research draft, 13 December 2026. For independent review.*

**Theorem.** Deciding whether two finite simple graphs have identical chromatic polynomials is $\mathsf C_{=}\mathsf P$-complete under deterministic polynomial-time many-one reductions. Hardness holds for graphs of chromatic number seven and diameter two, on the same vertex set, differing only by replacing one edge by another incident with the same vertex.

Bukovac, Farr and Morgan [1, §4.1, pp. 233–234] ask whether **Chromatic Equivalence** belongs to the polynomial hierarchy, in particular to NP. The theorem rules out membership in the polynomial hierarchy unless it collapses. In particular, unless $\mathsf{NP}=\mathsf{coNP}$, their algebraic certificates of equivalence do not admit a universal polynomial length bound, by [1, Theorem 1(a)]. This does not classify **Chromatic Uniqueness** or **Chromatic Factorisation**.

The difficulty with a reduction based on a fixed palette is that a polynomial identity must also hold when arbitrarily many additional colors become available. We arrange that every coloring using an additional color on any logical vertex contributes zero to a difference of two chromatic polynomials.

## 1. A signed Boolean count

Use the witness-count characterization of $\mathsf C_{=}\mathsf P$. Fix the input to an arbitrary language in the class. Membership is equality of the numbers $f,g$ of accepting witnesses for two polynomial-time predicates. Use a common witness length by requiring any extra bits to be zero. Construct a polynomial-size bounded fan-in Boolean circuit on a selector $s$ and the witness bits, computing the first predicate for $s=0$ and the second for $s=1$.

Encode it by a CNF formula $\Phi$ including the output-one condition. For each gate one may forbid each invalid local assignment by a clause. Include all input bits among the variables, even unused ones. An accepting input has a unique extension to the internal wires, so

$$
\sum_{\sigma\models\Phi}(-1)^{\sigma(s)}=f-g. \tag{1}
$$

## 2. Logical vertices and named colors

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
\sum_\tau\prod_{j=1}^m\eta_\tau(w_j)=f-g. \tag{2}
$$

Indeed every coloring using an extra color has zero weight. For the others, opposite literal vertices have opposite truth values, with $A$ meaning true. For any assignment, a satisfied clause forces its vertex to be $C$, contributing one. An unsatisfied clause allows both $C$ and $A$, which cancel in the signed sum independently of all other clause choices. The remaining sign is exactly $(-1)^{\sigma(s)}$, proving (2).

## 3. Implementing the signs by ordinary edges

Introduce state vertices $u_0,\ldots,u_m$ whose ordered pairs of named colors alternate between $(p_0,p_1)$ and $(q_0,q_1)$, starting with the former. Internal state vertices have both names in their palette. The final state vertex has just the first name in its palette. Construct two graphs $G_0,G_1$ by giving $u_0$ the singleton palette $\{p_0\}$ or $\{p_1\}$, respectively. All these vertices still allow all colors of $X$.

For test $j$, let $(r_0,r_1)$ and $(t_0,t_1)$ be the ordered pairs of $u_{j-1}$ and $u_j$, and $(a_0,a_1)$ the ordered pair of the logical vertex $w_j$. For each $b,c\in\{0,1\}$ add a vertex with palette

$$
\{r_b,t_c,a_{b\oplus c}\},
$$

where $\oplus$ denotes addition modulo two. Join this vertex to $u_{j-1},u_j,w_j$. There are no edges among any of the added test vertices and no further edges. The three pairs used at a test are disjoint.

Fix a proper logical coloring $\tau$. The transfer matrix $M_j$ has rows indexed by $(r_0,r_1,X)$ and columns by $(t_0,t_1,X)$, listing the two named colors first. An entry counts the colorings of the four test vertices conditional on the specified state colors. It is the product of their four numbers of available colors. Write $h=(1,-1,0,\ldots,0)$ as a row vector in these coordinates. We claim

$$
hM_j=(-2x-3)\,\eta_\tau(w_j)\,h. \tag{3}
$$

If the target color is extra, the first two rows agree in that column: the permutation $(b,c)\mapsto(1-b,1-c)$ preserves $b\oplus c$ and interchanges the named source colors. If the logical color is extra, those rows also agree in every named target column, by $(b,c)\mapsto(1-b,c)$.

It remains to consider a logical color $a_e$ and named endpoints $r_\alpha,t_\beta$. If $\alpha\oplus\beta=e$, one test vertex loses all three named colors and each of the others loses exactly one. Otherwise three vertices lose two named colors each and one loses none. Thus the entry is respectively

$$
U=x(x+2)^3,\qquad V=(x+1)^3(x+3).
$$

Since $U-V=-2x-3$, subtracting the first two rows gives (3).

For the difference between $G_0$ and $G_1$, the initial state-color indicators subtract to $h$, because their extra-color entries cancel. The final state indicator has first entry one and second entry zero, so its pairing with $h$ is one. Multiplying (3) along the chain, summing (2), and restoring the $(k)_7=k(k-1)\cdots(k-6)$ choices of the anchor coloring, gives

$$
\boxed{P_{G_0}(k)-P_{G_1}(k)=(k)_7(11-2k)^m(f-g).} \tag{4}
$$

This holds for every integer $k\ge7$, hence as a polynomial identity. The multiplier is nonzero. The construction is polynomial in the circuit size, so this is a many-one reduction.

Both graphs contain the anchor clique and are seven-colorable. To see the latter, use only named colors, assign the Boolean bits arbitrarily and give all clause vertices color $C$. At $x=0$ the two entries $U,V$ are $0,3$. Thus each step permits precisely one named target for each named source, with index $\beta=\alpha\oplus e\oplus1$. The final index is the initial one plus $m$ and the selector bit modulo two, since all other literal contributions occur twice. The selector can be chosen to give final index zero in either graph. Finally, any two nonanchor vertices have a common anchor neighbor, since each palette omits at least four of the seven anchors. An anchor and a nonadjacent vertex are at distance two through another anchor. Both graphs have diameter two. The only changed edges are $u_0p_0$ and $u_0p_1$.

## 4. Membership and consequences

If both input graphs have at most $M$ edges, inclusion-exclusion gives

$$
P_G(z)=\sum_{F\subseteq E(G)}(-1)^{|F|}z^{c(V(G),F)},
$$

where $c$ counts connected components, including isolated vertices. Every coefficient of the difference has absolute value at most $2^{M+1}$. Thus equality at $z=2^{M+2}$ is equivalent to polynomial equality: otherwise divide by the lowest occurring power and reduce modulo $z$. A coloring at this argument is specified by $M+2$ bits per vertex and is checkable in polynomial time. This proves membership in $\mathsf C_{=}\mathsf P$.

To spell out the hierarchy consequence, if this complete problem belonged to a fixed level of the polynomial hierarchy, so would exact verification of any $\#\mathsf P$ value, since a supplied integer can itself be counted by guessing integers below it. A polynomial-time computation with a $\#\mathsf P$ oracle could then guess all oracle responses, simulate the computation and verify the guesses within a fixed level of the hierarchy. By Toda's theorem [2], this would collapse the polynomial hierarchy. Also $\mathsf{coNP}\subseteq\mathsf C_{=}\mathsf P$, giving the stated NP consequence. $\square$

Formula (4) gives the same completeness for comparing the numbers of proper $k$-colorings for any fixed $k\ge7$, and for comparing numbers of acyclic orientations: by Stanley [3] the latter number is $(-1)^{|V|}P_G(-1)$, and the graphs have equal order. These comparisons belong to the class by direct witness counting.

## Finite check

The accompanying [verify-chromatic-equivalence.py](verify-chromatic-equivalence.py) builds both graphs and counts proper colorings by generic elimination of vertex variables, fixing the clique colors pointwise. It does not use (3) for that count. For ten formulas, including positive, negative and zero signed gaps, it checks (4) at $k=7,8,9,10$. All 40 checks pass, on graphs of up to 75 vertices. This is supplementary to the polynomial identity proof.

## References

1. Z. Bukovac, G. Farr and K. Morgan, [*Short certificates for chromatic equivalence*](https://doi.org/10.7155/jgaa.00490), Journal of Graph Algorithms and Applications **23** (2019), 227–269. [Question and Theorem 1](https://researchmgt.monash.edu/ws/portalfiles/portal/283140893/283140202_oa.pdf#page=8).
2. S. Toda, [*PP is as Hard as the Polynomial-Time Hierarchy*](https://doi.org/10.1137/0220076), SIAM Journal on Computing **20** (1991), 865–877.
3. R. P. Stanley, [*Acyclic orientations of graphs*](https://doi.org/10.1016/0012-365X(73)90108-8), Discrete Mathematics **5** (1973), 171–178.
