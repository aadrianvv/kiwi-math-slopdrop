# Kalai's $3^d$ bound for Hansen polytopes of domination graphs

Let $Q\subseteq\mathbb R_{\ge0}^n$ be a full-dimensional anti-blocking polytope: $0\le x'\le x\in Q$ coordinatewise implies $x'\in Q$. Put
\[
 H(Q)=\operatorname{conv}\{(1,x),(-1,-x):x\in Q\},\quad d=n+1.
\]
Write $s$ for the number of nonempty faces, counting the polytope itself. For a finite simple graph $G$ write $Q(G)$ for the convex hull of its stable-set indicators, including the empty set; it is anti-blocking, since deleting selected vertices at random can reduce the marginals arbitrarily. $H_G=H(Q(G))$ is its Hansen polytope.

Call $G$ a **domination graph** if in every induced subgraph with at least two vertices there are two vertices whose neighborhoods outside the pair are comparable by inclusion. This is the hereditary domination-elimination class of [Dahlhaus, Hammer, Maffray and Olariu, WG 1994](https://link.springer.com/chapter/10.1007/3-540-59071-4_39). It is closed under complementation and includes all chordal graphs, their complements and all cographs. For example, a simplicial vertex and any neighbor give such a pair, as do any two twins. A chordal graph has a simplicial vertex in each induced subgraph; a cograph with at least two vertices has twins, by its union/join recursion. An isolated vertex is comparable with any other vertex.

**Theorem.** For every domination graph $G$ on $n$ vertices,
\[
 s(H_G)\ \ge\ 3^{n+1} + 16\,N_{P_4}(G)
                    +24\,\big(N_{C_4}(G)+N_{2K_2}(G)\big),
\]
where $N_F$ counts vertex subsets inducing $F$, without ordering. Equality with $3^{n+1}$ holds exactly for threshold graphs. There is no claim for all perfect graphs or arbitrary centrally symmetric polytopes.

Prior scope: [Freij, Henze, Schmitt and Ziegler, 2013](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p32/pdf) treat split graphs, including the threshold construction. See also [Parker, cographs](https://github.com/jeremypparker/mahler-hansen-cograph). [Sanyal–Winter, arXiv:2308.02909, Theorem 4](https://arxiv.org/abs/2308.02909) prove Kalai's conjecture for proper locally anti-blocking polytopes, i.e. all coordinate projections coincide with coordinate sections. Here $Q$ is anti-blocking; the twisted prism $H(Q)$ need not be locally anti-blocking even after a linear change of basis (§6). No assertion of priority follows from this comparison. Sections 1–4 work for arbitrary anti-blocking bases.

## 1. Active labels

Write $V=[n]$. Coordinate projections $Q_S$ for $S\subseteq V$ are also coordinate sections (embed by zero). Write
\[
 Q^\vee=\{y\ge0:\langle y,x\rangle\le1\text{ for every }x\in Q\}.
\]
It is another full-dimensional bounded anti-blocking polytope, $(Q^\vee)^\vee=Q$, and $(Q_S)^\vee=(Q^\vee)_S$. Indeed boundedness and full dimension follow by comparison with boxes, and a separating functional for a nonnegative point outside $Q$ can have all negative entries replaced by zero without changing its maximum on $Q$. The section assertion follows by extending by zero. In all these descriptions one can use a finite list of inequalities, given by vertices of the other polytope together with every coordinate restriction of each such vector, extended by zero. Such a list stays closed under restrictions. Any extra valid normals in the antiblocker give no extra active positions: a tight convex combination uses only tight vertices.

At a point $x$ in the relative interior of a nonempty face of $Q$ write $L=\{j:x_j>0\}$ and $M$ for the union of the supports of all tight nonnegative normals $y\in Q^\vee$, i.e. $\langle x,y\rangle=1$. These two sets depend only on the face. We call the face a **state** when $L\cup M=V$. Its word has letters
\[
 X\text{ on } A=L\cap M,\qquad
 Y\text{ on } D=M\setminus L,\qquad
 Z\text{ on } T=L\setminus M .
\]
Also include the empty face as the all-$Y$ state. The whole face is the all-$Z$ state. States are counted by faces, not just by words. Here and below the all-$Y$ state is exceptional and the other states are ordinary. Use this convention on each nonempty coordinate set.

Duality bijects states of $Q$ and $Q^\vee$, interchanging $Y,Z$ and fixing $X$. For an ordinary proper state and $x$ as above take
$F^\vee=\{y\in Q^\vee:\langle x,y\rangle=1\}$.
Its positive support in relative interior is $M$. Conversely all $z\in Q$ tight against a relative interior point of $F^\vee$ are exactly those tight against *all* of $F^\vee$. This specifies the original face: the only potentially missing requirements are $z_j=0$ for $j\notin L$. But every such $j$ is in $M$, so both a tight normal with positive $j$ and its version with $j$ zeroed lie in $F^\vee$, forcing $z_j=0$. Thus the reverse face is the original one and the reverse union of tight supports is $L$. The exceptional states are just paired with whole faces.

Here is a useful precise indexing. On any nonempty $A$ choose an all-$X$ state of $Q_A$. There is at least one: maximize $\sum_{j\in A}\log x_j$; every coordinate is positive and every coordinate has a tight upper constraint, else it could increase. Write $x_A$ for a relative interior point of the chosen face. Put
\[
 D_A=\{j\notin A:\text{some }y\in Q^\vee
      \text{ has } y_j>0,\ \langle y_A,x_A\rangle=1\},
 \qquad T_A=V\setminus(A\cup D_A).
\]
The chosen state on $A$ is implicit in $D_A,T_A$. Extending by zeros on $D_A$ and tiny positives on $T_A$ gives a unique ordinary state with active set $A$. In fact its tight normals in the finite list are exactly those whose restriction was tight on $A$: none such has any positive entry in $T_A$, and every previously strict inequality remains strict. Conversely in an ordinary state all tight upper constraints are supported on $A\cup D$, with all $D$ entries zero at the point. Restriction to $A$ gives the all-$X$ state just described, and every normal tight on $A$ must be tight at the original point by nonnegativity. For $A=\varnothing$ there is just one ordinary state (no upper equality can be tight), with $D_A=\varnothing,\ T_A=V$. In formulas include this empty-index choice even on the zero-dimensional projection.

In particular **restriction to any nonempty $S\supseteq A$ is a bijection** between ordinary states with that active set in $Q$ and in $Q_S$, preserving the letters on $S$. This follows immediately from the indexing and the projection identity for antiblockers. Exceptional states also restrict to exceptional ones.

## 2. Face-count transform

For nonempty $S$ let $D(Q_S)$ count ordered pairs of states of $Q_S$ whose words differ at every position. Set $D(Q_\varnothing)=3$ as a separate convention. We claim
\[
 \boxed{\qquad s(H(Q))=\sum_{S\subseteq V}D(Q_S).\qquad} \tag{1}
\]

First, $s(H(Q))=2s(Q)+s(Q-Q)$. The first term counts faces in one end. Every other face is given by a direction $v$ on the last $n$ coordinates exposing $F=Q^v$ and $G=Q^{-v}$ on the two ends (with the bottom reflected), choosing the coefficient on the first coordinate to tie the ends. Such faces correspond exactly to faces $F-G$ of $Q-Q$, including the full body. Indeed a sum face recovers both summand faces: a decomposition reaching a supporting maximum must reach each summand maximum, and the projections of all maximizing decompositions recover the two faces.

By the same tight-constraint argument as above, all nonempty faces of $Q$, not necessarily states, are counted by
\[
 s(Q)=\sum_{A,\text{choice}}2^{|T_A|}. \tag{2}
\]
One may now set an arbitrary subset of the slack positions $T_A$ positive and the rest zero. They can be tiny, and their zero constraints distinguish the faces. Every face arises this way from its $L\cap M$, since all its positive positions outside $A$ are slack.

For the difference body,
\[
 s(Q-Q)=
 \sum_{\substack{A,B,\text{choices}\\A\cap B=\varnothing}}
 2^{|(D_A\triangle D_B)\setminus(A\cup B)|}. \tag{3}
\]
Indeed $u\in Q-Q$ iff $u^+,u^-\in Q$ by anti-blocking, where $u^\pm$ denote positive and negative parts with nonnegative entries. Its inequalities are $\pm\langle y,u\rangle\le1$ for the finite restriction-closed list above: one can always keep only the coordinates of the appropriate sign. Take $u$ in relative interior of a face. Apply (2) to $u^+$ and $u^-$ with active sets $A,B$ respectively. These sets and the indexing choices are recoverable from the face of $Q-Q$. For example a tight positive constraint can involve no strictly negative entry, and an involved coordinate is zero iff removing it leaves the constraint tight. Conversely any positive active position of $u^+$ occurs in a tight positive constraint by restricting away the negative entries. This determines $A$; the tight inequalities supported on $A$ determine the corresponding all-$X$ face there. The negative side works the same way.

At a remaining coordinate outside $A\cup B$, membership in $D_A$ forbids positive entries, and membership in $D_B$ forbids negative ones. If blocked both ways it must be zero; if blocked neither way it occurs in no tight constraint. If blocked only positively there are two choices, zero and strictly negative, distinguished by whether a positive tight constraint involves it (remove other negative positions from a witnessing normal); the reverse case is symmetric. Conversely choose all prescribed additional nonzero entries tiny. Then precisely the normals tight on $A$ and avoiding all negative positions are tight on the positive side, and likewise for $B$. This realizes every choice independently without any more distinctions, proving (3).

Expand every power of two as a sum over subsets. In (3), take $S=A\cup B$ together with the selected subset of the residual symmetric difference. By restriction, the resulting objects for $S\ne\varnothing$ are exactly pairs of ordinary states differing everywhere on $S$: at active positions the disjointness is exactly what is needed, and off them the two blocking letters must be opposite. In (2) take $S=A$ together with the selected subset of $T_A$. These are exactly ordinary states on $S$ avoiding $Y$, hence partners of the exceptional all-$Y$ state. The factor two gives the two orders. At $S=\varnothing$ there is one term from (3) and two from (2). This proves (1).

## 3. A state has at least two neighbors

Two states are neighbors when their words differ everywhere. We need this assertion only for states with nonempty active set $A$. On $R=V\setminus A$ let $P$ be its $Y$ positions and $N$ its $Z$ positions. If $R=\varnothing$, the two extreme words are neighbors of the given state. Otherwise its neighbors correspond by restriction exactly to states on $R$ which avoid $Y$ on $P$ and $Z$ on $N$. On $A$ the neighbor cannot be active, and its actual nonactive letters there are immaterial.

If $P$ or $N$ is empty, take an all-$X$ state on $R$ and the compatible extreme. If both are nonempty, seek a state on $R$ with positive point coordinates on $P$ and tight support covering $N$. First fix a positive upper boundary point in $Q_P$ (e.g. scale a positive ray maximally). In the fibre of $Q_R$ over it maximize a linear form with all coefficients on $N$ positive. Every $N$ position must be covered by a tight constraint, since otherwise it could increase. Thus this gives a state as required, with a tight upper normal supported entirely on $P$. By the same construction on the antiblocker interchanging $P,N$, and then taking dual state, obtain one with a tight dual upper normal supported entirely on $N$. These two states are different: in a proper nonempty state every tight upper normal pairs to one with every tight dual upper normal, by the face duality in §1. The specified disjoint supports would give zero.

## 4. The one-coordinate injection

For $n\ge2$ fix $i\in V$. Partition all states according to their letter at $i$ into classes $\mathcal X,\mathcal Y,\mathcal Z$. Let $a,b,c$ denote the numbers of **unordered** neighboring pairs between classes $XY,XZ,YZ$, respectively. Write $p,q$ for the numbers of **ordered** pairs within $\mathcal Y,\mathcal Z$ respectively which differ everywhere **except** $i$. Since states with $i$ inactive restrict bijectively to states on $V-i$,
\[
 D(Q)=2(a+b+c),\qquad D(Q_{V-i})=p+q+2c. \tag{4}
\]
The key is
\[
                          a\ge p,\qquad b\ge q. \tag{5}
\]

To see the first, fix the second member $w\in\mathcal Y$ of such an ordered pair. A first member $u\in\mathcal Y$ has a dual face in $Q^\vee$ with $i$ positive and **not** in the union of tight dual-normal supports, since duality interchanges $Y,Z$. This dual face is nonempty, including the whole face when $u$ is exceptional. Choose a relative interior point $y$ there. Holding the other coordinates fixed, increase $y_i$ to its maximum. This is a genuine increase, since no currently tight upper inequality uses $i$ and the list is finite. The new point $y'$ has the same positive support as $y$ and all former tight upper inequalities remain tight. At least one new upper inequality uses $i$; all newly tight ones must use $i$. Hence the face with $y'$ in relative interior is again a state. Return to its dual state $u'$ in $Q$.

The only possible changes in the original word are $Y\to X$, necessarily at $i$ and possibly at some further positions. Indeed the positive support on the dual side did not change, and its tight union could only increase. Away from $i$, an extra change $Y\to X$ could conflict with $w$ if $w$ had $X$ there. To avoid that conflict, **perform this operation in the projection $Q_R$**, where $R$ is the complement of the active set of the fixed $w$; it contains $i$. More precisely restrict $u$ to $R$ first, apply the operation just proved there, and lift the result uniquely to the state of $Q$ with the same active set. The lift exists by §1. On $R-i$ every old $Y$ of $u$ was opposite a $Z$ of $w$, so a switch to $X$ is harmless. Outside $R$ the lift has no $X$ and hence always differs from $w$. Thus $u'$ and $w$ give a genuine neighboring $XY$ pair.

This construction is injective for fixed $w$. Restrict the output back to $R$, take the dual state, and there decrease the $i$ coordinate of any relative interior point by a sufficiently small positive amount. The positive support is unchanged. Exactly the tight inequalities using $i$ are lost, recovering all and only the old tight inequalities; none of the strict upper inequalities can be violated or become tight by a decrease. These data determine the old face regardless of which constraints tied at the maximum, or which relative interior point was originally chosen. Returning to the primal and using the unique lift recovers $u$. An $XY$ pair has a distinguished $Y$ endpoint, so injections for different $w$ do not interfere. This proves $a\ge p$. Apply the same argument on the antiblocker for $b\ge q$.


There is also an injection showing
\[
                         a\ge c,\qquad b\ge c. \tag{6}
\]
Indeed fix again the $Y$ endpoint $w$ and let its partner be a $Z$ endpoint. As before restrict to the complement of the active set of $w$. This time increase the $i$ coordinate on the **primal** side, which is possible because it is positive but slack. This gives only switches $Z\to X$ on the projection, necessarily at $i$ and possibly elsewhere. Every such additional switch is opposite a $Y$ in $w$ and is harmless, and the lift and recovery are as before. This proves $a\ge c$, and duality proves $b\ge c$.

Consequently whenever $p=0$ or $q=0$,
\[
                D(Q)\ \ge\ 2D(Q_{V-i}). \tag{7}
\]
For $p=0$, use $a\ge c$ and $b\ge q$ in (4); for $q=0$ use $a\ge p$ and $b\ge c$. The zero hypothesis is important: (5) and (6) alone do not prove (7) in general.

## 5. Domination and counting

Let $Q=Q(G)$ for a domination graph with at least two vertices. Take a comparable pair in $G$.

* In the nonadjacent case name the vertices $i,k$ so that $N(i)\subseteq N(k)$ for open neighborhoods. Then every $Y$ at $i$ forces $Y$ at $k$. This is immediate for the exceptional state. Otherwise take $x,y$ in the relative interiors of the state and its dual face, respectively. We have $x_i=0$, $y_i>0$. In a decomposition of $x$ into stable-set indicators all used sets maximize the weight $y$ and all avoid $i$. None can contain $k$, since adding $i$ would preserve stability and increase weight. Thus $x_k=0$, proving the assertion by the state property. Two members of $\mathcal Y$ cannot differ outside $i$ everywhere, so $p=0$.
* In the adjacent case name the vertices $i,k$ so that the closed neighborhoods satisfy $N[i]\supseteq N[k]$. Then every $Z$ at $i$ forces $Z$ at $k$. For the whole face this is immediate. Otherwise $x_i>0$, $y_i=0$, so some maximizing stable set contains $i$. Replacing $i$ by $k$ preserves stability and cannot improve weight, forcing $y_k=0$. This proves the assertion and $q=0$.

Thus at least one coordinate satisfies (7). The projection deleting it is the stable-set polytope of the induced deletion graph, again a domination graph. Since the three one-dimensional words give $D=6$, it follows inductively that
\[
                    D(Q(G))\ \ge\ 3\cdot 2^n.
\]
This holds also in every projection, including the stipulated value at zero. Summing (1) gives $s(H_G)\ge3\cdot3^n$.

For the explicit correction, the coordinate triangle has ordinary words $ZZ,XY,YX,XX$, with eight ordered differing pairs and two words avoiding $Y$. Ordinary words multiply under Cartesian products, since one can take the two separate lists of upper inequalities. Thus $D(Q(2K_2))=8^2+2\cdot2^2=72$. For bipartite graphs the stable-set polytope is the nonnegative clique relaxation: realize any feasible vector as a mean stable-set indicator by drawing a uniform $t\in[0,1]$, selecting a left vertex if $t<x_j$ and a right vertex if $t>1-x_j$. Edge constraints prevent conflicts, and singleton constraints give the individual bounds. Therefore $Q(C_4)$ is the antiblocker of $Q(2K_2)$ and has the same $D$.

For the path in order $1,2,3,4$, the following table gives all ordinary words by active set. Write a subset as its list of elements. On a proper nonempty subset the induced graph is a disjoint union of isolated vertices, an edge, or a three-vertex path; the all-$X$ choice is unique in every case (on the three-vertex path both edge constraints must be tight). On the full path all-$X$ requires both end edges tight, and the middle edge may be tight or slack. Both choices occur at positive points. The other letters follow by extending tight cliques as in §1.
\[
\begin{array}{c|cccccccc}
 A&\varnothing&1&2&3&4&12&13&14\\
 \hline
 &ZZZZ&XYZZ&YXYZ&ZYXY&ZZYX&XXZZ&XYXY&XYYX\\
 A&23&24&34&123&124&134&234&1234\\
 \hline
 &ZXXZ&YXYX&ZZXX&XXXZ&XXYX&XYXX&ZXXX&XXXX\ (\times2)
\end{array}
\]
Add the exceptional word $YYYY$. Counting ordered pairs differing at every position gives $64$: the two extreme words have degree eight each, the four singleton supports degree four each, four of the six two-element supports degree four and two degree two, the four three-element supports degree two, and both all-$X$ choices degree two. This is $16$ above $48$; the preceding two four-vertex graphs are each $24$ above $48$. Inserting these terms in (1) proves the stated correction.

A graph without induced $P_4,C_4,2K_2$ is threshold. Indeed every two vertices have neighborhoods nested outside the pair: witnesses to incomparability give one of the three configurations according to the edge within the pair and the edge between its two witnesses. If there is no isolated vertex, a maximum-degree vertex is universal, since it dominates every other vertex in this nesting order and any putative nonneighbor has a neighbor. Continue by deletion. Conversely graphs obtained by successively adjoining isolated or universal vertices attain equality with $3^{n+1}$. In fact isolated adjunction doubles $D$ from a nonempty base: each ordinary state acquires independently $X$ or $Z$, doubling both the count of ordered ordinary pairs differing everywhere and the count of ordinary partners of the exceptional word. Universal adjunction gives the dual statement by complementation: on threshold graphs the stable-set polytope is the clique relaxation, since isolated adjunction takes a product with an interval and universal adjunction takes the convex hull of the old body at height zero and the new axis point at height one (the old inequalities scale by $1-t$ at height $t$). Its antiblocker is therefore the complementary stable-set polytope. Hence $D=3\cdot2^n$ on threshold graphs and all their projections, giving equality by (1).

## 6. Relation to locally anti-blocking polytopes

Even for $G=2K_2$ the twisted prism is not linearly equivalent to a locally anti-blocking body. Here $Q$ is the product of two triangles with vertex lists $(a_i)_{i=1}^3,(b_j)_{j=1}^3$. Let $v_{ij}=(1,a_i,b_j)$ be the top vertices. With $h(t,x,y)=t$ and homogeneous barycentric forms $\lambda_i(t,x),\mu_j(t,y)$ of the two triangles, put
\[
 r_i=h-2\lambda_i,\qquad c_j=h-2\mu_j .
\]
These forms and $h$ have absolute value one on every vertex, and $\sum_i r_i=\sum_j c_j=h$. In particular they are bounded by one in absolute value throughout $H_G$.

Suppose there were a basis in which every coordinate deletion preserved membership in $H_G$. Choose a basis vector $e$ with $h(e)>0$, reversing its sign if necessary, and denote the corresponding coordinate of $v_{ij}$ by $z_{ij}$. For any one of these forms $u$, the bound $|u(v_{ij}-z_{ij}e)|\le1$ implies $u(v_{ij})\,u(e)\,z_{ij}\ge0$. Taking $u=h$ gives $z_{ij}\ge0$. There is some $r_i(e)>0$ and some $c_j(e)>0$, so the whole $i$-th row and the whole $j$-th column vanish (the corresponding forms take value $-1$ there). But $z_{kl}=z_{kj}+z_{il}-z_{ij}$ by additivity on the product, forcing every entry to vanish. This contradicts spanning by the top vertices. The argument concerns linear realizations, not arbitrary combinatorial equivalences.
