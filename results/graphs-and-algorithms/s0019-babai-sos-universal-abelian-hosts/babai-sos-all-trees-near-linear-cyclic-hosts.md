# Every tree in every sufficiently large near-linear cyclic Cayley host

[Babaï–Sós, *Sidon Sets in Groups and Induced Subgraphs of Cayley Graphs*, Theorem 7.1 and Remark 7.2 (1985), p. 110](https://real.mtak.hu/110564/1/1-s2.0-S0195669885800019-main.pdf#page=10) prove a quadratic sufficient order for every group and a given tree, suggest \(n^{1+o(1)}\), and say that they cannot prove \(o(n^2)\) even for cyclic groups. The cyclic part is answered at the suggested near-linear scale, for **all** trees, with no restriction on degrees. The host at each order can be chosen independently of the tree.

**Theorem.** There is an absolute constant \(C\) such that, for every \(n\ge2\) and every \(N\ge Cn(\log(2n))^{12}\), a single Cayley graph on \(\mathbb Z/N\mathbb Z\) contains each \(n\)-vertex tree as an induced subgraph. This does not claim a linear bound or a theorem for every group.

### 1. Balanced separator recursion retaining at most two outside neighbors

For a currently active connected component \(U\), its boundary is the set of already removed vertices with an original tree edge into \(U\). Each boundary vertex has a unique neighbor in \(U\), since two neighbors joined by the internal tree path would form a cycle. Start with the entire tree and empty boundary. If the boundary has at most one vertex, remove a centroid \(c\), leaving components of sizes at most \(|U|/2\). (The centroid is obtained by following the side of size larger than half until there is none.) Each resulting component has at most two boundary vertices: the new removed vertex plus any retained old attachment.

If the boundary has two vertices, let \(a_1,a_2\) be their neighbors in \(U\), allowing \(a_1=a_2\). Let \(P\) be the path between them (a singleton in the equality case). Remove the projection \(z\) of a centroid \(c\) to \(P\), i.e. the unique closest point of \(P\) to \(c\). Each new component contains at most one of \(a_1,a_2\) and therefore has at most two boundary vertices. If \(z=c\), all child components have sizes at most \(|U|/2\). Otherwise every component except the one containing \(c\) is contained in a component of \(U-\{c\}\), hence has size at most \(|U|/2\). The exceptional component contains neither attachment (the paths from \(c\) to both attachments pass through \(z\)); its sole boundary vertex is \(z\). Its next split is thus a centroid split and reduces size to at most half the size of \(U\). Consequently along every recursion branch the component size at least halves every two steps. The separator hierarchy has depth, in edges, at most
\[
 H=2\lceil\log_2 n\rceil.
\]
Every original edge joins two comparable vertices of this hierarchy: no edge joins different connected components after an intermediate separator is removed. When a vertex is chosen as separator, it has at most two earlier adjacent separators, namely the boundary vertices whose attachments equal that vertex.

### 2. A linear-range integer position and a polylogarithmic translation-compatible type

Set \(\varepsilon=1/(H+1)\), \(M=9n\). For each hierarchy vertex \(u\) assign, from leaves up, the smallest length \(\ell_u\) among the numbers \(\lceil(1+\varepsilon)^j\rceil\), \(j=0,1,\ldots\), which is at least \(1+\sum_v\ell_v\), summed over its children. Each parent length is strictly larger than each child length. Upward rounding of a positive integer \(k\) is at most \((1+\varepsilon)k+1\), by comparing to the immediately preceding exponential before rounding. Thus
\[
 \ell_u\le 3+(1+\varepsilon)\sum_v\ell_v,\qquad
 \ell_{\mathrm{root}}\le 3(1+\varepsilon)^H n<9n=M.
\]
Make the root's interval start at \(0\). Within each interval \([x_u,x_u+\ell_u)\), assign \(u\) to \(x_u\), then pack the child intervals consecutively starting at \(x_u+1\). These are disjoint and fit by the definition of \(\ell_u\). The integer positions are injective in \([0,M)\); the vertices whose positions lie in \(u\)'s interval are exactly \(u\) and its descendants. Indeed the descendant boxes are nested, sibling boxes are disjoint, and the allotted position of a proper ancestor precedes every position in a child box.

Use the finite common length palette \(\mathcal L=\{\lceil(1+\varepsilon)^j\rceil\le M:j\ge0\}\). Its size \(p\) is at most \(1+\log M/\log(1+\varepsilon)=O((\log(2n))^2)\). The type \(A_u\) records its own length \(\ell_u\) and a set \(F_u\) of size at most two, consisting of the lengths of its earlier adjacent separators. These lengths are strictly greater than \(\ell_u\). There are at most \(m=p(1+p+\binom{p}{2})=O((\log(2n))^6)\) allowable types. For a pair of distinct vertices with \(x_v-x_u=b>0\),
\[
 uv\text{ is an edge}\quad\Longleftrightarrow\quad
      0<b<\ell_u\quad\text{and}\quad\ell_u\in F_v.                     \tag{1}
\]
The first condition says exactly that \(u\) is an ancestor of \(v\). Along the ancestor chain of \(v\), all lengths are distinct, so the recorded length in \(F_v\) identifies the actual neighboring ancestor. This also proves the converse of (1). In particular eligible types on the two ends of any connection are distinct.

### 3. Turn the integer difference rule into one cyclic Cayley graph

Choose a power of two \(q\) at least the number of allowable types and less than \(2m\), and encode types by integer representatives \(r_A\in[0,q^2-2]\) of a Bose–Chowla Sidon set in the cyclic \(\mathbb F_{q^2}^{\times}\). For clarity, if \(\theta\) is primitive in this group use distinct labels \(\theta+a\), \(a\in\mathbb F_q\), and any cyclic isomorphism to \(\mathbb Z/(q^2-1)\mathbb Z\). Equality of two nonidentity quotients gives
\[
  (\theta+a)(\theta+d)=(\theta+c)(\theta+b).
\]
Since \(1,\theta\) are independent over \(\mathbb F_q\), the two multisets \(\{a,d\}\), \(\{c,b\}\) agree (their sum and product agree), and \(a\ne b\) forces \(a=c,b=d\). Hence a nonzero **integer** difference \(r_D-r_A\) identifies its ordered pair of types.

Let \(B=2M\), and choose any \(N>2Bq^2\). Embed each tree by \(u\mapsto x_u+B r_{A_u}\) modulo \(N\). Use as connection set the residues of all integers
\[
 c=b+B(r_D-r_A),\qquad 0<b<\ell_A,\quad \ell_A\in F_D ,
\]
and their negatives. It is fixed by \(n\) and \(N\) and does not depend on the input tree. Connection differences are nonzero: \(\ell_A>\ell_D\) implies \(A\ne D\), and \(|b|<M<B\). All lifted positions are in \([0,Bq^2)\), and all tested and actual differences lie in \((-Bq^2,Bq^2)\). Thus equality of any such differences modulo \(N\) is ordinary equality. Comparing the ordinary differences first identifies the signed base difference (the width of its possible range is \(2(M-1)<B\)), then the nonzero auxiliary difference identifying the ordered types. A positive signed base difference can only match the displayed, non-negated rule; the negative case is its reversal. By (1), generator equality holds precisely for actual tree edges. The lift is injective by the same separation of coordinates. Finally \(2Bq^2=O(n(\log(2n))^{12})\), proving the claim for every cyclic order above this threshold.

**Scope and priority.** The [linear universal host without the Cayley restriction](https://arxiv.org/abs/1504.02306) of Alstrup–Dahlgaard–Knudsen does not give a translation-invariant difference rule. The recent [abelian linear-host question](https://arxiv.org/html/2611.38607v1#S1) still asks for \(O(n)\) and is not settled by this result. The separator/type rule above replaces bounded-dilation cube placement and removes the entire maximum-degree restriction from the cyclic companion. The result satisfies the 1985 near-linear suggestion in the cyclic class singled out in Remark 7.2, not their stronger setting of arbitrary prescribed groups.
