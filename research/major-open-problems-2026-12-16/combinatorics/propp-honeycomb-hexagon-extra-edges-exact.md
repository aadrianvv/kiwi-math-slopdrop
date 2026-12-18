# Propp Problem 28: a color-excess formula for augmented honeycomb hexagons

We give an exact formula for every convex lattice hexagon in [James Propp, *Enumeration of Matchings: Problems and Progress*, MSRI 38 (1999), Problem 28, printed p. 283 and Figure 11](https://faculty.uml.edu/jpropp/matchings.pdf#page=29). The result is a binomial product times a Pfaffian of size **only the color excess**, with entries given by explicit Pascal sums. In particular it is not a Pfaffian of the graph adjacency matrix or of comparable dimension. In the printed specimen the color excess is two, so only a single scalar pairing remains. An alternative expression uses an integer matrix whose dimension is at most the length of two parallel boundary sides.

**Two boundary conventions.** Propp describes both drawing a triangle inside each honeycomb hexagonal face and adding edges between nearest majority vertices. At the outer boundary these are different: for his \(2,4,2,4,2,4\) specimen, the complete-face convention gives **5187** as in Figure 11 and the printed count, while adding every available nearest-majority edge gives **6384**. The same formula counts both, with an explicit local edge rule below. The figure/printed-count convention is the primary answer. The [author's update, PDF p. 39](https://faculty.uml.edu/jpropp/eom.pdf#page=39) still poses this problem; the ordinary bipartite honeycomb enumerations and Dunkelberg's [Problems 30–31](https://arxiv.org/abs/2609.38493) do not count these graphs. A focused search did not find a matching boundary-reduction formula.

## 1. Formula

Choose two unit triangular-lattice axes at angle \(60^\circ\). After translation, the hexagon has lattice-coordinate inequalities
\[
 0\le x\le X,\qquad 0\le y\le Y,\qquad r\le x+y\le s,
 \qquad 0\le r\le \min(X,Y),\quad \max(X,Y)\le s\le X+Y .
\]
The consecutive side lengths starting on the lower side are \(X-r,\ s-X,\ X+Y-s,\ s-Y,\ Y-r,\ r\). Thus this includes every (not necessarily centrally symmetric) convex hexagon in the question, using arbitrary lattice rotations or reflection to fix the axes. Let \(L=X+Y-s\), \(b=s-Y\), \(H=s-r\). We can assume \(L\ge r\): the central inversion exchanges up and down triangles and interchanges \(L\) with \(r\). Write
\[
 \Omega_U=\{(i,j):0\le i<X,\ 0\le j<Y,\ r\le i+j\le s-1\},\qquad
 M_{ij}=\binom{H}{b+j-i},\quad 0\le i<r,\ 0\le j<L .
\]
The color excess is \(d=L-r\). If \(d\) is odd the count is zero. For even \(d\), let \(M_0\) be the first \(r\) columns of \(M\) and set
\[
 D_r=\prod_{i=0}^{r-1}\frac{i!\,(H+i)!}{(b+i)!\,(H-b+i)!},
 \qquad Q=\begin{pmatrix}-M_0^{-1}M_{\rm rest}\\ I_d\end{pmatrix}.
                                                                    \tag{1}
\]
When \(r=0\), use \(D_0=1,\ Q=I_L\). For \(u=(i,j)\) define the row vector \(P_u\in\mathbb Z^L\) by zero if \(u\notin\Omega_U\) and otherwise
\[
 (P_u)_\ell=(-1)^{s-1-i-j}\binom{s-1-i-j}{b+\ell-i},
 \qquad 0\le\ell<L ,                                               \tag{2}
\]
using the convention that a binomial coefficient outside its usual range is zero. For every \(u\in\Omega_U\) use the three directed displacements \(e=(1,0),\,(-1,1),\,(0,-1)\) if \(v=u+e\in\Omega_U\). The **complete-face rule** also requires
\[
 u+(1,-1),\quad u+(0,1),\quad u+(-1,0),
\]
respectively, to be in \(\Omega_U\). For the all-nearest rule ignore this latter test. Put
\[
 C=\sum_{u\to v}\big(P_u^\top P_v-P_v^\top P_u\big).
\]
Then the answer for the chosen rule is
\[
 \boxed{\displaystyle
 D_r\,|\operatorname{Pf}(Q^\top C Q)| .
 }                                                               \tag{3}
\]
Equivalently it is \(\left|\operatorname{Pf}\begin{pmatrix}C&M^\top\\-M&0\end{pmatrix}\right|\), an integer Pfaffian of size \(L+r\). These formulas include balance (\(d=0\)): then no added same-part edge can be used and the product \(D_r\) is the complete answer. They allow zero side lengths by the same inequalities, with empty graph count one. For \(d=2\), (3) is a product times one explicit bilinear Pascal sum.

For the printed specimen choose \(X=Y=6,\ r=2,\ s=8\) after orienting the majority upwards. Then \(L=4\), \(M=\bigl(\begin{smallmatrix}15&20&15&6\\6&15&20&15\end{smallmatrix}\bigr)\), \(D_r=105\), and the two columns of \(Q\) are \((5/3,-2,1,0)^\top\) and \((2,-9/5,0,1)^\top\). In upper-triangular order \(01,02,03,12,13,23\), the entries of \(C\) are \((-192,-277,-180,-263,-277,-192)\) for complete faces, and \((-221,-304,-192,-286,-304,-221)\) for all nearest. The resulting counts are the two values above; they also agree with direct matching recursion on the 52-vertex graphs. In this specimen the second rule inserts nine more edges on the boundary.

## 2. The local planar signs and the geometric convention

The honeycomb graph is the dual of the triangles in the hexagon: up-triangle \(U_{i,j}\) has lattice corners \((i,j),(i+1,j),(i,j+1)\), and down-triangle \(W_{i,j}\) has corners \((i+1,j+1),(i+1,j),(i,j+1)\). Thus \(U\) has index set \(\Omega_U\) and \(W\) has the same box with \(r-1\le i+j\le s-2\). Their overlap cancels in the count, leaving \(L\) majority sites on the top layer and \(r\) minority sites on the bottom layer. The ordinary edges from \(W_{i,j}\) go to \(U_{i,j},U_{i+1,j},U_{i,j+1}\) when present. Majority centers form a triangular grid. In the bare small triangle with vertices
\(U_{i+1,j}, U_{i,j+1},U_{i+1,j+1}\), the three corresponding intervening centers of the original honeycomb hexagon are \(W_{i,j},W_{i+1,j},W_{i,j+1}\). If those three \(U\)'s are present, convex-box membership and their layer inequalities guarantee that the three \(W\)'s are present. Conversely a full honeycomb face needs all three \(U\)'s. This is why drawing the triangle in each full face selects exactly the third-vertex test of the formula.

For the all-nearest graph orient every majority edge in one of the three specified directions, and give all majority-to-minority edges skew entry \(+1\). The cycle of majority edges around a small triangle containing a \(W\) runs counterclockwise, so the three triangular faces with center-to-corner edges each have odd clockwise orientation; their majority segment is reversed along the clockwise boundary, and the two spokes have opposite signs in that traversal. Bare triangles have three clockwise arrows. The majority site region is bounded by lattice lines, so its elementary triangular cells fill the convex hull of its majority sites. A minority vertex outside that hull is a cap on a boundary edge if it has two neighbors, and a leaf if it has one; a degree-two cap is a portion of the same directed triangle and satisfies the same check. Thus all bounded faces obey the odd-clockwise condition. As usual, adding these face parities shows that every even cycle that alternates between two perfect matchings has odd clockwise count, since the number of vertices strictly inside it is even. The matching terms therefore all have the same sign in the Pfaffian. The complete-face graph is obtained by deleting majority edges of this graph without deleting vertices; keeping the same signs still gives same-sign terms, since they are a subset of the old terms. This avoids assuming the two boundary conventions have the same face structure.

## 3. Eliminating all interior spatial layers

First remove the empty cases from the elimination. If \(X=0\) or \(Y=0\), both \(r\) and \(L\) are zero. If \(H=0\), the inequalities force \(X=Y=r=s=L\); the graph is empty, \(M=I_r\), and (3) gives one. In all other cases the stated boundary layers are distinct.

In a majority vector \(p\), the minority incidence equation at \(W_{i,j}\) is
\[
 p(i,j)+p(i+1,j)+p(i,j+1)=0
\]
with zero entries for absent sites. Every minority layer with \(r\le i+j\le s-2\) has an identically indexed majority layer. Eliminate those majority coordinates from the top layer down: at each step the coefficient of \(p(i,j)\) is one, and the other two entries are on the next higher layer. The incidence minor used for this elimination is triangular with unit diagonal. Starting with freely assigned top values \(q_\ell\) at \(i=b+\ell\) on \(i+j=s-1\), the unique resulting \(p\) is \(p(u)=P_u q\). This is the binomial expansion of the two ascending choices of lattice step. It remains valid next to the boundaries of the \(X\)-by-\(Y\) coordinate box: a path starting in the box and only increasing one coordinate never reenters after crossing an upper boundary, so every binomial term ending at a present top site followed only present intermediate indices.

The equations at the remaining minority layer \(i+j=r-1\) have no \(p(i,j)\) term. They give the \(r\) rows of \(M q=0\) up to an overall sign: after the first upward step the same Pascal expansion has \(s-r=H\) available steps in total. Changing signs of these rows does not affect the count. On the majority part the skew orientation contributes exactly \(C\) when evaluated on the top-coordinate basis, by (2). The Pfaffian elimination is particularly direct: change the majority basis to the propagated top-coordinate columns plus the standard basis at all eliminated interior majority positions. This is unimodular since the top block of those propagated columns is identity. The already-eliminated minority vertices pair only with the standard interior majority columns and consume them all. Their determinant contribution is one, and the residual Pfaffian is precisely the stated size-\((L+r)\) integer form.

For the remaining incidence determinant \(\det M_0=D_r\), a short evaluation uses ordinary falling powers. At column \(j\) put \(x=b+j\) and factor out \(H!/[(b+j)!(H-b-j+r-1)!]\). The remaining entries are evaluations at \(x\) of the degree-\((r-1)\) polynomials
\[
 x^{\underline i}(H+r-1-x)^{\underline{r-1-i}},\qquad 0\le i<r.
\]
The identity holds also where the binomial entry is zero, by the corresponding falling-power zero. The determinant of these evaluations at \(x=b,\ldots,b+r-1\) is the same as at \(x=0,\ldots,r-1\), since the Vandermonde is the same. The latter matrix is triangular, with diagonal \(i!(H+r-1-i)!/H!\). Multiplying the extracted factors gives (1), which is positive for all allowed parameters. Change the top-coordinate basis to the columns of \(Q\) and the standard basis on its first \(r\) coordinates, again unimodular by the identity lower block. The final minority equations now pair only with these standard coordinates, consuming them and giving factor \(D_r\). The \(d\) surviving majority coordinates carry \(Q^\top C Q\), proving (3).