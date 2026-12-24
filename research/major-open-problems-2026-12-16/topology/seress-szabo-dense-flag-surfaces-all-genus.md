# Denser cycle neighborhoods and flag triangulations of every large genus

## 1. Statement and prior scope

For every sufficiently large integer \(n\) there is a connected \(n\)-vertex graph in which every open neighborhood induces a cycle and which has
\[
  n^2\exp\!\left[-O\!\left(\frac{\log n}{\log\log n}\right)\right]
\]
edges or more. The graph is the \(1\)-skeleton of a flag triangulation of a closed orientable surface. For **every** closed connected surface of Euler genus \(h\), some flag triangulation has at most
\[
 \sqrt h\exp\!\left[O\!\left(\frac{\log h}{\log\log h}\right)\right]
 \qquad(h\longrightarrow\infty)
 \tag{1}
\]
vertices. The minimum is \(\omega(\sqrt h)\) by the previously known triangle-removal obstruction. Thus the power \(1/2\) is exact, and (1) is a uniform quantitative upper bound, not a determination of the exact vertex minimum or the subpower factor.

**Precisely what is old.** [Seress–Szabó, *Dense Graphs with Cycle Neighborhoods*, JCTB 63 (1995), Theorem 1.1 and §§2–4](https://page.mi.fu-berlin.de/szabo/PDF/kornyezetek.pdf#page=2), already obtain graphs with cycle neighborhoods and more than \(n^{2-c/\sqrt{\log\log n}}\) edges along an infinite sequence, and explicitly relate them to clean triangulations. The qualitative exponent along a subsequence is therefore not new. Their proof also already uses a Hamiltonian permutation graph, special unique sums, and three vector-space layers with a fourth connector set; see the exact edge definition on [author PDF p. 6](https://page.mi.fu-berlin.de/szabo/PDF/kornyezetek.pdf#page=6). We keep the layered strategy but use an ordinary dense interval of coordinate values, change the Gray moves to adjacent-value swaps, and close by a single special three-cycle that makes the ordering odd and removes the connectors. The prospective new scope is the substantially smaller loss \(n^{O(1/\log\log n)}\) in the edge count, all large orders and prescribed genera with that scale, and the explicit orientable three-color family.

[Hartsfield–Ringel, *Clean triangulations*, Combinatorica (1991)](https://doi.org/10.1007/BF01206358) study the same surface class (apart from the tetrahedral sphere convention) and show the minimal number of faces is \((4+o(1))g\) for orientable genus \(g\). This gives sublinear vertex counts already, not (1). [Bibby–Odesky–M. Wang–S. Wang–Zhang–Zheng (2019 preprint, 2020 journal), introduction and Theorem 4.11](https://arxiv.org/pdf/1909.03303#page=11) discuss the minimum vertex problem and give \(8+4g\) and \(8+3h\) constructions for sums of tori and of projective planes. Their flag connected-sum method is used below; no exact-minimum claim is made. Searches including the terms clean triangulations, locally cyclic graphs and Whitney triangulations, and targeted Cinna/Kiwi repository queries, did not locate the improved quantitative rate. This is a bounded search.

## 2. An odd cycle whose neighboring sums are unique

Fix an integer \(D\ge4\). Take all permutation vectors of \((1,\ldots,D)\). They have a cyclic Gray ordering in which successive vectors differ by interchanging two consecutive values, including across the final seam. For completeness, first build the standard adjacent-*position* Gray ordering of permutations. Starting with the identity at each dimension, in the first block insert the new largest value at the right and move it one position at a time to the left; in the next block use the next smaller permutation and move it from left to right, and alternate. Blocks join by the prescribed adjacent swap in the smaller permutation because the largest element is then at the same end in the two blocks. Except at the base \(D=2\), there are evenly many blocks, so the closing seam is the previous seam with the largest element fixed at the right. The two-element ordering supplies the base. Replace each ordered permutation by its inverse, encoding it as a vector. Adjacent-position swaps are now adjacent-value swaps. Moreover the first two Gray moves use neighboring swap labels and therefore, in the inverse order, the three successive permutations run through two swaps on a common set of three consecutive values.

Delete the middle permutation of those first three and keep the resulting cyclic order \(b_0,\ldots,b_{d-1}\), \(d=D!-1\) odd. Write \(B=\{b_i\}\), and write
\[
 c_i=b_i+b_{i+1},\qquad C=\{c_i:0\le i<d\}
\]
(indices modulo \(d\)). Each \(c_i\) is represented in \(B+B\) only by the two indicated orders of its summands; in particular \(|C|=d\). We prove the stronger statement permitting all permutation vectors as summands. If \(p+q=b_i+b_{i+1}=s\), the squared length of \(p-q\) is the squared length of \(b_i-b_{i+1}\), since all vectors have the same squared norm. Also \(s\cdot(p-q)=0\), and \(p-q\) has \(s\)'s coordinate-wise parity.

For a normal move, the squared length is \(2\) and the two odd entries of \(s\) are equal positive numbers. The corresponding two coordinates of \(p-q\) must be \(\pm1\) with opposite signs; all the others are zero. This gives only the indicated pair. At the skipped move the three involved values are \(a,a+1,a+2\) for some \(a\ge1\). The two endpoints differ by a three-cycle on those values, so their difference has squared norm \(6\); the three involved sums are \(2a+1,2a+2,2a+3\). The odd coordinates must again be \(\pm1\), and the remaining squared length \(4\) forces exactly one even coordinate of size \(2\). Opposite signs in the odd coordinates give a contribution \(\pm2\) to the dot product, whereas the even coordinate contributes a multiple of 4. Equal signs give \(\pm(4a+4)\), so orthogonality forces the even coordinate at the unique entry \(s_j=2a+2\) (all other even entries are twice distinct unchanged values outside the triple). Its sign is opposite. This again gives only the indicated pair.

## 3. Turn the odd cycle into a surface

Put \(M=2D+1\), \(P=(\mathbb Z/M\mathbb Z)^D\), and \(H=\{x\in P:\sum_i x_i=0\}\), of order \(L=M^{D-1}\). Regard the permutation vectors in \(P\): the sum of any two has coordinates in \([2,2D]\), so equality of such sums modulo \(M\) is equivalent to integer equality. Let \(s_0=\sum_{j=1}^D j\bmod M\). Use three separate vertex classes \(A_x\) for \(\sum x_i=0\), \(B_x\) for \(\sum x_i=s_0\), and \(D_x\) for \(\sum x_i=2s_0\). Edges are
\[
 A_xB_{x+b},\quad B_yD_{y+b}\quad(b\in B),\qquad
 A_xD_{x+c}\quad(c\in C).
\]
The letters denoting the vertex classes distinguish them even if their coordinate cosets coincide. The graph is simple and tripartite, and its clique complex has dimension two. Its triangles are precisely
\[
 (A_x,B_{x+b_i},D_{x+b_i+b_j})\qquad
 (j=i+1\text{ or }j=i-1),
 \tag{2}
\]
by the unique-sum assertion.

At an \(A\)-vertex the link joins a \(B\)-neighbor labelled \(i\) to the \(D\)-neighbor labelled \(c_j\) exactly when \(i=j\) or \(i=j+1\), so is a single \(2d\)-cycle. At a \(D\)-vertex the same incidence holds with the parts reversed, by using backward differences. At a \(B\)-vertex the two link classes are each labelled by the \(b_i\)'s, and link edges correspond to indices consecutive on the \(d\)-cycle. This is its bipartite double cover, a single \(2d\)-cycle because \(d\) is odd. Thus the flag clique complex is a closed combinatorial surface.

It is connected: two-step paths through \(B\)-vertices move the \(A\)-index by any element of \(B-B\), and these differences generate \(H\). Indeed for any two coordinates there are \((D-2)!\ge2\) pairs of permutations formed by placing \(1,2\) there in opposite orders and permuting all other entries. At most one pair is lost to the deletion. The surviving difference is the difference of the respective coordinate unit vectors, and all such differences generate \(H\) over \(\mathbb Z/M\mathbb Z\). Every \(B\)- or \(D\)-vertex has an adjacent \(A\)-vertex. The surface is orientable: use the listed color order in (2) when \(j=i+1\), and its opposite when \(j=i-1\). At an \(A D\)-edge the incident triangles swap \(i,j\); at an \(A B\)-edge fix \(i\), and at a \(B D\)-edge fix \(j\). In each case the two triangles have opposite signs relative to the common color order and induce opposite orientations on the edge.

The face numbers are exactly \(n_D=3L\), \(e_D=3Ld\), \(f_D=2Ld\). In particular the orientable genus is
\[
 g_D=1+\tfrac12 L(d-3)
     =1+\tfrac12(2D+1)^{D-1}(D!-4). \tag{3}
\]
The elementary factorial bound \(\log(D!)=D\log D-D+O(\log(D+1))\) gives \(\log n_D\asymp D\log D\) and \(L/d\le \exp(O(D))\). Thus \(e_D\ge n_D^2\exp(-O(D))\).

## 4. All orders and all surface genera

For all large \(n\), choose \(D\) so that \(n_D\le n<n_{D+1}\). Stellar subdivision of any edge of a flag surface preserves flagness: the common neighbors of its endpoints are exactly the two distinct opposite vertices of the two incident triangles, and they are not adjacent (otherwise there would have been a four-clique). Remove the old edge, and the new degree-four vertex has precisely the four vertices of the induced boundary cycle as neighbors. No clique containing the new vertex is missing, and no surviving old clique was removed. This changes the number of vertices by one, adds edges, and leaves the homeomorphism type fixed. Pad to \(n\) by repeated such subdivisions. Since \(n_{D+1}/n_D=O(D)\), the factor \(O(D)^2\) is absorbed in \(\exp(O(D))\), giving the claimed edge bound at every order \(n\).

Two flag-triangulated surfaces can be joined by an ordinary connected sum with at most the sum of their numbers of vertices. Subdivide one edge of each if needed to obtain a degree-four vertex. Remove each vertex and its open star, and identify their induced four-cycle links by an orientation-reversing boundary identification in the orientable case. No edges join vertices strictly off the boundary from different pieces, so a clique of the result lies in one of the pieces, or on the induced boundary; in each case it is a face. The resulting flag surface uses two added vertices at most, two removed vertices and four identifications. This is the special case of the flag connected sum of Bibby et al., Definition 4.9 and Lemma 4.10.

For arbitrary large orientable genus \(g\), let \(D\) be the largest index with \(g_D\le g\). Greedily subtract copies of \(g_D,g_{D-1},\ldots,g_4\), then use a fixed flag torus for the residual genus below the constant \(g_4\). For each \(s\) the number of copies at scale \(s\) is at most \(g_{s+1}/g_s=O(s^2)\), since the remainder before that stage is below \(g_{s+1}\); the bound follows from (3) and \((1+2/(2s+1))^{s-1}\le e\). Consequently the connected-sum triangulation has \(O(D^3)n_D+O(1)\) vertices. From \(n_D\le\sqrt{g_D}\exp(O(D))\), \(g_D\le g\) and \(D=O(\log g/\log\log g)\), this proves (1) for orientable surfaces. Any nonorientable genus \(h\) is a sum of \(\lfloor(h-1)/2\rfloor\) handles and one or two crosscaps. Attach fixed flag projective-plane pieces by the same operation, proving (1) for both topological types.

Finally, in a flag triangulated closed connected surface the only graph triangles are faces; their number is \(2e/3=O(n^2)\), and each edge lies in exactly two. Making the graph triangle-free requires at least \(e/3\) edge deletions. The triangle-removal lemma implies \(e=o(n^2)\); Euler then gives \(h=2-n+e/3=o(n^2)\). This supplies the lower assertion and the exact exponent, and is the known clean-triangulation obstruction, not a new lower bound.
