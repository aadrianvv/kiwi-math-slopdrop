# Bulavka–Nevo–Peled Problem 6.4 and Delaunay surface shifting in every characteristic

**Result.** Both specific triangulations in Bulavka–Nevo–Peled's Figure 1(2–3), of the torus and the real projective plane, have homology-lex-segment exterior algebraic shifts over every field. Consequently, in their random Delaunay model on any fixed closed connected Riemannian surface, a single event of probability \(1-O(e^{-cn})\) guarantees the homology-lex-segment exterior shift simultaneously over every field. The only possible change between fields in that formula is between characteristic two and the other characteristics for a nonorientable surface.

**Source and scope.** This is the literal Problem 6.4 of Bulavka, Nevo and Peled, *The typical algebraic shifting of a surface*, [September 2025 preprint, p. 13](https://arxiv.org/pdf/2509.26525v1#page=13), and [SoCG 2026, p. 25:14](https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/LIPIcs.SoCG.2026.25/LIPIcs.SoCG.2026.25.pdf#page=14). The two inputs are shown in [their published Figure 1, p. 25:5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/LIPIcs.SoCG.2026.25/LIPIcs.SoCG.2026.25.pdf#page=5). [Keehn–Nevo](https://arxiv.org/abs/2405.12758) treat the small-genus shift classifications in characteristic zero. Bulavka–Nevo–Peled already proved the geometric universality theorem and Delaunay concentration in the characteristics covered in their paper, and explicitly left extension beyond characteristics zero and two to their Corollary 2.3; see the paragraph immediately before Problem 6.4. The new input is the integral all-prime fixtures and a common all-characteristic seed. No claim is made for uniform random abstract triangulations or that a single barycentric subdivision always suffices (their separate conjectures).

## 1. Shift and rank criteria

The exterior shift used throughout is the authors' lexicographic one. For a complex \(L\) on \([n]\), let \(f_i\) be a generic vector basis, written in the vertex basis. List all \(j\)-subsets \(A\) in lexicographic order and greedily choose independent \(f_A:=\bigwedge_{a\in A}f_a\) in the exterior face ring, i.e. after discarding all coordinates not corresponding to \(j\)-faces of \(L\). Thus the row for an existing face \(F\) and column \(A\) is the corresponding coefficient \(\det(f_i(v))_{i\in A,v\in F}\). Generic rank lower bounds follow from any specialized minor nonzero in the field, whether or not its specialized basis matrix is invertible: the invertible matrices form a nonempty Zariski-open subset, and a nonzero polynomial is nonzero generically there. Over finite fields we use a purely transcendental extension. Shifting preserves face counts and homology dimensions and yields a shifted complex, as in the original article §2.1.

For a graph on \(n\) vertices let \(r_d\), for \(d\le n\), be the rank of the hyperconnectivity matrix with edge forms \(p_u^{\mathsf T}w_v-p_v^{\mathsf T}w_u\), over the generic vector assignment \(p_v\in k^d\), where \(w_v\in k^d\) are the unknowns. This is the rank of the prefix of edge columns with minimum index at most \(d\), since those columns span the image of \(\operatorname{span}(f_1,\dots,f_d)\wedge k^n\). The maximal possible rank is \(dn-\binom{d+1}{2}\), since \(w_v=S p_v\) for any symmetric \(S\) gives \(\binom{d+1}2\) independent kernel vectors when the \(p_v\) span. When the bound is met these motions exhaust the kernel, over every characteristic.

Let \(a\) be the generic rank of the signed-triangle-area derivative at points \(q_v=(x_v,y_v)\). This is the rank of the lex prefix of the triangle columns \(\{1,i,j\}\) with \(i=2,3\): put \(f_1=\mathbf 1,f_2=x,f_3=y\); the span of derivatives of \(\mathbf 1\wedge x\wedge y\) is the span of \(\mathbf 1\wedge x\wedge h\) and \(\mathbf 1\wedge y\wedge h\) for all \(h\). A generic \(f_1\) has all coordinates nonzero and can be transformed to \(\mathbf 1\) by diagonal scaling of vertex coordinates, which does not affect prefix rank. The prefix has \(2n-5\) columns, the maximum rank. At equality the kernel consists exactly of the velocities \(w_v=Aq_v+b\) with \(\operatorname{tr}A=0\): these give five independent motions and are always in the kernel. These rank descriptions agree with the classical hyperconnectivity criterion and [Bulavka–Nevo–Peled's area-rigidity criterion](https://arxiv.org/abs/2211.00574).

Let \(g=2-\chi(L)\) be the Euler genus when \(L\) is a closed connected surface, \(n\ge4+3g\), and \(\varepsilon=\beta_2(L;k)\). If
\[
r_3=3n-6,\qquad r_4=f_1(L),\qquad a=2n-5,                     \tag{1}
\]
then the exterior shift has edges all \(\{i,j\}\) with \(i<j,i\le3\), then \(\{4,j\}\) with \(5\le j\le4+3g\). This follows from the first two rank statements, shiftedness and \(f_1(L)=3n-6+3g\). In particular there is no edge with both endpoints at least five. Its triangles start with all \(\{1,2,j\}\) for \(3\le j\le n\) and \(\{1,3,j\}\) for \(4\le j\le n\). Any additional triangle containing 1 must be of the form \(\{1,4,j\}\). For a shifted two-complex, the number of triangles not containing 1 is exactly \(\beta_2\): the triangle boundaries of triangles containing 1 are independent by their unique opposite edges, and each other triangle boundary is in their span because shifting supplies its three cone triangles. If \(\varepsilon=1\), the unique triangle not containing 1 is therefore \(\{2,3,4\}\) by shiftedness; if \(\varepsilon=0\), there is none. Counting the \(2n-4+2g\) triangles shows the additional 1-containing triangles are \(\{1,4,j\}\) for \(5\le j\le5+2g-\varepsilon\), with an empty range allowed. These are precisely their homology-lex-segment formulas (2)–(3), with \(\varepsilon=1\) for orientable surfaces or characteristic two and zero otherwise.

## 2. The integral fixtures

Order the rows by the following transcriptions of Figure 1; the character \(a\) in the torus list denotes vertex 10:
\[
\begin{array}{ll}
T:&137,\ 34a,\ 47a,\ 36a,\ 67a,\ 167,\ 123,\ 238,\ 368,\ 258,\ 568,\ 569,\ 169,\ 149,\ 459,\ 257,\ 357,\ 345,\ 124,\ 247,\\
P:&137,\ 157,\ 125,\ 347,\ 457,\ 234,\ 246,\ 456,\ 356,\ 235,\ 126,\ 136.
\end{array}
\]
Both graphs have \(f_1=4n-10\), and are 4-degenerate: deletion orders \(8,9,10,6,1,2,3,4,5,7\) and \(7,1,2,3,4,5,6\) respectively have residual degrees \(4,4,4,4,4,4,3,2,1,0\) and \(4,4,4,3,2,1,0\). In a row dependence of the \(d=4\) hyperconnectivity matrix, the variable at the first deleted vertex forces all coefficients on its incident edges to vanish, since at most four generic neighbor vectors are independent. Repeat. Hence \(r_4=4n-10\), the full rank of that prefix. All the first \(3n-6\) columns are then independent too, so \(r_3=3n-6\).

For triangles, supply a 0/1 specialized matrix by listing the row masks of \(f_1,\ldots,f_n\), with bit \(v-1\) indicating vertex \(v\). For \(T\) use \((1023,12,116,169,16,32,64,128,256,512)\); for \(P\) use \((127,11,17,97,38,99,1)\). The column list is \((1,i,j)\) in lex order. Here are five integer determinants, with row indices starting at zero:
\[
\begin{array}{c|c|c|r}
&\text{first columns}&\text{rows omitted}&\text{determinant}\\ \hline
T&19&19&-1\\
P&12&\varnothing&-2\\
P&11&11&-1\\
T&15&5,11,15,18,19&-1\\
P&9&6,10,11&1 .
\end{array}
\]
In each case the row list is exactly the complement of the omitted indices and is left in order. The first three determinants certify the entire required triangle prefixes (for \(P\), use 12 in odd characteristic or zero, 11 in characteristic two). The last two give (1)'s area rank after deleting any subset of the listed triangles; they will be useful in the connected sums. In particular we may choose two designated triangles \(569,124\) for \(T\), and \(246,126\) for \(P\).

Here is a standalone check, using only small integer determinants with Bareiss elimination, not a prime cutoff.

~~~javascript
const T = "137 34a 47a 36a 67a 167 123 238 368 258 568 569 169 149 459 257 357 345 124 247";
const P = "137 157 125 347 457 234 246 456 356 235 126 136";
const tm = [1023,12,116,169,16,32,64,128,256,512];
const pm = [127,11,17,97,38,99,1];
function det3(a,b,c) {
  return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
       + a[2]*(b[0]*c[1]-b[1]*c[0]);
}
function det(A) {
  let prev=1n, sign=1n, n=A.length;
  for (let i=0;i<n-1;i++) {
    let r=i; while (r<n && A[r][i]===0n) r++;
    if (r===n) return 0n;
    if (r!==i) { [A[r],A[i]]=[A[i],A[r]]; sign=-sign; }
    let p=A[i][i];
    for (let j=i+1;j<n;j++) {
      for (let k=i+1;k<n;k++) {
        let v=p*A[j][k]-A[j][i]*A[i][k];
        if (v%prev!==0n) throw Error("nonexact elimination");
        A[j][k]=v/prev;
      }
      A[j][i]=0n;
    }
    prev=p;
  }
  return sign*A[n-1][n-1];
}
function minor(facets, masks, columns, omit) {
  let B=[], n=masks.length;
  for (let i=2;i<n;i++) for (let j=i+1;j<=n;j++) B.push([1,i,j]);
  const faces=facets.split(" ").map(s=>[...s].map(v=>parseInt(v,16)));
  const A=faces.filter((_,i)=>!omit.includes(i)).map(F=>B.slice(0,columns)
    .map(C=>BigInt(det3(...C.map(i=>F.map(v=>(masks[i-1]>>(v-1))&1))))));
  if (A.length!==columns) throw Error("nonsquare");
  return det(A);
}
const got = [minor(T,tm,19,[19]), minor(P,pm,12,[]), minor(P,pm,11,[11]),
             minor(T,tm,15,[5,11,15,18,19]), minor(P,pm,9,[6,10,11])];
const want = [-1n,-2n,-1n,-1n,1n];
if (got.some((x,i)=>x!==want[i])) throw Error(String(got));
~~~

## 3. Simultaneous all-characteristic Delaunay consequence

For a fixed surface, the same triangulation can be chosen to satisfy (1) over every field. The sphere seed is the tetrahedral boundary: all graph columns are independent, and any three of its triangle area forms are independent for generic plane positions (start with one face, then the new vertex gives two independent rows via two edges of the first face). For positive orientable genus take a chain connected sum of copies of \(T\), and for nonorientable genus a chain of copies of \(P\), using the two designated triangles at each interior summand. All such sums are along three identified vertices and the identified face is removed. Since the summands come from disjoint vertex sets before gluing, the resulting complexes are the usual connected sums; the second designated triangle is still a face after the first gluing, even in \(P\) where the two triangles have shared vertices. The resulting order satisfies \(n\ge4+3g\).

For area rank, first delete all designated triangles to be used in a piece. The integral minors give maximal area rank even after these deletions. The only area-preserving infinitesimal motion of each piece is consequently affine with trace zero. Adjacent motions agree at three shared generic noncollinear points, so they coincide as affine maps. The resulting surface has maximal area rank. For \(r_3\) the argument is the same with symmetric \(3\times3\) motions, since the three common \(p_v\)'s span \(k^3\). For \(r_4\), the two edge-form row spans in each gluing have intersection supported on the three common vertices and orthogonal to the restrictions of all symmetric \(4\times4\) motions. That space of supported rows has dimension three: the restriction of symmetric motions to three independent vectors has dimension \(10-1=9\) inside a 12-dimensional velocity space. Indeed a symmetric bilinear form vanishing on those three directions in one slot descends to the one-dimensional quotient, with one parameter. The three shared edge forms are independent, hence span this entire intersection. The rank on the union of graphs is thus its number of edges. Edges of the glued triangle are retained in the 1-skeleton. Induct along the chain.

The same three criteria survive a vertex split, the inverse of an edge contraction preserving the triangulated closed surface. To see it, specialize the split positions of \(x,y\) to their merged position \(v\). The edge \(xy\) has two incident triangles, with third vertices \(b,c\), and these are its only common neighbors; otherwise the contraction loses more edges than the three dictated by Euler's formula. Using the relative velocity \(w_x-w_y\), the row on \(xy\) and the differences of the two pairs of rows on \(xb,yb\) and \(xc,yc\) give three pure relative-coordinate forms, with vectors \(p_v,p_b,p_c\) independent. On equal velocities the other rows project onto all old rows. Thus \(r_d\) increases by at least three for \(d=3,4\), exactly the needed increase. For area rank, the derivative rows on the two collapsed triangles give the independent pure relative-coordinate forms \(\det(w_x-w_y,q_b-q_v)\), \(\det(w_x-w_y,q_c-q_v)\), up to signs, and the other rows project onto all old rows. Hence \(a\) increases by at least two, as required. The specialization and rank arguments work in all characteristics and keep the generic definition of each rank. In particular this gives the needed all-field case of the vertex-split transfer without importing a characteristic from a rigidity citation.

Apply the authors' **geometric** Theorem 1.1 to this one seed triangulation of the given Riemannian surface. On the event that the sampled points are sufficiently dense and locally in general position, their Delaunay triangulation contracts to the seed through surface triangulations. Reading the contractions backward, (1) holds over every field. General position has probability one; a fixed finite cover by smaller positive-area balls bounds failure of the required density by \(C e^{-cn}\), as in their Lemma 4.1. Thus the lex-segment formulas hold simultaneously with the asserted probability, with dependence on the field only through \(\varepsilon\).
