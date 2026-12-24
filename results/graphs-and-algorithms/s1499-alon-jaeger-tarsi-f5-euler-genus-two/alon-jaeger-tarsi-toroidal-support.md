# Alon–Jaeger–Tarsi over F5 for every toroidal support

Research draft, December 18, 2026. Scope: no assumption on the individual row/column weights or degrees, and no bound on matrix order. No claim for nontoroidal support.

**Theorem.** Let \(A\in\mathrm{GL}_n(\mathbb F_5)\). If the simple bipartite graph of nonzero entries of \(A\) embeds in the orientable torus (including planar embeddings), then there is \(x\in(\mathbb F_5^*)^n\) with \(Ax\in(\mathbb F_5^*)^n\).

The [Alon–Tarsi problem](https://doi.org/10.1007/BF02125351) was first posed in 1981; the 1989 paper proves proper prime powers. [Akbari–Hassani Monfared–Jamaali–Khanmohammadi–Kiani, 2010, Thm. 15 p. 485](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FFA3A1AB10AC912D06BDDCCB9B4A754D/S0004972710001619a.pdf/div-class-title-on-the-existence-of-nowhere-zero-vectors-for-linear-transformations-div.pdf#page=6) prove the sparse-column result with at most \(p-2\) entries over \(\mathbb F_p\), even without row independence when there are no zero rows. At equality \(p-1\) they assert only that some input (zero coordinates allowed) has nowhere-zero output. The [Nagy–Pach large-prime result](https://ems.press/journals/jems/articles/14298707), with the [Nagy–Pach–Tomon Appendix C supplement](https://cs.bme.hu/~ppp/publications/Coset_covers.pdf#page=23), covers all primes \(p\ge67\). [Zeng–Liu–Ratnavelu, 2026 preprint, Thm. 1.1](https://www.preprints.org/manuscript/202608.1194) give the permanent-rank boundary \(n\le 2^{p-2}\), not the unbounded-order setting here. Targeted primary-title/topological-sparsity queries and direct public code search in 1337isnot1337/solved-conjectures did not locate the toroidal result.

## 1. A minimal counterexample has exactly four neighbors at every vertex

Choose a toroidal counterexample of least order. Its support is connected: permuting by bipartite components gives diagonal rectangular blocks, each of which must be square invertible by independence of both the rows and columns; a bad block could be used alone.

We repeatedly use the following operation. Delete one or two variables and delete all rows incident to them. The remaining rows are independent on the remaining variables, because they were already zero on the deleted variables. Complete these rows to a square invertible matrix of smaller order using coordinate rows, which add only pendant vertices. Minimality gives a nonzero assignment to the surviving variables satisfying every retained row. We can also insert any additional row independent modulo the retained span before completing, provided the support remains toroidal. The empty assignment is allowed if no variables remain.

Each column has at least four nonzeros, since with at most three incident rows the above assignment leaves at most three forbidden values for the deleted variable. The toroidal bipartite Euler bound \(|E|\le2|V|=4n\) now forces every column to have degree four. For this bound one can take the induced cellular embedding after capping the boundary of the regular neighborhood of the connected support. The capped orientable surface has genus at most one. A face has even length, and length two in the simple graph would require immediate return along the same edge at both endpoints, hence an isolated edge component in the rotation system. This is impossible with column degrees at least four. Euler therefore shows, moreover, that genus is exactly one and all facial walks have length four.

Fix a column \(i\) and let \(J_i\) be its four incident rows. Normalize their forms as \(A_j/a_{ji}=x_i+\ell_j\), \(j\in J_i\). For every assignment of the other nonzero coordinates for which all unincident rows are nonzero, the four values \(-\ell_j\) must be all of \(\mathbb F_5^*\), since otherwise one extends to \(x_i\). In particular \(S_i=\sum_{j\in J_i}\ell_j\) is zero on every such assignment. If \(S_i\) were independent of the unincident rows, insert \(S_i\) as a new row in the smaller problem. The support of this smaller system is toroidal: contracting the star of \(i\) in the original graph merges \(i\) and the four incident rows into one new row vertex, and the support of \(S_i\) is a subset of its remaining neighbors. Delete any unused or repeated edges. This would produce an assignment with \(S_i\ne0\), impossible.

Thus \(S_i\) is in the span of the unincident rows. As
\[
  \sum_{j\in J_i} a_{ji}^{-1}A_j=-e_i^{\mathsf T}+S_i,
\]
the unique expansion of \(e_i^{\mathsf T}\) in the row basis gives
\[
       a_{ji}(A^{-1})_{ij}=-1\qquad (a_{ji}\ne0).
\]
Taking the diagonal of \(AA^{-1}\), each **row** degree is congruent to \(4\) modulo \(5\). With exactly \(4n\) edges, each is therefore four. The quadrilateral face boundaries are simple: in a simple bipartite graph a nonsimple walk of length four must immediately retrace some edge, which a facial walk at a degree-four vertex does not do.

## 2. Two-column restrictions force an alternating face ratio

For two columns \(u,v\) let \(s\) be the number of rows incident to both. Strip their incident rows, as above, and assign the surviving variables. For each of \(u,v\) the \(4-s\) private constraints leave sets \(U,V\subset\mathbb F_5^*\) of sizes at least \(s\). Every shared row rules out the graph of an invertible affine map \(V\to\mathbb F_5\) in the grid \(U\times V\). Since these \(s\) matchings cover the grid in a counterexample, for \(s\ge2\) one must have \(|U|=|V|=s\), and every shared map has to biject \(V\) onto \(U\), with all the matchings disjoint.

If \(s=3\), the complementary two-point sets in \(\mathbb F_5\) leave at most two possible affine bijections, not three. If \(s=4\), we can first demand that one shared row's projected constant term be nonzero in the stripped problem. Indeed the projections of *all* rows span the \(n-2\) remaining variables, while the \(n-4\) retained rows are independent, so some shared projected row is independent of them. Appending it preserves the support genus by deletion alone, and the smaller invertible completion gives the required assignment. But the four shared maps must now permute \(\mathbb F_5^*\), so each maps \(0\) to \(0\) and has zero offset, a contradiction.

Thus every pair of columns shares at most two rows. If it shares two rows \(r,r'\), their maps from the same two-point set onto the same two-point set are the two different bijections, whose slopes are opposite. Consequently
\[
       \frac{a_{r u}a_{r'v}}{a_{r v}a_{r'u}}=-1. \tag{1}
\]
This applies to every facial square.

## 3. Flat square quotient and gauge

Put a Euclidean unit square on every face in the cellular torus. Every vertex is incident to four right-angle corners, so this gives a locally Euclidean flat metric (also across edges). The complete simply connected universal cover develops isometrically onto \(\mathbb R^2\): the flat coordinate development is a local isometry and completeness makes it a covering of the plane, hence an isometry. Starting from one square, crossing its edges develops the tiling as the ordinary integer square lattice. The deck maps are orientation-preserving Euclidean isometries and act freely, so nonidentity deck maps are translations; they preserve the column/row bipartition. In the diagonal coordinates \(((x+y)/2,(x-y)/2)\), choose the origin in the column class. Then **columns are the integer grid vertices** and **rows are the unit-square centers** adjoining their four corners. The deck group is a rank-two translation lattice \(L\subset\mathbb Z^2\).

On this lifted incidence graph, assign reference coefficients \(b_{rv}=1\) on SW, SE, NW corners at every row \(r\), and \(b_{rv}=-1\) on NE. For any face in the original incidence tiling, its two rows are neighboring unit squares in the diagonal coordinates and its two columns their shared side. Exactly one of the two coefficients on that side is the negative NE coefficient, or equivalently the alternating ratio is \(-1\). It follows from (1) that the multiplicative oriented edge ratios \(a_{rv}/b_{rv}\) have trivial product around every original face (use inverses when traversing the reverse edge). The tiling is simply connected, so path products yield factors \(a_{rv}/b_{rv}=\alpha_r\beta_v\) with all factors nonzero. By translation invariance of both \(a,b\), for each \(z\in L\) the ratios \(\alpha_{r+z}/\alpha_r\) and \(\beta_{v+z}/\beta_v\) are reciprocal constants, using connectivity. Write the latter as \(\chi(z)\); composition of translations shows that \(\chi:L\to\mathbb F_5^*\) is a character.

It remains to find an everywhere nonzero \(f\) on \(\mathbb Z^2\) satisfying \(f(v+z)=\chi(z)f(v)\) and
\[
 f(i,j)+f(i+1,j)+f(i,j+1)-f(i+1,j+1)\ne0. \tag{2}
\]
Then \(f(v)/\beta_v\) descends to the desired vector, since each original row output is \(\alpha_r\) times (2).

Write \(L=\langle(a,0),(b,c)\rangle\) in Hermite form with \(a,c\ge1\), \(0\le b<a\), and let \(k=\chi(a,0),\,\ell=\chi(b,c)\). In the counterexample, \(a\ge3\). If \(a=1\), two corners of one square are identified, impossible in the lift of a degree-four vertex in a simple graph. If \(a=2,c\ge2\), the columns \((0,0),(1,0)\) share the four distinct square centers with SW corners in \(\{-1,0\}^2\) modulo \(L\), contrary to §2. If \(a=2,c=1\), then \(b=0\) or \(1\) identifies distinct corners in a square directly.

Take \(X_{i+a}=kX_i\) and repeat \(f(i,j)=X_i\) on \(j=0,\dots,c-1\), extending by the required character. Away from the vertical seam (2) equals \(2X_i\), and at the seam it equals
\[
       X_i+X_{i+1}+\ell(X_{i-b}-X_{i-b+1}). \tag{3}
\]
The next section gives \(X_i\ne0\) with (3) nonzero for every \(i\), for all \(a\ge3\) and all \((b,k,\ell)\); the tested period never depends on \(c\).

## 4. The one-dimensional twisted seam

A **jump** at \(j\) means \(X_{j+1}/X_j=r\ne1\), with jump positions modulo \(a\). Prescribing their ratios with product \(k\) defines \(X\) uniquely with \(X_0=1\). When original jumps and their translates by \(b\) are disjoint, (3) need only be checked as follows:
- At an original jump of ratio \(r\), require \(r\ne-1\).
- At the translate \(j+b\) of a jump \(j\) of ratio \(r\), require
\[
       X_{j+b}/X_j\ne\ell(r-1)/2.
\]
The left-hand ratio is the product of the jumps in \([j,j+b)\) on the extended integer line.
Everywhere else (3) is \(2X_i\).

The seam lemma is independent of \(c\). To reflect \(b>a/2\), view it as a two-dimensional stencil with *one* strip row (\(c=1\)). For \(g(i,j)=(-1)^j f(-i,j)\), the stencil of \(g\) at \((i,j)\) is \((-1)^j\) times that of \(f\) at \((-i-1,j)\). Its new parameters are \((a,a-b,k^{-1},-\ell/k)\): the preimage of the second lattice generator is \((b-a,1)\). Thus it suffices to prove the lemma when \(b\le a/2\).

If \(b=0\), the only prohibited ratios \(r=X_{i+1}/X_i\) for \((3)/X_i=1+r+\ell-r\ell\) are \(r=2\) with \(\ell=3\), or \(r=3\) with \(\ell=2\). A single ratio \(k\) works unless that pair is prohibited; there use two jumps of ratios \(k^{-1},-1\), whose product is \(k\).

For \(a\ge9\) and \(1\le b\le a/2\), use the following constructions.

**(i) One jump.** Set \(X_0=\cdots=X_{a-1}=1\). At \(a-1\) equation (3) is \(1+k\); at \(b-1\) it is \(2+\ell(k^{-1}-1)\), and elsewhere it is 2. These fail only when \(k=4\) or \((k,\ell)=(2,4),(3,3)\).

**(ii) \(k=4\).** Use ratios \(r,r\) at \(t-1,a-1\), where \(r\in\{2,3\}\), so \(r^2=4\). Then \(X_i=1\) before \(t\) and \(r\) thereafter.
- If \(b\ge2\) and \(\ell\in\{1,2\}\), take \(t=1,r=2\). Jumps are disjoint from translates; the two forbidden \(\ell\)'s are \(2r/(1-r/4)=3\) and \(2r/(r-1)=4\).
- If \(a\ge2b+2\), take \(t=b+1\), strictly between \(b\) and \(a-b\). The two forbidden values are \(2/(1-r/4)\) and \(2r/(r-1)\): both are 4 for \(r=2\), both 3 for \(r=3\). Choose the suitable \(r\). This also covers \(b=1\), since \(a\ge9\).
- For \(a=2b\) take \(t=b,r=2\). The two coincident-jump stencil values are \(1+r+\ell(r/4-1)=3+2\ell\) and \(r+4+\ell(1-r)=1-\ell\). Both are nonzero for the remaining \(\ell\in\{3,4\}\).
- For \(a=2b+1\) take \(t=b\). The coincident stencil \(1+r+\ell(r/4-1)\) excludes just \(\ell=1\) for either \(r\), and the other original jump and the other translated jump have the respective tests \(r\ne-1\) and \(\ell\ne2r/(r-1)\). Thus \(r=2\) works for \(\ell=3\), and \(r=3\) for \(\ell=4\).

**(iii) \((k,\ell)=(2,4),(3,3)\).** For \(b=1\) or 2, put three ratios \(k^{-1}\) at \(0,b+1,2(b+1)\). Their product is \(k\) and all cyclic gaps are strictly larger than \(b\), since \(a\ge9\). Every translated-jump test then has left side \(k^{-1}\) and prohibited value \(\ell(k^{-1}-1)/2=4\), so works.

For \(b\ge3\), place ratios \(k,k,k^{-1}\) in cyclic order with successive gaps initially \(g_1=g_2=b-1\), \(g_3=a-2b+2\). If \(g_3=b\), decrease \(g_1\) by one and increase \(g_3\) by one (this implies \(a=3b-2\), so \(a\ge9\) gives \(b\ge4\)). In either case \(0<g_1,g_2<b\), no single gap is \(b\), and every sum of two gaps is greater than \(b\). Thus jumps and their translates are disjoint. From each of the first two jumps the forward window of length \(b\) includes exactly itself and its next jump: the product is \(k^2=4\) or 1, neither the prohibited \(\ell(k-1)/2=k\). From the last jump the possible products are \(k^{-1},1,k\), none equal to the prohibited 4. This completes the unbounded-\(a\) proof.

The remaining finite \(3\le a\le8\) are covered by the standalone exact Python loop below. It checks all 528 tuples \((a,b,k,\ell)\) without reflection reduction, fixing \(X_0=1\) by homogeneity. This small seam check does not use a finite classification of AJT matrices. The above contradiction proves the theorem.

```python
from itertools import product

T = (1, 2, 3, 4)

def works(x, b, k, ell):
    a = len(x)
    def X(i):
        q, j = divmod(i, a)
        return x[j] * pow(k, q, 5) % 5
    return all((X(i) + X(i+1) + ell*(X(i-b)-X(i-b+1))) % 5
               for i in range(a))

checked = 0
for a in range(3, 9):
    for b, k, ell in product(range(a), T, T):
        assert any(works((1,) + tail, b, k, ell)
                   for tail in product(T, repeat=a-1)), (a, b, k, ell)
        checked += 1
assert checked == 528
print("PASS", checked)
```

## 5. Separate unrestricted minimality observation

The following does **not** assume or prove that arbitrary sparse matrices are reducible within their sparsity class. For any prime \(p\ge5\), a least-order counterexample over \(\mathbb F_p\), if one exists, has at least \(p\) nonzeros in each column of both \(A\) and \(A^{-1}\).

Indeed, strip one column and its incident rows as before, now using minimality among *all* invertible matrices. Degree at most \(p-2\) extends greedily. If the degree is \(p-1\), the \(p-1\) normalized projected forms \(\ell_j\) must take all values of \(\mathbb F_p^*\) on every survivor assignment. Their classes modulo the unincident-row span span a dimension-\((p-2)\) quotient, since the projection of the original row basis spans the entire space of remaining forms. Choose \(p-2\) independent classes by omitting one form. For the vector \(v\) of their values, \(\sum v=-u\) where \(u\) is the omitted nonzero value. Since \(p\) is odd, \(-u\) is among the entries of \(v\). Hence some coordinate of \((I-J)v\) is zero, where \(J\) is the all-ones \((p-2)\)-by-\((p-2)\) matrix. But \(I-J\) is invertible, with determinant \(1-(p-2)=3\) in \(\mathbb F_p\), so these new forms complete the retained rows to an invertible smaller matrix. Minimality contradicts the zero coordinate. Apply the same result to \(A^{-1}\), which is bad precisely when \(A\) is bad.
