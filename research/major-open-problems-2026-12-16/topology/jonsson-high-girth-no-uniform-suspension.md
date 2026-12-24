# Jonsson’s uniform suspension question has a negative answer for every girth at least five

## 1. Statement and source

Use finite simple graphs, with girth \(+\infty\) for a forest. Write \(I(G)\) for the independence complex. For each integer \(i\ge0\) and each \(g\ge5\), every nonzero group \(\widetilde H_i(I(G);\mathbb Z)\) for a graph \(G\) of girth at least \(g\) occurs in the same degree for such a graph on at most \(2(i+1)^2\) vertices and with maximum degree at most \(i+1\). In particular, for fixed \(i\) there are finitely many possible integral homology groups in that degree, and every field Betti number satisfies
\[
 \widetilde\beta_i(I(G))\le \binom{2(i+1)^2}{i+1}
 \le (2e(i+1))^{i+1}. \tag{1}
\]
This is finiteness in a single homological degree, not finiteness of homotopy types.

In [Jakob Jonsson, *On the Topology of Independence Complexes of Triangle-Free Graphs*, 21 February 2011, p. 2 after Theorem 2](https://people.kth.se/~jakobj/doc/preprints/indbip.pdf#page=2), Theorem 2 proves that for each finite simplicial complex \(\Gamma\) and each \(g\ge3\), *some* iterated suspension of \(\Gamma\) is homotopy equivalent to \(I(G)\) for \(G\) of girth at least \(g\). Jonsson specifically asks whether, for fixed \(g\ge5\), there is a single upper bound \(K(g)\) for the minimum number of suspensions, independent of \(\Gamma\). The answer is **no for every \(g\ge5\)**. In fact a wedge of \(m\) circles needs \(\Omega(\log m/\log\log m)\) suspensions, uniformly in \(g\ge5\). This does not compute the exact minimum on each complex. Jonsson’s note explicitly credits Nagel and Reiner for the earlier bipartite realization. Nothing about bare realizability or torsion in unrestricted triangle-free graphs is claimed new here.

We use augmented simplicial homology: \(I(\varnothing)=\{\varnothing\}\), with \(\widetilde H_{-1}=\mathbb Z\); a complex with a vertex has \(\widetilde H_{-1}=0\). The arguments work over any coefficient ring, though the finiteness assertion is for integral isomorphism types.

## 2. The star intersection in girth at least five

For a vertex \(x\), let \({\rm st}(x)=\{\sigma\in I(G):\sigma\cup\{x\}\in I(G)\}\). Choose \(v\) of degree \(k>0\) in a triangle-free graph. Its neighbor set is independent, and
\[
 I(G)=A\cup B,\qquad A={\rm st}(v),\quad B=\bigcup_{u\in N(v)}{\rm st}(u).
\]
Indeed an independent set missing \(A\) contains a neighbor of \(v\). The first piece is a cone. Every nonempty intersection of the stars in the second piece is the star of the corresponding independent subset of \(N(v)\), hence a nonempty cone. The nerve is a simplex and \(B\) is contractible. This is the standard [Barmak star-cluster decomposition, Adv. Math. 241 (2013), Theorem 3.6, journal pp. 38–39](https://www.ancefn.org.ar/user/FILES/PREMIOS/2019/Barmak2013.pdf#page=6) (numbered 3.5 in his earlier preprint). In particular augmented Mayer–Vietoris gives \(\widetilde H_i(I(G))\cong\widetilde H_{i-1}(A\cap B)\) for \(i\ge0\), also when the intersection has no vertices.

Now let \(G\) also be \(C_4\)-free, set \(H=G-N[v]\) and put \(D_u=N(u)\setminus\{v\}\subseteq V(H)\) for \(u\in N(v)\). Triangle-freeness ensures this inclusion. The sets \(D_u\) are pairwise disjoint: a common vertex \(x\) for distinct \(u,w\) would give the cycle \(v,u,x,w,v\). A face of \(A\cap B\) cannot contain \(v\) or a neighbor of \(v\); membership in the star of a particular \(u\in N(v)\) is then exactly avoidance of \(D_u\). Consequently
\[
 A\cap B=\{\sigma\in I(H):\sigma\cap D_u=\varnothing\text{ for at least one }u\in N(v)\}.
\]
Every face of \(I(H)\) with at most \(k-1\) vertices belongs to this intersection. Thus if \(k\ge i+2\), the augmented chain groups and boundaries determining \(\widetilde H_{i-1}\) agree, since only faces with at most \(i+1\) vertices are needed. We obtain the decisive shift:
\[
 \widetilde H_i(I(G))\cong
 \widetilde H_{i-1}\bigl(I(G-N[v])\bigr)
 \qquad\text{if }\deg(v)\ge i+2. \tag{2}
\]

## 3. Bounded degree and a finite witness

Here is the standard edge-explosion argument, included to fix the exact constant and the integral convention. It is of the type introduced in [Meshulam, *Domination numbers and homology*, JCTA (2003)](https://doi.org/10.1016/S0097-3165(03)00045-1); compare the explicit deletion/explosion game in [Aharoni–Holzman–Howard–Sprüssel, §3](https://raharoni.net.technion.ac.il/files/2012/06/coisr_may17.pdf#page=3).

For any graph \(F\) of maximum degree at most \(\Delta\ge1\) and \(j\ge-1\),
\[
 |V(F)|>2\Delta(j+1)\quad\Longrightarrow\quad
 \widetilde H_j(I(F))=0. \tag{3}
\]
To see this, for an edge \(e=xy\) let \(F'=F-(N_F[x]\cup N_F[y])\). In the relative chain complex for \(I(F)\subset I(F-e)\), the added faces are precisely \(\{x,y\}\cup\tau\), \(\tau\in I(F')\). Order the two marked vertices first in these generators. The relative boundary terms deleting them vanish, and the remaining signs give the augmented chains of \(I(F')\) shifted by two. Therefore the reduced long exact sequence proves vanishing in degree \(j\) for \(I(F)\) as soon as \(\widetilde H_j(I(F-e))\) and \(\widetilde H_{j-1}(I(F'))\) vanish. Prove (3) by induction on the number of edges, simultaneously for all \(j\ge-1\). The case \(j=-1\) holds because under (3) there is a vertex. The edgeless nonempty graph gives a simplex. For \(j\ge0\), both smaller graphs have fewer edges, the deletion \(F-e\) keeps the number of vertices, and the explosion \(F'\) loses at most \(2\Delta\) vertices: \(x,y\) belong to both closed neighborhoods. Thus \(|V(F')|>2\Delta j\) and the induction applies to both terms. This proves (3).

Suppose \(\widetilde H_i(I(G))\ne0\). Repeatedly use (2) at a vertex of maximum degree while the current homological degree \(j\ge0\) and the maximum degree is at least \(j+2\). The graph stays induced in \(G\), and each shift preserves the nonzero group. At termination, if \(j=-1\), the graph must be empty. If \(j\ge0\), its maximum degree is at most \(j+1\), and (3) with \(\Delta=j+1\) gives at most \(2(j+1)^2\) vertices. In either case take the terminal graph and adjoin \(i-j\) disjoint edges. The independence complex of a disjoint union is the join, and one edge contributes \(S^0\), hence each edge increases the homological degree by one. This also works for the empty graph under the augmented convention. The resulting graph still has girth at least \(g\); its maximum degree is at most \(i+1\), and its vertex count is at most
\[
 2(j+1)^2+2(i-j)\le 2(i+1)^2\qquad(-1\le j\le i).
\]
This gives the finite list of witnesses, together with the zero group. The rank over any field is bounded by the number of \(i\)-simplices of its corresponding finite witness, proving (1).

## 4. No bounded number of suspensions

For \(m\ge1\), let \(\Gamma_m\) be a finite simplicial wedge of \(m\) circles. Its \(k\)-fold suspension has \(\widetilde\beta_{k+1}=m\). If it is homotopy equivalent to \(I(G)\) with girth \(g\ge5\), applying (1) at \(i=k+1\) gives
\[
 m\le (2e(k+2))^{k+2}.
\]
This inequality implies \(k=\Omega(\log m/\log\log m)\): letting \(L=\log m\), either \(k+2\ge L\) or \(\log(2e(k+2))\le2\log L\) once \(L\) is large. In the latter case \(k+2\ge L/(2\log L)\). Either way the minimum tends to infinity with \(m\), for all \(g\ge5\). The result thus addresses the explicitly posed uniform-bound question, not the already known existence of a finite suspension count.

**Priority check.** The identified ingredients have distinct scope. Barmak’s exact theorem is the suspension by the star intersection, and Remark 4.6 describes possible non-clique intersections; neither states the \(C_4\)-free low-degree shift combined with finite witnesses. Meshulam’s edge-explosion bound addresses bounded maximum degree, whereas the result here eliminates an arbitrary maximum degree before using it. Jonsson’s realization theorem is in the opposite direction and does not give a uniform bound. Targeted searches for the uniform question, low-degree Betti finiteness for girth at least five, and related high-girth suspensions, plus repository code searches for Jonsson, uniform suspensions, girth, and Betti numbers, surfaced no matching statement. This is a search scope, not a claim that no obscure equivalent exists.
