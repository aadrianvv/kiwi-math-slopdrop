# A fixed biclique exclusion bounds all fixed-degree independence Betti numbers

Fix integers \(s,t\ge2\). For finite simple graphs \(G\) containing no \(K_{s,t}\) as a subgraph (not necessarily induced), every field \(\mathbb F\), and \(i\ge0\), there is a bound independent of \(|V(G)|\):
\[
 \dim_{\mathbb F}\widetilde H_i(I(G);\mathbb F)
 \le \exp\!\big(O_{s,t}((i+1)\log(i+2))\big).
 \tag{1}
\]
Here \(I(G)\) is the independence complex. As a consequence, the number of suspensions needed to realize a general finite complex is not uniformly bounded for planar graphs or for any fixed proper minor-closed class. In the planar case realization after some finite number of suspensions is already known; the new assertion is the obstruction to a uniform number. This companion proves a rank bound over every field, **not** finiteness of integral homology isomorphism types. The separate girth-five argument gives that stronger conclusion in its narrower setting.

Source scope: [Jonsson’s 21 February 2011 note, p. 2](https://people.kth.se/~jakobj/doc/preprints/indbip.pdf#page=2) expressly poses its uniform question for girth and then discusses planar realizations. [Skwarski’s planar realization, as stated and proved by Barmak, Adv. Math. 241 (2013), Theorem 7.3 and pp. 54–55](https://www.ancefn.org.ar/user/FILES/PREMIOS/2019/Barmak2013.pdf#page=22), allows the suspension count to depend on the complex. Barmak’s Corollary 6.6 bounds the strong Lusternik–Schnirelmann category, which does not bound the ranks of individual homology groups of suspensions. His Proposition 7.6 and Corollary 7.7 give a suspension-count obstruction for **bounded maximum degree** using the spread of nonzero homology degrees; vertex degree is not bounded here. His question of describing all planar homotopy types is not claimed solved. Targeted searches of planar independence universality, fixed-degree Betti bounds and forbidden bicliques did not locate (1). Graph-minor-category bounded combinatorial genus (cycle rank) is a different restriction from graph embedding genus.

## 1. Find a large independent set with few exceptional neighborhoods

Write \(r=i+2\), \(m=2r(s-1)\), and choose
\[
 L=1+m\binom m{s-1}(t-1),\qquad
 D_i=\binom{s+t+L-2}{s+t-1}.
\]
Suppose \(v\) has degree at least \(D_i\). Its neighborhood contains no clique on \(s+t\) vertices, as such a clique contains the forbidden biclique. The elementary Ramsey bound \(R(s+t,L)\le D_i\) gives an independent set \(W\subseteq N(v)\) of exactly \(L\) vertices. In particular \(D_i\) grows polynomially in \(i+2\) for fixed \(s,t\).

Call \(x\ne v\) exceptional if \(|N(x)\cap W|\ge L/(2r)\), and let \(P\) be the set of exceptional vertices. No member of \(W\) is exceptional, since \(W\) is independent. Any \(s-1\) distinct exceptional vertices have at most \(t-1\) common neighbors in \(W\): otherwise those vertices together with \(v\), all outside \(W\), are one side of a \(K_{s,t}\). If there were \(m\) exceptional vertices, then counting their incidences with \(W\) gives at least \(mL/(2r)=(s-1)L\). On the other hand, all but at most \(\binom m{s-1}(t-1)\) members of \(W\) have at most \(s-2\) neighbors in those \(m\) specified vertices. The total incidence count is thus at most \((s-2)L+m\binom m{s-1}(t-1) < (s-1)L\), a contradiction. Therefore \(|P|\le m-1\).

## 2. Delete the exceptions, then lower homological degree

For any graph \(F\) and vertex \(x\), decomposing \(I(F)\) into \(I(F-x)\) and the cone \(x*I(F-N_F[x])\) gives the standard reduced Mayer–Vietoris inequality
\[
 \widetilde\beta_i(I(F))\le \widetilde\beta_i(I(F-x))
           +\widetilde\beta_{i-1}(I(F-N_F[x])).
 \tag{2}
\]
We use augmented homology, so \(I(\varnothing)=\{\varnothing\}\) has \(\widetilde\beta_{-1}=1\), and every complex with a vertex has \(\widetilde\beta_{-1}=0\). Thus (2) includes \(i=0\). Apply it in sequence to the exceptional vertices. The link terms involving their closed neighborhoods are in degree \(i-1\), all on induced subgraphs, so still exclude \(K_{s,t}\). The one remaining term in degree \(i\) is for \(F=G-P\), which still contains \(v\) and all of \(W\).

In \(I(F)\) put \(A=\operatorname{st}(v)\) and \(B=\bigcup_{w\in W}\operatorname{st}(w)\), where stars are closed simplicial stars. Both are contractible: \(A\) is a cone, and every nonempty subfamily of the stars in \(B\) has intersection the star of the corresponding independent subset of \(W\), hence a nonempty cone. This is Barmak’s [star-cluster lemma, Lemma 3.2](https://www.ancefn.org.ar/user/FILES/PREMIOS/2019/Barmak2013.pdf#page=5).

Every face \(\sigma\) of \(I(F)\) with at most \(i+2\) vertices is in \(A\cup B\). If it contains \(v\) then it is in \(A\). Otherwise each of its vertices has fewer than \(L/(2r)\) neighbors in \(W\); some \(w\in W\) is adjacent to none of them, putting \(\sigma\) in \(\operatorname{st}(w)\). Thus \(A\cup B\) and \(I(F)\) have the same chains and differentials needed to compute \(\widetilde H_i\), including the \((i+1)\)-dimensional boundaries. Now \(A\cap B\subset I(F-N_F[v])\): \(A\) excludes neighbors of \(v\) and \(B\) excludes \(v\). The same count puts every face of \(I(F-N_F[v])\) of size at most \(i+1\) in \(B\), and all such faces are in \(A\). So the intersection and \(I(F-N_F[v])\) have the same reduced homology in degree \(i-1\), including the empty-face convention. Augmented Mayer–Vietoris therefore gives
\[
 \widetilde H_i(I(F);\mathbb F)\cong
 \widetilde H_{i-1}(I(F-N_F[v]);\mathbb F).
 \tag{3}
\]
Together with the exceptional link terms this bounds the original Betti number by a sum of at most \(m\) Betti numbers in degree \(i-1\) on induced subgraphs.

## 3. End the recursion at bounded degree

We include the standard edge-explosion bound (as in [Meshulam’s deletion/explosion method](https://doi.org/10.1016/S0097-3165(03)00045-1)). If \(F\) has maximum degree at most \(\Delta\ge1\), then \(\widetilde H_j(I(F);\mathbb F)=0\) for \(|V(F)|>2\Delta(j+1)\). This follows by induction on the number of edges, simultaneously for \(j\ge-1\). Degree \(-1\) holds on nonempty complexes and the edgeless case is a simplex. For an edge \(xy\), the relative simplicial chains for \(I(F)\subset I(F-xy)\) are augmented chains of \(I(F-(N_F[x]\cup N_F[y]))\) shifted up by two, by adjoining \(x,y\). Relative boundary terms deleting either marked vertex vanish. Hence the long exact sequence reduces to vanishing in degree \(j\) for \(F-xy\) and \(j-1\) for the exploded graph. The former keeps all vertices and the latter loses at most \(2\Delta\) vertices; both have fewer edges. This proves the bound with the strict inequality as used here.

If \(\Delta(G)<D_i\), either the degree-\(i\) Betti number vanishes or \(|V(G)|\le 2 D_i(i+1)\), in which case it is at most
\[
 E_i=\binom{2D_i(i+1)}{i+1}.
\]
For fixed \(s,t\), \(L=O_{s,t}((i+2)^s)\) and \(D_i=(i+2)^{O_{s,t}(1)}\), so \(E_i\) has the order of the right side of (1) as an upper bound. Define \(B_{-1}=1\) and \(B_i=\max(E_i,\,2(i+2)(s-1)B_{i-1})\). The preceding steps prove that \(B_i\) is a bound for every graph and field. Expanding the recurrence costs at worst the largest \(E_j\), \(j\le i\), times \(\prod_{j=0}^i 2(j+2)(s-1)\); both are \(\exp(O_{s,t}((i+1)\log(i+2)))\). This proves (1).

## 4. Planar and minor-closed obstruction

For planar graphs take \(s=t=3\). More generally, if \(\mathcal C\) is a proper minor-closed class, choose a forbidden graph on \(h\) vertices, increasing \(h\) to at least two if needed. Contracting a perfect matching in \(K_{h,h}\) gives a \(K_h\) minor; that contains the forbidden graph. Thus every \(G\in\mathcal C\) excludes \(K_{h,h}\) even as a subgraph.

Let \(\Gamma_M\) be a finite simplicial wedge of \(M\) circles. Its \(k\)-fold suspension has \(\widetilde\beta_{k+1}=M\). By (1) any realization in the indicated class must satisfy \(k=\Omega_{s,t}(\log M/\log\log M)\) as \(M\to\infty\). In particular no uniform suspension count is sufficient, including for planar graphs where the existence for each fixed \(\Gamma_M\) is already supplied by Skwarski.
