# The sharp mixed degree–Kirchhoff maximum is a clique broom, not a lollipop

Research proof, 17 December 2026. The cluster and rooted-tree bounds have been independently checked. For a finite connected simple graph, set \(d_v=\deg(v)\), let \(R_{uv}\) be unit-edge effective resistance, and use the exact Bianchi–Cornaro–Palacios–Torriero normalization
\[
 \widehat R(G)=\sum_{u<v}(d_u/d_v+d_v/d_u)R_{uv}
              =\sum_{u,v}d_u R_{uv}/d_v ,
\]
where the diagonal vanishes. Graphs have at least two vertices.

**Theorem.** Over all connected simple graphs on \(n\) vertices,
\[
 \max\widehat R(G)=\frac{n^4}{48}+O(n^{7/2}).
\]
This refutes the \(n^4/64\) asymptotic conjecture of [Bianchi–Cornaro–Palacios–Torriero, Filomat 30 (2016), §2 p.2353](https://www.pmf.ni.ac.rs/filomat-content/2016/30-9/30-9-1-1354.pdf#page=3), with a sharp replacement. A clique on about \(n/2\) vertices with a corridor on about \(n/3\) new vertices and about \(n/6\) leaves attached at the far end attains the new constant. Restricted to graphs of minimum degree at least two, the sharp asymptotic is instead \(n^4/64+O(n^{7/2})\). Neither statement claims eventual exact maximizer shape.

## 1. A weighted rooted tree bound

If \(T\) is a rooted tree of order \(m\ge2\) with root \(a\), choose a deepest path \(a=v_0,\dots,v_L\). For \(1\le j<L\) each \(v_j\) has degree at least two, and every vertex off the path has distance at most \(L\) and degree at least one. Thus
\[
 \sum_{v\ne a}\frac{d_T(a,v)}{\deg_T(v)}
 \le L+\frac12\sum_{j=1}^{L-1}j+(m-1-L)L
 =mL-\frac34L^2-\frac14L \le m^2/3. \tag{1}
\]
For \(m=1\) use the empty sum. The ordinary rooted distance sum is at most \(m(m-1)/2\), because the \(j\)-th nondecreasing distance starting at the root at \(j=0\) is at most \(j\). In the minimum-degree-two case it will suffice to weight this ordinary sum by \(1/2\).

## 2. Clustering within the high-degree set

Take \(h=\sqrt n\), \(H=\{v:d_v\ge h\}\), and \(U=\{u\in H:\deg_{G[H]}u\ge h\}\). From now on terms have ordered source \(u\) and target \(v\). The source mass of vertices outside \(U\) is at most \(3nh\): all low-degree vertices contribute at most \(nh\); the sources in \(H\setminus U\) have fewer than \(h\) neighbors inside \(H\); all their edges to low-degree vertices combined are at most \(nh\). Since \(R\le n-1\) and \(\sum_v1/d_v\le n\), these omitted source terms cost \(O(n^3h)\). Targets in \(H\) have aggregate reciprocal mass at most \(n/h\); all source degrees sum to at most \(n^2\), so omitting those remaining target terms costs \(O(n^4/h)\). We may also replace each retained source \(d_u\) by \(\deg_{G[H]}u\) at additional cost \(O(n^3h)\), by the same aggregate bound on edges to low-degree vertices.

Form clusters \(C_i\) by the connected components of the overlap graph on \(U\) whose adjacencies indicate intersection of closed neighborhoods **inside \(G[H]\)**. Each cluster is the union of the neighborhoods of its centers. They are disjoint, contained entirely in \(H\), and connected in the induced graph on their vertices. Write \(s=\sum_i|C_i|\), \(k=\#\{C_i\}\), \(N=n-s\). Each neighborhood has at least \(h\) vertices, so \(k\le s/h\). The sum of the internal graph diameters of the clusters is at most \(4s/h\): on a shortest chain of \(L\) overlap steps joining two centers in a cluster, alternate neighborhoods are disjoint and each has size at least \(h\). Thus \(L+1\le 2|C_i|/h\); each overlap step lifts to at most two edges, and each actual endpoint costs at most one more.

Contract the clusters and choose a spanning tree \(T\) of the connected quotient. Its order is \(m=N+k\). For each source center \(u\in C_i\) and target \(v\notin H\), the tree path from the cluster root \(a_i\) to \(v\) lifts with additive length cost at most \(4s/h\), summing at most one internal route per cluster visited. Thus \(R_{uv}\le d_T(a_i,v)+4s/h\), and the cumulative additive error is at most \(O(n^4/h)\). The target \(v\) was not contracted; each of its distinct quotient-tree edges is witnessed by a different original edge at \(v\), hence \(d_v\ge\deg_T(v)\). Therefore (1) bounds its class's weighted rooted target sum by \(m^2/3\), even after including the nonroot nodes omitted from the original target set in (1). When the original minimum degree is at least two, use \(1/d_v\le1/2\) and the ordinary rooted tree bound instead, obtaining \(m^2/4\).

Finally all heavy neighbors of a source center \(u\in C_i\) lie inside its cluster, so the retained source mass is at most \(\sum_i|C_i|^2\le s^2\). If there are no clusters, all terms were already omitted with the stated errors. Otherwise \(m=N+O(n/h)\). We have proved
\[
 \widehat R(G)\le s^2(n-s)^2/3+O(n^3h+n^4/h)
 \le n^4/48+O(n^{7/2}),
\]
and the same proof with denominator \(4\) in place of \(3\) gives \(n^4/64+O(n^{7/2})\) at minimum degree at least two. It is important to cluster using only neighborhoods inside \(H\): this keeps all retained reciprocal-weight targets outside the clusters, including terminal leaves.

## 3. Sharp witnesses

Let \(p=\lfloor n/2\rfloor\) and attach a path with \(\ell=\lfloor 2(n-p)/3\rfloor\) new vertices to a \(p\)-clique. Attach the other \(t=n-p-\ell\) vertices as individual leaves at the far endpoint. Each clique source has degree at least \(p-1\). Every corridor edge is a bridge, so the resistance to the \(j\)-th path vertex is at least \(j\), and to every terminal leaf at least \(\ell+1\). The first \(\ell-1\) path vertices have degree two, and the leaves degree one. Consequently
\[
 \widehat R(G)\ge p(p-1)\!\left(\frac{\ell(\ell-1)}4+t(\ell+1)\right)
                = n^4/48-O(n^3).
\]
Under minimum degree at least two, instead take about \(n/2\) clique vertices, a corridor using all but two remaining vertices, and the terminal triangle formed by those two vertices and the path end. The same bridge calculation from clique sources to internal degree-two corridor vertices gives \(n^4/64-O(n^3)\).

## Prior and limits

The primary [Filomat 2016 paper](https://www.pmf.ni.ac.rs/filomat-content/2016/30-9/30-9-1-1354.pdf) defines the ratio-weighted invariant in equation (4), explicitly conjectures the lollipop constant over all graphs in §2, and verifies that constant within the barbell family (including the degenerate one-clique case). The terminal leaves of our construction are outside that family. The closely named **additive** index with weights \(d_u+d_v\) is a different problem; [Ilić–Ilić, MATCH 75 (2016), pp.223–226](https://match.pmf.kg.ac.rs/electronic_versions/Match75/n1/match75n1_223-226.pdf) already handled its global sharp asymptotic via degree distance. The clustering mechanism here is adapted from this project's Aldous–Fill Kemeny proof, with a different rooted reciprocal optimization replacing the two-heavy-end coefficient. Targeted searches by exact paper title, invariant and numerical conjecture did not locate an intervening global refutation or leading constant; this is provisional priority, not an exhaustive finding.
