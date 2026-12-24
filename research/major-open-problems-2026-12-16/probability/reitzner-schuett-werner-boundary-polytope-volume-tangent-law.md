# Boundary-sampled polytopes: the missing-volume law at all vertices

[Reitzner–Schütt–Werner (2019 preprint, 2023 publication), Theorem 1.2](https://arxiv.org/pdf/1911.05917#page=4) obtain the exact first-order expectation of the volume missed by uniform boundary samples in a **simple** polytope, at order \(n^{-d/(d-1)}\). We give the limiting distribution and convergence of every fixed moment, in every full-dimensional polytope, including nonsimple ones. The simple-polytope uniform expectation is prior; the present argument does not claim their remainder or answer their boundary-sample face-count questions. The cone process here lives on the **surface of a tangent cone**, not the interior orthant process for the different [interior-sampling flag problem](calka-yukich-polytope-variance-flag-additivity.md).

Let \(P\subset\mathbb R^d\), \(d\ge2\), be a fixed full-dimensional polytope. Sample \(n\) independent points from \(f\,d\mathcal H^{d-1}|_{\partial P}\), or a Poisson sample of mean \(n\) from that probability law. Assume \(f\) is bounded above and bounded away from zero and has a positive limit \(f_F(v)\) at each vertex \(v\) within each incident facet \(F\); different facets can have different limits. For a vertex \(v\), let \(C_v=\operatorname{cone}(P-v)\) be its closed tangent cone, and let \(\Pi_v\) be a Poisson process on \(\partial C_v\), with density \(f_F(v)\) with respect to \(\mathcal H^{d-1}\) on the relative interior of the cone facet corresponding to \(F\). Use independent \(\Pi_v\) for distinct vertices and set
\[
             D_v=|C_v\setminus\overline{\operatorname{conv}}\Pi_v|.
\]
Then each \(D_v\) is finite almost surely, and in both models
\[
       n^{d/(d-1)}(|P|-|P_n|)
                 \ \Longrightarrow\ \sum_{v\in\operatorname{vert}P}D_v,
          \qquad\text{with convergence of every fixed positive moment}.  \tag{1}
\]
The right side is a nondegenerate, non-Gaussian law. Its upper tail has logarithmic order \(-s^{(d-1)/d}\) as \(s\to\infty\). In particular (1) gives the mean and variance equivalents, with constants \(\sum_v\mathbb ED_v\) and \(\sum_v\operatorname{Var}D_v>0\), on their respective \(n^{-d/(d-1)}\) and \(n^{-2d/(d-1)}\) scales.

## 1. A deterministic boundary detector for each greedy cap label

Represent a cap as \(P\cap\{\ell(x-v)<h\}\), where \(v\) is a minimizing vertex for the linear functional \(\ell\), \(\ell\ge0\) on \(P-v\), and \(h>0\). Fix vertex-order tie breaking. As in the interior cap proof choose a greedy basis \(E=(e_i)\), from vertex differences \(w-v\) in increasing order of \(\ell(w-v)\), each chosen outside the span of the earlier ones. Put \(l_i=\ell(e_i)\), \(t_i=\min(1,h/l_i)\) (take \(t_i=1\) if \(l_i=0\)), and choose dyadic \(b_i=2^{-j_i}\) by \(b_i/2<t_i\le b_i\), so \(1\ge b_1\ge\cdots\ge b_d\). The label is \((v,E,b)\), with a finite list of choices for \((v,E)\).

The entire closed cap lies in the greedy outer box \(U=v+\{\sum x_i e_i: |x_i|\le C b_i\}\). For a point expressed as a convex combination of vertices, a nonzero \(i\)-th coordinate requires a vertex outside the first \(i-1\) span. Those vertices cost at least \(l_i\), so their total convex coefficient is at most \(\min(1,h/l_i)\), including the zero-cost convention. This bounds the coordinate, uniformly over the finite possible bases. A common deterministic inner parallel box
\[
                   Q=v+\{\sum x_i e_i: 0\le x_i\le b_i/(8d)\}
\]
lies in \(P\) and in the strict cap: the sum of its convex coefficients is at most one, and \(l_i b_i\le2h\) gives \(\ell(Q-v)\le h/4\).

For the boundary detector, project \(Q\) orthogonally to \(e_d^\perp\). For each point of this projection, follow its fiber in the \(-e_d\) direction to the lower endpoint of its intersection with \(P\). The resulting patch \(J(v,E,b)\) is a Borel subset of \(\partial P\) (the endpoints are given by the fixed polytope inequalities), and is independent of the plane within the label. Indeed the endpoint is before a point of \(Q\) along \(e_d\); since \(\ell(e_d)\ge0\) its cost is at most \(h/4\), so it belongs to **every** open cap of the label. Orthogonal projection is \(1\)-Lipschitz and maps \(J\) onto the projection of \(Q\). The projected directions \(e_1,\ldots,e_{d-1}\) are independent, so
\[
        \mathcal H^{d-1}(J)\ge c\prod_{i=1}^{d-1}b_i,\qquad
        |U|\le C\prod_{i=1}^d b_i.                                 \tag{2}
\]
The constants are uniform over the finite basis choices and all scales, including the saturated cases \(b_i=1\). This direction-of-fiber step is essential: the interior box \(Q\) itself cannot detect emptiness for boundary sampling.

If \(x\in P\setminus P_n\), strict separation gives an empty open cap containing \(x\), hence some outer box containing \(x\) whose corresponding boundary detector is empty. The trivial empty-sample case also obeys this assertion. The emptiness probability under either input law is at most \(\exp(-c n\prod_{i<d} b_i)\), by (2) and the uniform lower bound on \(f\). This is a union bound over deterministic labels, not a probability assertion about a cap selected from the sample.

## 2. Uniform tail outside the vertex neighborhoods

Write \(m=d-1,\ \nu=d/(d-1)\) and \(r=n^{-1/(d-1)}\). Let \(V_{n,R}\) be the missed volume outside \(\bigcup_v B(v,Rr)\). Every contributing outer box there has \(b_1\ge c Rr\), since \(U\subset B(v,C b_1)\). For each fixed \(p\ge1\), Minkowski and (2) give
\[
  \|V_{n,R}\|_p
     \le C\sum_{\substack{b_1\ge\cdots\ge b_d\\ b_1\ge c Rr}}
              \prod_{i=1}^d b_i\,
                       \exp\big(-c n\prod_{i=1}^{m} b_i/p\big),     \tag{3}
\]
where the sum is dyadic; for the full missing volume drop the lower bound on \(b_1\). This controls the entire outside-vertex tail, not just caps centered at an already identified vertex neighborhood.

For the estimate put \(s=j_m,\ g_i=s-j_i\ge0\) for \(i\le m\), \(g_m=0,\ G=\sum_{i\le m}g_i\), and \(z=n\prod_{i\le m}b_i=n2^{-m s+G}\). Summing \(b_d\le b_m\) gives a factor \(\le2b_m\). After multiplying by \(r^{-d}\) the resulting summand is bounded by
\[
                       C z^\nu e^{-c z/p}\,2^{-G/m}.
\]
For fixed \(g\), \(z\) runs through a geometric sequence of ratio \(2^{-m}\). Its sum of \(z^\nu e^{-c z/p}\) is \(O(p^\nu)\), uniformly in the initial value, and \(\sum_g2^{-G/m}<\infty\). Thus
\[
      \sup_n\big\|r^{-d}(|P|-|P_n|)\big\|_p\le C p^\nu
                                      \qquad(p\ge1).               \tag{4}
\]
For (3) also \(r^{-1}b_1=z^{1/m}2^{g_1-G/m}\le z^{1/m}2^G\). If it is at least \(cR\), then either \(z\ge(cR)^{m/2}\) or \(G\ge\tfrac12\log_2(cR)\), for \(R\) large. The first is a geometric-sequence exponential tail for fixed \(p\), and the second loses a power of \(R\) from the geometric \(G\)-weight. Therefore for some \(\eta>0\)
\[
                     \sup_n\|r^{-d}V_{n,R}\|_p
                               \le C_p R^{-\eta}\quad(R\ge1).     \tag{5}
\]
Constants allow the finite choices of bases and vertices. When \(m=1\), \(G=0\) and only the first of these tails is needed.

## 3. Coupling to the surface processes and convergence of the local missing sets

For each \(v\), near its origin \(P-v\) agrees exactly with \(C_v\): nonincident inequalities are slack there. Consequently their surfaces agree there as well. Choose \(R_n\uparrow\infty\) sufficiently slowly. In \(B(v,rR_n)\), after scaling by \(r^{-1}\), the Poisson intensity is \(f(v+r y)\,d\mathcal H^{d-1}(y)\) on the cone surface, since \(n r^{d-1}=1\). The facetwise limits of \(f\) make its \(L^1\) difference from the intensity of \(\Pi_v\) on \(B(0,R_n)\) tend to zero: choose \(R_n^{d-1}\) times the maximum density error on the finitely many local facets tending to zero. The original windows are disjoint for large \(n\). Hence their rescaled restrictions can be coupled to match the independent limiting processes with probability tending to one. For fixed-count input the union of those windows has single-point probability \(p_n=O(R_n^{d-1}/n)\); take \(R_n\) slower if necessary so \(n p_n^2\to0\). The binomial-versus-Poisson total-count TV bound, followed by identical iid location law conditional on the union count, gives the same joint coupling. Independently of the coupling all the sample points, observed from \(v\) and rescaled, lie in \(C_v\).

Here is why this local matching determines the limiting missing set in a fixed ball; an unverified claim that the finite sample hull is itself a local operation would not suffice. Let \(C=C_v\) and \(K=\overline{\operatorname{conv}}\Pi_v\). Almost surely the Poisson directions occur at arbitrarily large radii in every relative angular open patch of \(\partial C\cap\mathbb S^{d-1}\): use a countable base of facet-interior patches, each with infinite surface intensity down its ray sector. It follows simultaneously that any linear functional bounded below on \(\Pi_v\) belongs to the dual cone \(C^*\). Indeed a functional not in \(C^*\) is negative on some extreme ray of the pointed polyhedral cone, thus on a positive surface angular patch by continuity. Along points there it tends to \(-\infty\).

If \(x\in C\setminus K\), strict separation from the closed convex \(K\) gives \(\ell(x)<\inf_{\Pi_v}\ell\), with \(\ell\in C^*\). Add a sufficiently small positive multiple of a fixed interior-dual functional \(\ell_0\): all process values can only increase, and their strict separation from \(x\) is preserved. The resulting functional is strictly positive on \(C\setminus\{0\}\), so an intermediate sublevel cap containing \(x\) and disjoint from \(\Pi_v\) has compact closure. Once it lies inside the matched window, no finite-sample point in the whole cone can be in it: points outside the window are automatically outside this compact cap. Thus \(x\) also misses the full rescaled sample hull on successful matching for all sufficiently large windows. Conversely if \(x\in\operatorname{int}K\), it belongs to the interior of a hull of finitely many points of \(\Pi_v\). For example take a small surrounding simplex in \(\operatorname{int}K\), then approximate its vertices by finite convex combinations from the process. This inclusion persists once those process points are matched. The remaining boundary \(\partial K\) has Lebesgue measure zero, as for any full-dimensional closed convex set; full dimension holds almost surely since one cone facet supplies \(d\) affinely independent points in it and another supplies a point outside it.

These compact exclusion and finite inclusion certificates yield, by bounded convergence on \(C\cap B(0,R)\), joint convergence of the scaled missing volumes in the fixed-radius vertex balls to \(\big(|(C_v\setminus K_v)\cap B(0,R)|\big)_v\). To make the coupling argument precise despite occasional matching failures, the truncated missing sets under a successful match are sandwiched between the sets certified by the limiting processes using balls of radius \(R_n\). The two certification bounds converge a.e. to the same indicator, and matching errors have probability tending to zero; thus convergence in distribution and in every moment for these bounded local volumes follows. This argument uses the limiting **closed** hull and does not assume the unclosed hull of the infinite process already contains its boundary.

## 4. Removing the cutoff, moments and the tail

For any finite \(R'<\infty\), apply the just-proved local convergence also to the annuli of radii \(R,R'\) at each vertex. Their total scaled finite-sample missing volume is bounded by \(r^{-d}V_{n,R}\) for large \(n\), since the distinct vertex neighborhoods become disjoint. The \(L^p\) tail (5) passes to these bounded limits. Let \(R'\to\infty\) by monotone convergence; this proves finiteness of every \(D_v\), the same \(L^p\) tail for the sum of their outside-radius pieces, and then (1) with all moments by truncation. Independence comes from the independently coupled surface processes at the finitely many vertices.

The bound (4) passes to the limit. Markov's inequality with integer \(p\) of order \(s^{1/\nu}\) therefore bounds the upper tail of \(\sum_v D_v\) by \(\exp(-c s^{(d-1)/d})\) for large \(s\). Conversely, at one vertex the compact cone cap \(\{\ell_0\le t\}\cap C_v\) has volume \(c_1 t^d\) and boundary sampling intensity in it \(c_2 t^{d-1}\), by cone homogeneity, with both constants strictly positive. If no point lies there the cap interior misses the limiting closed hull. This event has probability \(\exp(-c_2t^{d-1})\), proving a matching logarithmic-order lower bound and unbounded support. Thus each summand is nondegenerate with finite variance, and their nonnegative sum cannot have a nondegenerate Gaussian law. For \(d=2\) a cone is a wedge: its loss is the triangle cut off by the nearest Poisson point on each ray, of area \(\frac12\sin\theta\,E_1E_2\) at angle \(\theta\), with independent exponentials of the two ray rates. This also verifies the dimension-two normalization directly.
