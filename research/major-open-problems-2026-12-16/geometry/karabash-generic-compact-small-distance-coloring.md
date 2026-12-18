# Generic compact Riemannian manifolds have a small-distance chromatic bound below the Euclidean one

Fix any closed smooth manifold \(M\) of dimension \(d\ge2\). Here "closed" means compact without boundary. There is a residual set in the \(C^\infty\) space of smooth Riemannian metrics \(g\) on \(M\) such that, for some \(t_0(g)>0\),
\[
    \chi\bigl(\{xy:d_g(x,y)=t\}\bigr)\le 2d
          \qquad\text{for every }0<t<t_0(g).
\tag{1}
\]
In particular on a generic smooth metric on **any closed connected surface**, all sufficiently small exact-distance graphs are 4-colorable, whereas the Euclidean plane's is at least 5. For every sufficiently large dimension \(d\), the same strict inequality with the Euclidean chromatic number follows from its exponential lower bound. This disproves [Karabash's Conjectures 1 and 2, 2009 workshop, printed p. 182 (2011)](https://www.cs.umd.edu/~gasarch/COURSES/752/S25/BOOKS/RTYTT.pdf#page=197) even on closed manifolds of bounded geometry and even at arbitrarily small realized distances (Conjecture 2 is stated in dimension \(>2\)). No measurable or regular coloring is asserted. This assertion is independent of the noncompact tube counterexamples, which have large cliques; it is an upper bound on a residual class of metrics. Targeted searches found no matching compact generic theorem, not a novelty certification. Euclidean references: [de Grey (2018)](https://arxiv.org/abs/1804.02385), and [Frankl–Wilson (1981), §1/§6](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/FW.pdf).

The main point is that possible dependency among equal-length distances lying on a closed geodesic costs **at most one rank per full periodic orbit of oriented starts**. At a short length \(t\), each such orbit costs at least \(2\operatorname{inj}(g)/t\) distinct edges. Thus even resonant \(t\)'s can be included without a bumpy-metric assumption.

## 1. A rank bound for conformal perturbations

Let \(H\) be a finite simple graph with \(v\) vertices and \(e\) edges, realized at distinct points \((x_1,\ldots,x_v)\) with \(d_g(x_i,x_j)=t<\iota=\operatorname{inj}(M,g)\) on each edge. An edge has a unique unit-speed minimizing geodesic arc \(\gamma_{ij}\), which is embedded and nonconjugate. Its length differential at fixed endpoints in the conformal direction \(\dot g=\psi g\) is
\[
      \dot d_{ij}=\tfrac12\int_{\gamma_{ij}}\psi\,ds .
\tag{2}
\]
Indeed these geodesics depend smoothly on finite-dimensional smooth perturbations of \(g\) and endpoints in a cut-free neighborhood; the path-variation term is zero by the geodesic equation and fixed endpoints. To see the needed openness, minimizing geodesics of nearby metrics and endpoints have subsequential limits which minimize for \(g\) (uniform metric comparison and geodesic ODE dependence); the unique nonconjugate limiting minimizer is then governed locally by the inverse of the exponential map. Thus uniqueness, nonconjugacy, and this smooth branch persist.

We claim the rank of the \(e\) functionals (2) on smooth real \(\psi\) is at least
\[
     e\left(1-\frac{t}{2\iota}\right).
\tag{3}
\]
A relation among them is a zero finite signed measure which combines arc-length measures. Group the arcs by their full geodesic trajectory, up to time shift and reversal. Choose one oriented unit-speed trajectory \(\gamma\) for each group. Its oriented parameter space is either the line (nonperiodic flow orbit) or the circle of its least period \(L\) (return to the same point and the same velocity). There cannot be a return to the same point and opposite velocity within such a trajectory: uniqueness would imply \(\gamma(s_1+u)=\gamma(s_2-u)\) if the two times have opposite velocities, contradicting unit speed by differentiating at the midpoint. Thus the only ambiguity for aligned parameters is the period. Each edge of the group is an oriented interval \([a,a+t]\), reversing its endpoint ordering if necessary. The starts \(a\) are distinct in the parameter space, since the same start determines the same arc and unordered edge.

On any open parameter interval avoiding all starts and ends, the sum \(\sum c_a {\bf1}_{[a,a+t]}\) of the relation coefficients in this group is constant. If it is nonzero there, choose a short subinterval and a point in its image avoiding all nonaligned edges. This is possible: each edge that has no aligned overlap on the subinterval has closed intersection preimage with empty interior. An open overlap of embedded geodesic arcs forces equality of their local unoriented geodesic germ and hence the same full trajectory with the same oriented parameter (up to period); the preceding reversal check rules out a second alignment. Finitely many closed sets with empty interior cannot cover the subinterval. At the selected point, each aligned edge is embedded and has just one preimage, so there is a small metric neighborhood where all aligned arcs are the same local segment and no other arcs enter. Testing with a bump supported there gives the nonzero constant times a positive length integral, contradicting the relation. This argument does not presume that full trajectories are embedded; transverse self-crossings or coincidences at endpoints do not contribute a shared open arc.

Hence the indicator sum vanishes almost everywhere in each trajectory's parameter. Its distributional derivative there is
\[
       \sum_a c_a\delta_a-\sum_a c_a\delta_{a+t}=0 .
\]
The atomic vector of starts is invariant under translation by \(t\). On the line or on an irrational circle there is no finite nonzero invariant atomic vector. On a periodic circle with \(t/L\) rational of denominator \(q\), each invariant vector is constant on each complete length-\(q\) orbit of the shift among the starts and zero off them. Thus the relation dimension from this group is at most its number of starts divided by \(q\). We have \(q\ge L/t\) since \(qt\) is a positive multiple of \(L\), and \(L\ge 2\iota\): if \(L<2\iota\), the two opposite directions around the loop to its midpoint would give distinct minimizing segments of length \(L/2<\iota\). Sum these dimension bounds over the groups; the relation space injects into their atomic-vector spaces. This proves (3).

## 2. A residual exclusion principle for independent edge rows

For any fixed labelled graph \(H\), choose a subset \(J\) of \(s=dv+2\) of its edges if one exists. Work on the finite-dimensional configuration manifold of distinct labelled points and \(t>0\), of dimension \(dv+1\). On its product with the space of smooth metrics, consider the open locus where edges of \(J\) have unique nonconjugate minimizing geodesics and their conformal length differentials are independent. Independence is open: choose \(s\) smooth conformal perturbation functions witnessing a nonzero determinant at the point, and use continuity of (2) for those functions.

For completeness we give the countable local transversality argument taking account of the noncompact configuration manifold. About each point of this open locus take a metric neighborhood \(U\) and a coordinate neighborhood \(V\) of configurations, with compact closure inside a slightly larger coordinate neighborhood, so that the same fixed list of \(s\) conformal variations gives a nonsingular matrix on \(U\) times that larger neighborhood. There is a countable subcover by such products, since the finite configuration manifold and the \(C^\infty\) metric space on a compact manifold are second countable. In one product, metrics having no solution on \(\overline V\) to the \(s\) equations
\[
      (d_g(x_i,x_j)-t)_{ij\in J}=0
\tag{4}
\]
form a relatively open subset of \(U\) by compactness. They are relatively dense: for each \(g_0\in U\) vary \(g_{\mathbf a}=e^{\sum_{\ell=1}^s a_\ell\psi_\ell}g_0\) by these fixed \(s\) conformal directions at sufficiently small \(\mathbf a\in\mathbb R^s\). In the larger open configuration neighborhood the joint equation map is a submersion, so its zero locus is a smooth manifold of dimension \(dv+1<s\). Its projection to the parameter ball is null (countably many smooth charts, Sard's theorem, or the lower-dimensional locally Lipschitz image bound). Arbitrarily small parameters therefore have no solution on \(\overline V\).

Unite this relatively open dense subset of \(U\) with the complement of \(\overline U\); the result is open dense in the metric space. Intersect over the countably many products and over all finite \(H,J\) (up to labeling). On the resulting residual set **no** realization of any finite graph at any positive \(t\) has some \(dv+2\) independent short edge rows. This uses the claimed open locus only, so does not impose any compactness on the full configuration space, lower bound on \(t\), or nonresonance of periods.

## 3. Critical graphs force too many independent rows

First, for every fixed compact metric \(g\), there is a positive scale below which \(K_{d+2}\) is impossible. Otherwise take a sequence of equilateral \((d+2)\)-tuples with \(t_j\downarrow0\), use normal coordinates at their first points and rescale by \(t_j\). All normalized points are in a fixed ball. The rescaled metrics converge uniformly to Euclidean there by compactness and normal-coordinate smoothness; a minimizing arc between two tuple points stays within \(2t_j\) of the first point, by its length and the triangle inequality. Thus a limit is a Euclidean equilateral \((d+2)\)-tuple, impossible by the rank of its Gram matrix.

Let \(k=2d+1\). A finite graph that is not \(2d\)-colorable contains a \(k\)-critical subgraph \(H\), by deleting vertices and edges minimally. (A \(k\)-critical graph has chromatic number \(k\) and every proper subgraph is \((k-1)\)-colorable.) At the just-described small scales \(H\) must be \(K_{d+2}\)-free. The [Kostochka–Yancey bound, *Ore's conjecture on color-critical graphs is almost true*](https://arxiv.org/abs/1209.1050) states
\[
  e\ \ge\ \frac{(k+1)(k-2)v-k(k-3)}{2(k-1)}
       =dv+\lambda_d(v-k),\qquad \lambda_d=\frac{d-1}{2d}.
\tag{5}
\]
For \(d=2\), every \(K_4\)-free 5-chromatic graph has at least 11 vertices, by Nenov's ten-vertex exclusion (see [Hanson–MacGillivray–Youngs, 1993](https://www.sciencedirect.com/science/article/pii/0012365X9390309H), p. 353 and ref. [3]). Thus \(e\ge (9v-5)/4\), which for \(v\ge11\) implies the integral bound \(e\ge 2v+2\).

For completeness, \(e\ge dv+2\) also holds for \(d\ge3\). If \(e\le dv+1\), (5) gives \(v\le k+3\). For \(v=k\) or \(k+1\), a maximum matching in the complement has size at most \(v-k\), because each pair would save one color. The unmatched vertices form a clique of size at least \(2k-v\ge k-1\ge d+2\), a contradiction. For \(v=k+s,\ s\in\{2,3\}\), apply Gallai's small-order critical graph bound ([stated as Theorem 1 here](https://arxiv.org/pdf/1408.0846#page=2), valid for \(k+2\le v\le2k-1\)):
\[
       e\ge dv+\frac{s(k-s)}2-1>dv+1
       \qquad(k\ge7).
\]
This exhausts the possibilities.

In particular, for a fixed \(d\) the ratio \((e-dv-1)/e\) is bounded below by a positive constant \(\eta_d\) over these critical graphs. For example take \(\eta_d=1/[100(d+1)^2]\): if \(v\ge4d+10\), (5) gives \(e\ge dv+1+\lambda_d v/2\), and the ratio is at least \(\lambda_d/[2(d+1)]\); if \(v<4d+10\), use \(e\ge dv+2\), yielding at least \(1/[d(4d+10)+2]\). The ratio is increasing with \(e\) at fixed \(v\), justifying both substitutions. Choose \(t_0(g)\) smaller than the clique-exclusion scale and \(2\eta_d\operatorname{inj}(g)\). Then (3) for any such critical realization gives rank strictly larger than \(dv+1\). Selecting \(dv+2\) independent edge rows would contradict §2 for a residual metric. All finite subgraphs at every \(0<t<t_0(g)\) are therefore \(2d\)-colorable; the de Bruijn–Erdős compactness theorem gives (1) for the entire distance graph.
