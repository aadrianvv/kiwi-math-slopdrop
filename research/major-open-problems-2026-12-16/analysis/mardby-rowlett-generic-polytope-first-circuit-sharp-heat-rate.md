# The sharp Dirichlet heat rate of generic simple polytopes in every dimension

This extends the [simplex theorem](mardby-rowlett-dirichlet-simplex-sharp-heat-trace.md) and is separate from the [all-convex-polygon formula](mardby-rowlett-all-convex-polygons-sharp-heat-rate.md). [Mårdby–Rowlett 2025, Conjecture 6.2, printed p. 36](https://research.chalmers.se/publication/549109/file/549109_Fulltext.pdf#page=37) asks for the supremal exponent after subtracting the flat heat polynomial. We compute it for a dense open class of convex Dirichlet polytopes in every dimension. The answer is the first signed support-circuit action. No assertion about broad wave diffraction, Neumann conditions, or ties between distinct minimum circuits is needed.

## 1. Statement and finite optimization

Let \(P=P(b)=\{x:n_i\cdot x\le b_i,\ 1\le i\le M\}\subset\mathbb R^d\), \(d\ge2\), be bounded, full-dimensional and simple, with distinct genuine facets. Assume any \(d\) of its unit outward normals are linearly independent. For each actual vertex let \(I\) be its set of \(d\) tight facet indices, let \(x_I(b')\) solve \(n_i\cdot x=b'_i\) for \(i\in I\), and for \(j\notin I\) define
\[
 n_j=\sum_{i\in I} c_i n_i,\qquad
 \ell_{I,j}(b')=b'_j-\sum_{i\in I}c_i b'_i .
\]
All \(c_i\) are nonzero by the general-position condition. The vector of coefficients of \(\ell_{I,j}\) is a signed circuit: its support \(I\cup\{j\}\) is minimally dependent among the normals. It is oriented by \(\ell_{I,j}(b)>0\). Merge proportional forms (necessarily with positive proportionality factor); choose one \(\ell_C\) for each resulting class and write \(\alpha_{C,i}\) for its coefficients. For a compact loop hull \(H\), put
\[
 D_C(H)=\sum_i\alpha_{C,i}h_H(n_i),\qquad
 M_C=\max_{\gamma:\,\mathrm{length}(\gamma)\le1}D_C(\operatorname{conv}\gamma),
 \qquad l_C=\ell_C(b)/M_C . \tag{1}
\]
Here loops are closed, may retrace, and may be pinned at zero because \(D_C\) is invariant under translations. The notation \(M_C\) denotes a capacity of the finite circuit, not the number of facets. Each \(M_C\) is finite and positive. For the representative \((I,j)\), some \(c_i<0\): otherwise \(n_j\) would be in the normal cone at the original vertex, so its maximum over \(P\) would be attained there, contrary to the positive slack of the genuine facet \(j\). Choose \(z\) with \(n_i\cdot z=-1\) for such an \(i\) and \(n_k\cdot z=0\) for other \(k\in I\); the segment \([0,z]\) has \(D_C=-c_i>0\) before any normalization. Compactness of the anchored 1-Lipschitz loop class after constant-speed reparametrization gives the maximum.

Suppose precisely one circuit class \(C_*\) minimizes \(l_C\). Let \(Q\) be the ordinary volume polynomial on the support chamber of the simple polytope \(P\), evaluated beyond that chamber by polynomial extension, and let \(H_t=\operatorname{conv}(\sqrt{2t}B)\) for a standard \(d\)-dimensional Brownian bridge. Then
\[
 \lim_{t\downarrow0} t\log\left|(4\pi t)^{d/2}T_P(t)-\mathbb E Q(b-h_{H_t})\right|
       =-\tfrac14\,l_{C_*}^{\,2}. \tag{2}
\]
The remainder is eventually of sign \((-1)^{p_*}\), where \(p_*=\#\{i:\alpha_{C_*,i}>0\}\). In particular the finite polynomial \(\mathbb E Q(b-h_{H_t})\) in \(\sqrt t\) is uniquely the heat expansion's polynomial. The genericity assumption holds outside finitely many hyperplanes in each simple support chamber with fixed general-position normals: \(M_C\) does not depend on the support parameters, and two distinct oriented circuits define nonproportional linear forms. These hypotheses describe a dense open class in the space of full-dimensional facet systems. Indeed one can first perturb the normals into general position, preserving a common interior point and boundedness. Each genuine facet persists by moving one of its relative-interior points slightly onto the perturbed plane while keeping all other inequalities strict. Perturbing support numbers then avoids all \(d+1\)-fold concurrences and the finitely many action-tie hyperplanes in the resulting chamber. This also gives Hausdorff-density among bounded convex polytopes.

For clarity, every \(M_C\) in (1) is a finite optimization in at most \(d+1\) vertices. List the indices with \(\alpha_i>0\) in each possible cyclic order and assign them variables \(x_i\), with \(x_1=0\) and \(\sum_i |x_{i+1}-x_i|\le1\) cyclically. Maximize
\[
 \sum_{\alpha_i>0}\alpha_i n_i\cdot x_i
         -\sum_{\alpha_j<0}|\alpha_j| y_j,\qquad
 y_j\ge n_j\cdot x_i\quad(\alpha_i>0,\ \alpha_j<0).
 \tag{3}
\]
This is a finite second-order cone optimization for each order. On an actual loop choose maximizing points for all positive directions, join them in time order, and discard the rest of the loop. This preserves the positive terms and only decreases the negatively weighted support values. Conversely any feasible polygon in (3) has true positive support values at least the assigned ones and optimal \(y_j\) equal to the assigned negative support maxima. Thus taking the maximum over orders gives exactly \(M_C\), including ties of maximizing points on the same loop.

## 2. The first wall and the local signed hinge

On the open chamber defined by all original \(\ell_{I,j}(b')>0\), the \(x_I(b')\) are precisely the feasible vertices. Indeed the normal cones of the original \(P\), generated by its incident facet normals at the corresponding \(I\), cover all directions. For any direction in one such cone, the original candidate \(x_I(b')\) attains its support bound whenever the candidate is feasible. Therefore each \(P(b')\) for which all these slacks are nonnegative is the convex hull of the original candidates; a strict inequality gives exactly the original simple face incidences. This also shows that the open chamber is convex and nonempty. Barycentric flag triangulation, with the barycenter of each face defined by averaging its vertices, makes volume a polynomial of degree at most \(d\) on this chamber and gives its canonical extension \(Q\).

For a pinned loop \(\gamma\), write \(H=\operatorname{conv}\gamma\) and \(b'=b-h_H\). Let \(\mathcal F\) be the closed set of loops for which some \(\ell_C(b')\le0\). Its minimum bridge action is \(\min_C l_C^2/4\), by (1), the constant-speed parametrization, and the action/length comparison. Indeed the loop condition for a fixed \(C\) is exactly \(D_C(H)\ge\ell_C(b)\). At an action minimizer no original slack is strictly negative (otherwise shrink the pinned loop slightly). Uniqueness in the statement implies that precisely the slacks proportional to \(\ell_{C_*}\) are zero. All other original vertex slacks are positive.

Fix such a minimizing support vector \(b^*\), and use a representative \((I,j)\) of \(C_*\). Exactly the \(d+1\) defining support hyperplanes concur at \(x^*=x_I(b^*)\), and all other inequalities there have strict slack. Moreover, \(x^*\) is the only feasible point of \(P(b^*)\) with more than \(d\) tight original constraints. To see this, any such point is a vertex (any \(d\) of its tight normals are independent); by the support-coverage argument it equals an original candidate \(x_{I'}(b^*)\). Any additional tight constraint at that candidate gives a vanishing original slack and hence the same circuit class. Such concurrence gives the same point \(x^*\).

In the moving coordinates \(t_i=b'_i-n_i\cdot x\) for \(i\in I\), take a fixed small box \(0\le t_i\le\eta_i\). Throughout this box the original constraints outside \(I\cup\{j\}\) are slack for all supports \(b'\) sufficiently close to \(b^*\), by the strict margin at \(x^*\). The constraints from \(I\) are simply \(t_i\ge0\); the remaining facet is
\[
 \sum_{i\in I}c_i t_i\ge-s_0,\qquad s_0=\ell_{I,j}(b').
\]
The coordinate Jacobian for volume is \(|\det N_I|^{-1}\), where \(N_I\) has the \(n_i^T\) as rows. Set \(d_i=|c_i|\eta_i>0\), \(I_-=\{i:c_i<0\}\) and \(D_-=\sum_{i\in I_-}d_i\). Reflect each negative-coordinate interval and scale by \(|c_i|\), making the new variables \(y_i\in[0,d_i]\); then \(\sum c_i t_i=\sum y_i-D_-\). The volume of the excluded portion of the box \(\sum y_i<D_--s_0\) is
\[
 \frac{1}{d!\,|\det N_I|\,\prod_{i\in I}|c_i|}
 \sum_{J\subset I}(-1)^{|J|}
       (D_--s_0-\textstyle\sum_{i\in J}d_i)_+^d .
 \tag{4}
\]
This is ordinary inclusion–exclusion against the upper bounds \(y_i\le d_i\), with the simplex volume formula after translating the coordinates in \(J\). Choose the \(\eta_i\) generically, still small, so the only equality \(\sum_{i\in J} d_i=D_-\) is \(J=I_-\). Every other term of (4) is therefore a single polynomial near \(s_0=0\). On the local box the only nonpolynomial term of the retained volume is
\[
 \frac{(-1)^{|I_-|+1}}{d!\,|\det N_I|\,\prod_{i\in I}|c_i|}
                           (-s_0)_+^d. \tag{5}
\]
The sign is \((-1)^{p_*}\), because positive circuit coefficients are exactly the \(1\) at \(j\) together with the \(-c_i>0\) at \(i\in I_-\).

The complement of the box introduces no extra hinge at this wall. Fix an order on \(I\) and split the complement, up to null boundaries, according to the first \(i\in I\) with \(t_i>\eta_i\). Each piece of \(P(b')\) is a bounded polytope with the original inequalities and some artificial constraints \(t_k\le\eta_k\) and one \(t_i\ge\eta_i\), one artificial constraint per index. At the reference parameter no exterior piece can contain \(x^*\). We can additionally choose the small \(\eta_i\) off finitely many affine hyperplanes so that there is no concurrence of \(d+1\) tight planes including an artificial one in any exterior piece. Indeed tight original and artificial planes from the same index cannot coexist, since \(\eta_i>0\); the \(d+1\) normals therefore have distinct underlying indices, possibly sign-reversed. Their unique linear dependence has every coefficient nonzero. The condition of concurrence gives an affine equation in the \(\eta_i\) with nonzero coefficient on any artificial plane it uses. Concurrent original-only tight planes outside the box were already excluded. Consequently each nonempty exterior piece at \(b^*\) has only simple vertices and nonempty interior: a bounded nonempty polytope has a vertex with \(d\) independent active inequalities, and exactly \(d\) such active inequalities permits an inward direction making all inequalities strict. If empty it stays empty nearby because the pieces are uniformly bounded. The feasible vertex lists of nonempty pieces are locally unchanged (strict slack at their simple vertices and some strictly violated inequality at every infeasible vertex candidate); their volumes are polynomial near \(b^*\). This justifies the claimed absence of any exterior hinge, without an assumption of simplicity away from the open reference chamber.

The base polynomial from the local box and the complement agrees with \(Q\) on the nonempty open part of the original chamber near \(b^*\), where \((-s_0)_+=0\). Thus the true difference \(W(b')-Q(b')\) is exactly (5) in a neighborhood of every minimizing support vector. In particular its sign is fixed there whenever it is nonzero, and slightly scaling a minimizing loop upward gives \(s_0<0\) and a strict signed difference.

## 3. Exponential comparison

By the bridge identity [simplex manuscript, Eq. (1)](mardby-rowlett-dirichlet-simplex-sharp-heat-trace.md), the normalized heat error is \(\mathbb E[W(b-h_{H_t})-Q(b-h_{H_t})]\). Its integrand is continuous, zero off \(\mathcal F\), and grows at most polynomially in the sup norm of the loop. For continuity of \(W\), use uniform boundedness on a bounded support-parameter neighborhood and convergence of indicators off the finitely many limit planes. For the growth bound on actual loop hulls the eroded volume is at most \(W(b)\), since the hull contains zero. Thus Schilder's bridge LDP with polynomial weights, proved in [§1 of the simplex manuscript](mardby-rowlett-dirichlet-simplex-sharp-heat-trace.md), gives the upper log rate in (2). The minimum-action set is compact. By §2 an open neighborhood of it has the fixed sign \((-1)^{p_*}\); the opposite-sign part is supported in a closed subset of \(\mathcal F\) disjoint from the minimizers, with strictly greater minimum action by compactness of rate sublevels. Upward scaling of a minimizing loop within its neighborhood gives strictly nonzero signed difference with actions arbitrarily close to the minimum, proving the lower log bound and eventual sign.

**Scope and prior.** The planar support/erosion identity and individual planar side defect are explicit in [Hu, December 2026, Eq. (1.1), Lemma 3.1 and Fig. 2](https://hexagonmath.org/pdf/2612.02166v1), and his Proposition 3.3/Corollary 3.5 give sharp planar exponents under small-turn hypotheses. Classical Euclidean heat coefficients and the non-sharp all-convex-polytope exponential bound are discussed in the simplex manuscript. Piecewise polynomial polyhedral volume and box truncation are classical; the new use is the exact **first signed circuit** for sharp Dirichlet heat rates and the proof of noncancellation under generic uniqueness in arbitrary dimension. No matching higher-dimensional heat-rate result was found in targeted searches. Equal minimum actions of distinct circuits, and nongeneric normal configurations in dimensions above two outside the simplex theorem, are not settled here.
