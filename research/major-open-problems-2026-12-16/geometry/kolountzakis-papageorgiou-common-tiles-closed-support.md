# Closed-support sparsification for simultaneous lattice tilings

Proposed proof, not externally refereed.

Let \(\Lambda_1,\ldots,\Lambda_N\) be arbitrary full-rank lattices in \(\mathbb R^d\), with covolumes \(v_i\). There is a bounded nonnegative measurable \(f\) of integral one such that every \(\Lambda_i\)-periodization is \(1/v_i\) and its **closed essential support** satisfies
\[
      |\operatorname{supp}_{\rm cl} f|\le \sum_{i=1}^N v_i.
\tag{1}
\]
For every \(\varepsilon>0\), the same is possible with \(f\in C^\infty_c(\mathbb R^d)\) and closed support volume at most \(\sum_i v_i+\varepsilon\). In particular the \(O(N)\) bound in [Kolountzakis–Papageorgiou Question 3](https://arxiv.org/pdf/2106.11701#page=7) holds in every dimension \(d\ge2\) even with smooth nonnegative \(f\) and topological support volume. The nonzero-set measure is the convention indicated by the original question's surrounding discussion; this companion strengthens the [nonzero-set sparsification](kolountzakis-papageorgiou-common-tiles-linear-support.md), which has the different advantage of preserving the nonzero set of an arbitrary bounded measurable starting tiler. No sublinear claim is made in dimension one.

## Proof

Start with the convolution \(f_0=(1_{D_1}/v_1)*\cdots*(1_{D_N}/v_N)\), with bounded fundamental parallelepipeds \(D_i\). This has all the required periodizations and is semialgebraic. Indeed for \(N\ge2\), up to a constant its value at \(x\) is the Euclidean volume in \(\mathbb R^{d(N-1)}\) of the bounded polytope
\[
 \{(y_1,\ldots,y_{N-1}):y_i\in D_i,\ x-\sum_{i<N}y_i\in D_N\}.
\]
Closed parallelepipeds give the same fiber volumes, because equality in any boundary inequality concerns a nonzero linear functional on the fiber variables. The possible vertices are affine in \(x\), by solving the finitely many full-rank active systems, and their feasibility is tested by affine inequalities. Partition parameter space further into finitely many semialgebraic pieces by signs of vertex-coordinate comparisons and affine-dependence determinants. The ordered vertex list, its face incidences, and a pulling triangulation then have fixed combinatorics on each piece; the volume is the sum of absolute simplex determinants divided by \((d(N-1))!\). Empty and lower-dimensional fibers give zero. This proves semialgebraicity. For \(N=1\) use the indicator of \(D_1\) directly.

Fix a bounded box \(B\) containing the support of \(f_0\), and write \(V=\sum_i v_i\). We show that for every \(\eta>0\), a finite sequence of edits starting at any semialgebraic feasible \(f\) supported in \(B\) gives a semialgebraic feasible function with nonzero-set measure at most \(V+\eta\), without ever enlarging its nonzero set. The edits have a uniformly positive progress bound while the measure is above \(V+\eta\).

For each \(i\) choose a finite \(T_i\subset\Lambda_i\) with \(B\subset D_i+T_i\), taking half-open copies for the tiling if needed. In the discrete additive group \(\Gamma=\sum_i\Lambda_i\) choose a finite Følner box \(F\) with \(\sum_i v_i|F-T_i|\le |F|(V+\eta/2)\). This depends on the fixed box and \(\eta\), not on \(f\). If \(S=\{f>0\}\) has \(|S|>V+\eta\), count at \(x\) the variables \(\gamma\in F\) with \(x+\gamma\in S\) and the equations indexed by each \(i\) and each \(\Lambda_i\)-coset containing an active variable. The integrated variable count is \(|F|\,|S|\). The integrated equation count is at most \(\sum_i v_i|F-T_i|\): within a coset class \(C\subset F\), active centers lie in \(S-C\subset D_i+(T_i-C)\), and \(T_i-C\) are disjoint across classes for that \(i\). Thus the positive excess centers have measure at least \(\eta/2\), since the excess is at most \(|F|\) at any center.

Use one of the at most \(2^{|F|}\) active subsets \(F_0\) on which the excess is positive, and one cube of a fixed finite cover of \(B-F\), each cube of diameter less than the minimum separation of distinct elements of \(F\). Their intersection \(E\) with that active pattern has measure bounded below by \(\eta/(2\cdot 2^{|F|}\cdot\#\text{cubes})\) for suitable choices. It is semialgebraic. The copies \(E+\gamma\), \(\gamma\in F_0\), are disjoint. Since there are fewer active equations than variables, choose a nonzero real kernel vector \((a_\gamma)\) whose coefficients sum to zero in each of the cosets for each \(i\). In particular their total is zero and there are coefficients of both signs.

On these copies, for \(x\in E\) replace the tuple of values by
\[
     f_{\rm new}(x+\gamma)=f(x+\gamma)-t(x)a_\gamma,
       \qquad t(x)=\min_{\delta:\,a_\delta>0}\frac{f(x+\delta)}{a_\delta}.
\]
All values stay nonnegative, and each tuple loses at least one previously positive site. No other sites change, and the loss of volume is at least \(|E|\), using the disjoint copies and integration in \(x\). The correction translates the **same** function \(t\,1_E\) by each \(\gamma\); its periodizations vanish because coefficients sum to zero in each coset. The minimum, restrictions and translations preserve semialgebraicity. Thus the claimed finite sequence exists by the uniform progress bound.

A bounded semialgebraic set has boundary of Lebesgue measure zero, by finite cell decomposition. In particular at the end of the sequence the closure of the nonzero set is a compact carrier of volume at most \(V+\eta\). For the smooth assertion use \(\eta<\varepsilon\) and convolve with a nonnegative smooth unit-integral mollifier of sufficiently small compact support. Periodizations stay unchanged and outer parallel neighborhoods of the compact carrier have volume decreasing to its volume.

For the exact bound (1), iterate finite sequences with \(\eta=2^{-j}\), starting each sequence at the preceding output. Their compact carriers \(K_j\), closures of their nonzero sets, are nested, since the edits never enlarge those sets. They satisfy \(|K_j|\le V+2^{-j}\). Every output \(f_j\) satisfies \(0\le f_j\le\min_i 1/v_i\) a.e. by nonnegativity and the periodizations. A weak-* limit point in \(L^\infty(B)\) therefore preserves nonnegativity and all periodizations: testing a periodization against any \(L^1(D_i)\) function is exactly testing \(f_j\) against its periodic extension restricted to \(B\), which is integrable. The limit vanishes off every \(K_j\), since all sufficiently late \(f_j\) do, hence it has closed essential support in their compact intersection. Continuity of volume from above gives (1).