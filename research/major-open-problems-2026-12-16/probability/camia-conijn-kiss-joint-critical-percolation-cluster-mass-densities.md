# Joint densities for the masses of macroscopic planar percolation clusters

## 1. Results and relation to earlier work

Use critical site percolation on the triangular lattice of mesh \(R^{-1}\), \(R\to\infty\), in the fixed unit square \(D\) with closed boundary condition (clusters are the connected components using only sites in the square). Write \(a=5/48\), \(d=2-a=91/48\), and use the exact mass normalizer \(s_R=R^2\pi_1^{1/R}(1/R,1)\) of Camia–Conijn–Kiss. In particular \(s_R\asymp R^d\), by the critical one-arm bound of the cited R404 inputs; the proof does not switch the normalization to one with a different arm constant. A cluster \(C\) has geometrical carrier \(C\) (joined lattice edges or a cell realization with vanishing mesh error) and measure \(\mu_C=s_R^{-1}\sum_{x\in C}\delta_x\); its normalized mass is \(v_C=\mu_C(\overline D)\). Use the same notation for continuum carriers and measures in the limit.

**Theorem A.** The continuum masses of the largest \(k\) clusters, in decreasing order, have a joint law absolutely continuous with respect to \(k\)-dimensional Lebesgue measure, for every fixed \(k\). More generally, for each fixed Lebesgue-null Borel \(E\subset (0,\infty)^k\), almost surely no ordered tuple of \(k\) distinct positive-mass continuum clusters has its mass vector in \(E\). In particular any measurable selection of distinct positive-mass clusters has an absolutely continuous joint mass law, even if the selection depends on the masses.

**Theorem B (local theorem before selection).** Fix \(k\), \(0<\delta<1/100\), and a bounded continuous nonnegative \(h\) on \(\overline D^k\), supported where every coordinate is at norm-distance at least \(10\delta\) from \(\partial D\) and pairwise distances are at least \(10\delta\). Here and below use the supremum norm in triangular-lattice coordinates, with its corresponding distance to the boundary. Let \(\chi\) be a continuous nondecreasing function, zero on \((-\infty,1]\) and one on \([2,\infty)\). Write \(r_C(x)=\max_{y\in C}\|x-y\|\) and
\[
 W_{\delta,h}(C_1,\ldots,C_k)=
 \int h(x_1,\ldots,x_k)\prod_i \chi\!\left(r_{C_i}(x_i)/\delta\right)
                   d\mu_{C_1}(x_1)\cdots d\mu_{C_k}(x_k).
 \tag{1}
\]
The mean weighted factorial measure \(\nu_R=\mathbb E\sum_{(C_1,\ldots,C_k)\ {\rm distinct}} W_{\delta,h}\,\delta_{(v_{C_1},\ldots,v_{C_k})}\) has a continuum analogue \(\nu\). It has a bounded \(C^\infty\) density \(g\) on \(\mathbb R^k\), with bounded derivatives of every fixed order. With \(q_R(\mathbf n)=\nu_R(\{\mathbf n/s_R\})\), extended by zero to the integer lattice, for every fixed mixed forward-difference multi-index \(\alpha\),
\[
 \sup_{\mathbf n\in\mathbb Z^k}
 \left|s_R^{k+|\alpha|}\Delta^\alpha q_R(\mathbf n)
                     -\partial^\alpha g(\mathbf n/s_R)\right|\longrightarrow0. \tag{2}
\]
The smoothness and exact local limit in B are for the unranked, cutoff, tagged intensity. A claims absolute continuity, not smoothness or a local limit, for sorted masses.

The prior continuum weak convergence of these clusters and their measures is [Camia–Conijn–Kiss, Theorems 3.1, 7.1, 8.2 and 10.1](https://arxiv.org/pdf/1507.01371#page=9). Their discussion after Theorem 3.1 records lack of atoms, support and upper tails, using [van den Berg–Conijn (2012)](https://arxiv.org/abs/1208.4014), [van den Berg–Conijn (2013)](https://arxiv.org/abs/1310.2019), and [Kiss (2014)](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/view/3438.html). In particular van den Berg–Conijn already use attached circuits and macroscopic interval deconcentration for gaps; neither absolute continuity nor the lattice-scale multivariable result is the same conclusion. The local frequency/reservoir input below is taken from [Kiwi R404 FISHER §§2–4](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/FISHER.md), not claimed here as a new single-root smoothing theorem. The new form uses simultaneous independent reservoirs for several distinct clusters and passes from a weighted factorial law to actual ranked masses without conditioning on a rank.

## 2. Simultaneous local smoothing with disjoint tag balls

Use unit lattice coordinates in this paragraph; tagged positions \(x_i\) are the corresponding scaled coordinates. For a fixed admissible tag tuple from the support of \(h\), fix cut radii \(\delta\le r_i\le2\delta\), and let \(E_{\bf x,\bf r}\) be the event that the clusters of these tags are distinct, and each tag has an open path within \(D\) to norm-distance \(r_i\) from itself (round up to the nearest layer). This last event is equivalent to \(r_{C_i}(x_i)\ge r_i\): stop a path to any point beyond the layer at its first hit. The tests take place in the mutually disjoint \(2\delta+O(R^{-1})\) balls, entirely inside \(D\).

Choose a dyadic unit-lattice radius \(b\in[\delta R/8,\delta R/4]\) at each tag. Here is the precise local consequence of FISHER §§2–4 used inside \(B_b\). For any lattice frequency \(\theta\in[-\pi,\pi]\) one can reveal the exterior of a deterministic grid's outermost open circuits, with all withheld strict interiors in the annulus \(B_{7b/8}\setminus B_{b/8}\). Each withheld circuit has independent interior product bits given the record. When \(b|\theta|^{1/d}\) is large, use boxes of radius \(t\asymp|\theta|^{-1/d}\) (fixed microscopic boxes at high frequencies). The count \(J\) of circuits joined to the tag **locally inside \(B_b\)**, and the one-arm event \(L\) to layer \(b\), are measurable on that record: reroute excursions along the open circuit. On an attached circuit the characteristic function of its interior mass joined to the circuit has modulus at most \(1-c_1\). Further,
\[
 \mathbb P(L)\le C b^{-a},\qquad
 \mathbb P(L,J<c_2 b/t)\le C b^{-a}e^{-c_3 b/t}.
 \tag{3}
\]
Indeed FISHER's four rectangular crossing tests lie between radii bounded fractions of \(b\). Its representative argument bounds failure for *every* such crossing component by \(C e^{-c_3 b/t}\) using fresh strips disjoint from the tag's initial arm to \(b/10\). The attachment strips stay inside \(B_b\) when the fixed required \(b/t\) is large: the top of the crossing rectangle is \(3b/4\) and all excursions are within \(16t\) of it. Thus the same proof allows local attachment and needs only reach to \(b\), not a shell upper bound. The representative and strip tests prove a probability bound; their outcomes are not conditioned upon in the reveal. For \(b|\theta|^{1/d}\) bounded, use no circuits and the one-arm upper bound alone. The upshot is
\[
 \mathbb E[1_L(1-c_1)^J]\le C b^{-a}\exp(-c b|\theta|^{1/d})
 \tag{4}
\]
with this convention also at zero frequency.

For the \(i\)-th tag use the grid appropriate to its own frequency \(\theta_i\), and reveal everywhere in \(D\) except the selected interiors in all tag balls. These interiors are jointly independent conditionally on the record, since the outermost choice is certified on and outside the circuit in each disjoint box. The event \(E_{\bf x,\bf r}\) is exterior measurable. Indeed distinctness of the tag clusters is connectivity between exterior vertices; the extra local-layer arm tests can be rerouted on the open circuits, all fully within their localization balls. The tag and the tested layer are not hidden. Global connectivity of every circuit to every tag is measurable on the same record; a circuit connected globally to a tag's cluster contributes exactly its connected interior mass to that cluster. A single hidden circuit cannot contribute to two different tag clusters on the distinctness event. In particular the \(J_i\) locally attached circuits in \(B_b(x_i)\) contribute to cluster \(i\), regardless of whether that cluster connects to additional circuits in other balls. The latter factors can only decrease the conditional modulus. Thus, writing \(V_i\) for the lattice sizes, conditional factorization and (4) yield
\[
 \begin{split}
 \left|\mathbb E\left[1_{E_{\bf x,\bf r}}\exp(i\sum_i\theta_i V_i)\right]\right|
 &\le \mathbb E\left[\prod_i 1_{L_i}(1-c_1)^{J_i}\right]\\
 &=\prod_i\mathbb E[1_{L_i}(1-c_1)^{J_i}]
 \le C_{\delta,k} R^{-ak}\exp(-c_\delta R\sum_i|\theta_i|^{1/d}).
 \end{split} \tag{5}
\]
Only the local factors on the first line are multiplied unconditionally: they use disjoint \(B_b\)'s. In particular there is no assertion that the cluster distinctness events or future external connections are independent.

Each factor of \(\chi\) in (1) is the mixture of the layer-reach indicators over \(r_i/\delta\) with Stieltjes law \(d\chi\) on \([1,2]\). In the lattice expansion of \(W_{\delta,h}\) sum over all deterministic tags, with multiplier \(s_R^{-k} h(\mathbf x)\). The cluster tuple for a given tagged tuple is unique when its clusters are distinct. There are \(O(R^{2k})\) tagged tuples. Since \(d+a=2\), applying (5) with \(\theta_i=\xi_i/s_R\) gives
\[
 |\widehat\nu_R(\boldsymbol\xi)|\le C_{\delta,k,h}
                \exp(-c_{\delta}\sum_i|\xi_i|^{1/d}),\qquad
 |\xi_i|\le \pi s_R. \tag{6}
\]

## 3. Identifying the smoothed law

We justify expectation convergence \(\nu_R\Rightarrow\nu\) rather than assuming it from weak convergence of random measures. Every cluster that can contribute to (1) has diameter at least \(\delta\). For each fixed \(m\), the total normalized mass of clusters of diameter at least \(\delta\) has uniformly bounded \(m\)-th moment. Indeed every vertex of such a cluster has an arm of length at least \(\delta R/2\) in the unit-lattice coordinates. For \(j\le m\) distinct test vertices take disjoint one-arm neighborhoods with radii a fixed fraction of the smaller of this scale and their nearest-neighbor separation; use the trivial bound for microscopic radii. The product one-arm bound then gives the nearest-neighbor integrability estimate. Here are details of the uniform summation: after scaling by \(R\), the integrand is bounded by a constant times \(\prod_i[\delta^{-a}+\sum_{j\ne i}(\|x_i-x_j\|+R^{-1})^{-a}]\). Expand this product and orient the chosen kernel edges from \(i\) toward \(j\). There is at most one outgoing edge at every vertex; iteratively sum leaves using the uniform row \(L^1\) bound with the \(R^{-2}\) counting measure. The remaining components are cycles; eliminate one vertex per cycle by the uniform row \(L^2\) bound and Cauchy–Schwarz, then the path that remains by the \(L^1\) bounds. The row \(L^2\) bound is finite because \(2a<2\), and includes coincident mesh cells. The missing factors \(R^{-aj}\) are exactly compensated by \(R^{2j}/s_R^j\). Tuples with repeated vertices reduce to falling-factorial moments of smaller order, supplying the moment bound as asserted.

For bounded continuous mass tests, the tuple sum with (1) converges in probability under the CCK coupling, using their simultaneous matched geometry/measure convergence for clusters above a smaller fixed positive diameter cutoff (e.g. any allowed cutoff below \(\delta/2\)). To see continuity of the integrand, the map \(r_C(x)\) is jointly Lipschitz in the tag position and Hausdorff carrier, and the measures converge weakly on the compact square. Clusters approaching the boundary of the positive-support cutoff give zero when the radius remains below \(\delta\), and cannot affect the limit at the smaller diameter cutoff. The number of clusters with diameter at least that fixed cutoff is tight (also follows from RSW and BK for disjoint fixed-scale crossings using a finite mesh); the limiting number is finite. Uniform integrability of the tuple sum follows from the moment bound just proved, since its magnitude is bounded by a fixed multiple of the \(k\)-th power of the total mass above the diameter cutoff. This proves weak convergence and identifies \(\nu\) as the corresponding continuum weighted factorial measure.

Now (6) passes to \(\widehat\nu\) at each fixed frequency. For every fixed \(\alpha\) this characteristic function times \(\prod_i|\xi_i|^{\alpha_i}\) is integrable. The Fourier inversion theorem for finite measures therefore gives a bounded smooth density with bounded derivatives. In discrete inversion for \(q_R\), rescale the frequency to \(\boldsymbol\xi\) and multiply by the mixed differences. Each factor is \(s_R(e^{-i\xi_i/s_R}-1)\) times the inverse-kernel phase convention, and is bounded by \(|\xi_i|\) and tends to \(-i\xi_i\). Extend the inverse integrands by zero off \([-\pi s_R,\pi s_R]^k\). Equation (6) and weak convergence yield \(L^1\) convergence of these integrands by dominated convergence. The remaining phase has modulus one uniformly in the target lattice point, so this is precisely (2).

## 4. Removing tags for joint absolute continuity

For completeness the limiting measures of all nontrivial continuum clusters are nonatomic and put no mass on \(\partial D\). For atomlessness, at the mesh level the expectation of the sum over all clusters of the pair mass at distances at most \(\varepsilon\) is at most
\[
  Cs_R^{-2}R^2\sum_{r\le C\varepsilon R}(1+r)^{1-2a}
         \le C(\varepsilon^{2-2a}+R^{-2+2a}).
\]
Here two vertices in one cluster require disjoint arms at a fixed fraction of their separation, and the same bound includes diagonal mesh points. First use a continuous cutoff near the pair diagonal and pass to the limit for clusters above any fixed positive diameter cutoff by CCK and Fatou's lemma. Let \(\varepsilon\downarrow0\) and then exhaust the nontrivial clusters. For the boundary, every vertex in a cluster of diameter at least \(\delta_0>0\) has a \(\delta_0/2\)-arm around itself. Hence the expected normalized mass from those clusters in a boundary strip of width \(\varepsilon\) is at most \(C_{\delta_0}(\varepsilon+R^{-1})\), by summing the one-arm upper bound over the strip. Use continuous cutoffs, CCK and Fatou again, then exhaust positive diameters. The positive-mass clusters in CCK are nontrivial: their top-mass construction uses positive-diameter clusters, and its Lemma 10.3 precludes a positive mass from clusters with diameter tending to zero. The known top-\(k\) limit masses are positive.

Take a deterministic sequence \(\delta_j\downarrow0\) and continuous \(h_j\in[0,1]\) supported as in (1), equal to 1 when the boundary and pairwise separations are at least \(20\delta_j\). For any ordered tuple of distinct nontrivial positive-mass continuum clusters, its product measure gives full mass to tag positions in the interior with distinct coordinates, by the boundary and nonatomicity statements. For each of these tags the corresponding \(r_C(x)\) is strictly positive (indeed at least half the diameter). Consequently \(W_{\delta_j,h_j}\to\prod_i v_{C_i}>0\) for every such tuple, by bounded convergence. If \(E\) is Lebesgue-null, each cutoff's mean weighted count of tuples with mass vector in \(E\) vanishes by B. The counts are nonnegative, so almost surely they all vanish for this countable sequence of cutoffs. The eventual positive weight of every legitimate tuple then excludes \(E\) for them all on the same event. This proves A without asking the revelation to determine ranks.
