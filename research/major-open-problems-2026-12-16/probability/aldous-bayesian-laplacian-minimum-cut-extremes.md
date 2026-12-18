# Minimum-cut Poisson extremes for Aldous's Bayesian Laplacian

Research draft, not externally refereed.

**Prior and new scope.** [Kiwi R574](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/analysis-probability-and-optimization/r574-aldous-bayesian-laplacian/PROOF.md) already gives the high-girth near-Ramanujan fixed logarithmic-time profile, its vanishing threshold and its positive exact-consistency plateau. The [bounded-degree motif predictor](aldous-bayesian-laplacian-bounded-degree-motif-predictor.md) gives a much broader fixed-logarithmic-time approximation, and [sharp recovery](aldous-bayesian-laplacian-sharp-recovery.md) already gives the all-graph worst-case time envelope and examples of bounded-degree nonconcentration. Their coarse conclusions are not claimed as new. The new statements here are the fixed-law Poisson bottom spectrum at its vanishing scale, the marked intensity for multiple minimum-island shapes/sizes, and the resulting explicit relative-fluctuation laws. The [critical-window companion](aldous-bayesian-laplacian-critical-gumbel.md) separately resolves the finer logarithmic boundary layer; R574 expressly excludes finite-size rates and critical-window laws.

Let \(G_n\) be simple finite graphs on \(n\) vertices, with maximum degree at most \(D\), and with a uniform unweighted edge expansion constant \(h>0\): \(|\partial A|\ge h|A|\) for \(1\le |A|\le n/2\). Suppose their edge connectivity has a fixed value \(b\ge1\). A **minimum island** is the smaller side \(A\) of a minimum edge cut; count each such \(A\) once. For large \(n\), these sets are connected, have \(|\partial A|=b\), and have size at most \(b/h\). Suppose
\[
 n^{-1}\#\{A:\ A\text{ is a minimum island},\ |A|=s\}\longrightarrow \theta_s,
 \qquad \sum_s\theta_s>0.                                      \tag{1}
\]
For example, on any fixed-degree \(D\ge3\) regular expander sequence with girth tending to infinity, \(b=D,\theta_1=1,\theta_s=0\) for \(s>1\): for bounded connected sets the boundary size is \((D-2)s+2\), and expansion bounds the size of any possible cut of size at most \(D\).

**Fixed weight law.** Assign i.i.d. positive conductances with left tail \(F(x)\sim c x^\kappa\) as \(x\downarrow0\), where \(c,\kappa>0\). The positive eigenvalues of the conductance Laplacian, in increasing order \(\lambda_2,\lambda_3,\ldots\), on the scale \(n^{-1/(\kappa b)}\), converge as a point process on bounded intervals to a Poisson process of cumulative intensity
\[
 \Lambda([0,x])=
 \frac{c^b\Gamma(1+\kappa)^b}{\Gamma(1+b\kappa)}
       \left(\sum_s\theta_s s^{b\kappa}\right)x^{b\kappa}.
                                                               \tag{2}
\]
More precisely each fixed bottom eigenvalue is asymptotic in probability, relatively, to the corresponding order statistic of
\(d_A/|A|\), where \(d_A=\sum_{e\in\partial A}W_e\) over minimum islands. If the conductance has a finite positive \(p\)-th moment, the scaled gap has convergence of its \(p\)-th moment as well.

**Bayesian observations.** In [Aldous's *Spectral gap of Bayesian graph Laplacian*](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html), take the known edge support to be these graphs and all true edge rates to be one. On an edge, \(N_e(t)\sim\mathrm{Pois}(t)\), and the posterior weight is \(\mathrm{Gamma}(1+N_e(t),1+t)\) in shape/rate notation (the proper exponential prior giving the stated \(\mathrm{Exp}(1)\) at time zero). For fixed \(t\), (2) holds with \(\kappa=1,c=(1+t)e^{-t}\); in particular the gap is **not** relatively concentrated about its mean even on high-girth expanders with true gap bounded below. As a simple coarse comparison to this fixed-law limit, §4 gives the following collapse/recovery bounds on this explicit class at growing deterministic times with \(t_n/\log n\to\gamma\), complementing but not superseding the stronger prior profiles:
\[
 \begin{array}{ll}
 \gamma\le 1/b: &\lambda_2(G_n(t_n))\longrightarrow0
                   \quad\text{in probability};\\
 \gamma>1/b: &\lambda_2(G_n(t_n))\text{ is bounded below by a fixed positive
                 constant with probability tending to one};\\
 \gamma=\infty: &\lambda_2(G_n(t_n))/\lambda_2(G_n(\infty))
                    \longrightarrow1\quad\text{in probability}.
 \end{array}                                                    \tag{3}
\]
The last line is recovery, not a claim that every finite \(\gamma>1/b\) already gives recovery. For high-girth regular expanders the minimum weighted vertex degree at a finite positive \(\gamma\) has limit \((\sqrt D-\gamma^{-1/2})_+^2\), giving a further obstruction to true-gap recovery whenever this number is below the liminf of the true gaps.

The source's displayed \(t^{-1}p(k;st)\) does not integrate to one in \(s\) (the factor for the flat prior is \(t\), giving shape \(k+1\), rate \(t\)). The conclusions also hold for this normalized flat-prior variant, with \(c=te^{-t}\) at fixed \(t>0\) and the assertions for growing \(t_n\); the literal \(t=0\) reading requires the proper prior. These are statements about marginals and deterministic observation sequences, not an assumed joint coupling of posterior draws at all times. The elementary cutoff argument is included for orientation; the earlier motif predictor is the applicable broader coarse theorem. The min-cut fluctuation theorem is for explicit expanding graphs, not for arbitrary topologies or unknown support. The closest spectral antecedents are [Flegel (2016–2018) on the principal mode in a heavy-tailed lattice conductance model](https://arxiv.org/abs/1608.02415) and [Flegel on finitely many lattice Dirichlet modes](https://arxiv.org/abs/1801.05684). Their weak-star localization is a key parallel, but concerns lattice boxes, zero Dirichlet boundary and a heavy-tail regime; here the intrinsic finite graph is expanding, all \(\kappa>0\) occur, and general minimum edge cuts of multiple sites can dominate. Targeted searches found no exact prior for the expander minimum-cut Poisson law in (2).

## 1. A robust expansion core

Retain exactly the edges with \(W_e\ge\delta_n\), where the deletion probability \(p_n\le n^{-\beta}\) for some fixed \(\beta>1/(b+1)\), and \(p_n\to0\). With probability tending to one, the retained graph consists of a giant \(C\) of size \(n-o(n)\), with uniform unweighted expansion, and vertex-disjoint nonadjacent minimum islands. Each island is connected by retained edges internally, and the islands are exactly the minimum islands with all cut edges deleted.

Here are the uniform bounds. The number of original connected sets of size \(k\) is at most \(nD^{2(k-1)}\), by recording a depth-first spanning-tree walk. For all connected sets of sizes \(K\le k\le n/2\), at least \(hk/2\) cut edges survive with high probability. Otherwise at least half of a cut of size \(j\ge hk\) was deleted, with probability at most \(2^j p_n^{j/2}\le 2^{Dk}p_n^{hk/2}\); sum over \(k\ge K\) with fixed \(K>2/(\beta h)\). Enlarge this fixed \(K\) to exceed \(b/h\). For \(1\le k<K\), an original connected set with at least \(b+1\) cut edges has probability at most \(p_n^{b+1}\) of losing them all, and there are \(O(n)\) such sets. Hence every small retained component is a minimum island. The total number of original minimum islands is \(O(n)\) by the same connected-set bound. The expected number of wholly deleted such cuts is \(O(np_n^b)=o(n)\); thus small components contain \(o(n)\) vertices in probability, and the large-set estimate implies the unique giant.

Any two distinct small minimum islands have distinct cut-edge sets: equality would say their symmetric difference has no boundary, impossible in a connected graph unless the sets are equal or complements. Thus their two cut-edge sets have union of size at least \(b+1\). There are \(O(n)\) pairs of minimum islands overlapping or adjacent in the original graph because their sizes and degrees are bounded. With high probability no such pair has both cuts wholly deleted. This proves nonadjacency, and shows that any wholly deleted minimum island is itself a single retained component: every retained component inside it would be a wholly deleted minimum island, and a strict one would overlap it. A minimum cut's small side is originally connected since otherwise each component contributes at least \(b\) cut edges.

The giant has a fixed positive expansion constant. For any \(S\subseteq C\) of size at most \(|C|/2\), decompose \(S\) into components of the **original** induced graph. Those of size at least \(K\) have retained cut at least \(h/2\) times their size; each smaller component has at least one retained cut edge inside \(C\) because \(C\) is retained-connected. There are no original edges between these components, and no retained edge from \(C\) to an island. Summing gives expansion at least \(\min(h/2,1/K)\) on \(C\). The unweighted edge Cheeger inequality for bounded degree gives a fixed positive gap there. On the retained edges of each bounded-size island there is likewise a fixed positive unweighted gap (use a path of at most \(K-1\) edges between every vertex pair); for a singleton its fluctuation is zero. Multiplication by \(\delta_n\) yields the required internal weighted estimates.

## 2. Cut weights control all the lowest modes

This step is deterministic on the event in §1. Let \(E(u)=\sum_{e=\{a,b\}}W_e(u_a-u_b)^2\), take \(\sum u=0\), and write \(m\) for the mean of \(u\) on \(C\). Write \(\bar u_A=m+a_A\) on an island \(A\), and \(v=u-\bar u_{\rm component}\) on every component of the retained graph. Then
\[
   \|v\|_2^2\le C_0 E(u)/\delta_n,\qquad
   \|v\|_2^2+\sum_A |A|a_A^2=\|u\|_2^2+n m^2.                  \tag{4}
\]
The first inequality is the internal Poincaré estimates, the second the exact mean-zero identity. For every island cut edge the other endpoint is in \(C\); its \(u\)-difference differs from \(a_A\) by \(v_a-v_b\). Since all such edge weights are less than \(\delta_n\) and degree is bounded, the triangle inequality for the edge square norm gives \(\sum_A d_A a_A^2\le C_1 E(u)\). If \(J\) consists of the islands with \(d_A/|A|\le\delta_n'\), then every edge in their cuts has weight at most \(K\delta_n'\), so the same triangle inequality gives the sharper bound
\[
   \left(\sum_{A\in J}d_A a_A^2\right)^{1/2}
       \le E(u)^{1/2}\big(1+C_2\sqrt{\delta_n'/\delta_n}\big).
                                                                 \tag{5}
\]
If \(E(u)\le r_n\|u\|_2^2\), with \(r_n\ll\delta_n'\ll\delta_n\), (4) and the full-cut bound imply
\[
       \sum_{A\in J}|A|a_A^2
           \ge [1-O(r_n/\delta_n+r_n/\delta_n')]\|u\|_2^2.       \tag{6}
\]
Thus \(u\mapsto (\sqrt{|A|}a_A)_{A\in J}\) is injective on every subspace at these low energies and does not shrink the norm appreciably.

For the upper bound on \(\lambda_{j+1}\), use the span of the indicators of the \(j\) smallest cut-rate islands \(d_A/|A|\) minus their global averages. Its energy is \(\sum d_A c_A^2\), since the islands are nonadjacent. Its squared norm is at least \((1-jK/n)\sum |A|c_A^2\), by Cauchy–Schwarz. For the reverse bound, provided these \(j\) lowest modes have energy at most \(r_n\), apply (5)–(6) to their \(j\)-dimensional mean-zero spectral subspace. The min–max principle for the diagonal operator with entries \(d_A/|A|\) on \(J\), applied to the injective image of this subspace, gives \(\lambda_{j+1}\ge(1-o(1))\) times the \(j\)-th smallest such entry. All errors here, including the square-root term in (5), are uniform on a low subspace.

## 3. The fixed-law Poisson limit

Put \(q_n=n^{-1/(\kappa b)}\). For a fixed minimum island of size \(s\),
\[
 \mathbb P\{d_A/s\le q_n x\}
     \sim n^{-1}
       \frac{c^b\Gamma(1+\kappa)^b}{\Gamma(1+b\kappa)}
        s^{b\kappa}x^{b\kappa}.
 \tag{7}
\]
Indeed the normalized measures of \(W_i/y\) on \([0,1]\), divided by \(F(y)\), converge to the law with density \(\kappa u^{\kappa-1}\). Their product mass on \(\sum u_i\le1\) converges, with zero limiting boundary mass, to the displayed gamma ratio by the beta integral. This proves the required convolution tail.

For disjoint fixed mark intervals, expand mixed factorial moments of counts. If all cut-edge sets in a tuple are disjoint, probabilities multiply, and (1) and (7) give the required limiting moments. Tuples with intersecting sets are negligible: put a tuple's cut sets in connected groups under the relation of sharing an edge. Each group of fixed size has \(O(n)\) possible placements, since the graph of cut intersections has uniformly bounded degree. A singleton group requires its \(b\) edges to be \(O(q_n)\); a group of at least two requires at least \(b+1\) distinct edges to be \(O(q_n)\), and distinct groups use disjoint edges. Its probability per placement is thus \(O(n^{-1-1/b})\) rather than \(O(n^{-1})\). The product bound over groups gives \(o(1)\) for every tuple type having a collision. This proves Poisson convergence for every finite list of disjoint mark bins, hence the bottom-order cut-rate limits with intensity (2).

Choose \(\delta_n=n^{-\alpha}\) with \(1/(\kappa(b+1))<\alpha<1/(\kappa b)\). Then \(q_n\ll\delta_n\) and the deletion estimate in §1 holds with some \(\beta>1/(b+1)\). Choose \(q_n\ll r_n\ll\delta_n'\ll\delta_n\). With probability tending to one the first \(j\) min-cut rates are \(o(r_n)\), by their Poisson order-statistic tightness. Their individual edge weights are at most \(K\) times their rates, so the cuts belong to retained islands and to \(J\). Section 2 proves relative agreement of the first \(j\) eigenvalues with the respective rates. For point-process convergence on a bounded interval, let \(j\to\infty\) in the probability the \(j\)-th point lies there; the limiting Poisson count is finite.

For moment convergence of the gap, use a linear-size subcollection of one size class \(s\) with \(\theta_s>0\), with disjoint boundary edge sets (greedy independence in the bounded-degree intersection graph). On every graph, the individual projected indicator test gives \(\lambda_2\le (1-s/n)^{-1}d_A/s\), so the gap is bounded by the minimum over this independent family, times \(1+O(n^{-1})\). Equation (7), with its underlying small-\(y\) two-sided tail bound, gives a stretched-exponential tail \(e^{-c'x^{b\kappa}}\) for the scaled minimum up to \(x=\epsilon_0/q_n\). Above this threshold, bound its \(p\)-moment by \(q_n^{-p}\mathbb E[(d_A/s)^p]\) for one cut times the probability that every other independent cut exceeds \(\epsilon_0\). The latter is exponentially small in \(n\), proving uniform integrability.

## 4. Growing observation times

For \(j\) independent true-rate-one edges at a common \(t\), the unscaled posterior numerator \(Z_t\) in their total weight has law \(\mathrm{Gamma}(j+N,1)\), \(N\sim\mathrm{Pois}(jt)\). Consequently, for \(\xi<1\),
\[
  \mathbb E e^{\xi Z_t}=(1-\xi)^{-j}
                    \exp\{jt((1-\xi)^{-1}-1)\}.
\]
At \(t\to\infty\) this gives, for \(0<x<j\),
\[
  \mathbb P\{ Z_t/(1+t)\le x\}
       =\exp[-t I_j(x)+o(t)],\qquad I_j(x)=(\sqrt j-\sqrt x)^2.   \tag{8}
\]
For the upper estimate take \(\xi=1-\sqrt{j/x}<0\). For the lower, tilt at any \(y<x\), taking \(\xi=1-\sqrt{j/y}\). Under the tilted law the Poisson mean is \(jt/(1-\xi)\), and its exponential summands and the baseline gamma variables have rate \(1-\xi\). The scaled total converges to \(y\) by its \(O(t^{-1})\) variance. On a small interval about \(y\) change the density back; let the interval shrink and \(y\uparrow x\). The same positive-tilt upper bound works for fixed \(x>j\). Replacing \(1+t\) by \(t\) does not affect (8).

For \(0<\gamma\le1/b\), use the same linear independent family of size-\(s\) minimum islands. At any fixed \(0<x<b\) their total-weight lower-tail probability is \(n^{-\gamma I_b(x)+o(1)}\) and \(\gamma I_b(x)<1\), so one exists below \(x\) with high probability. Individual indicator tests and \(x\downarrow0\) give gap collapse. For \(\gamma=0\), the all-zero-count event alone gives probability at least \(e^{-bt} \mathbb P\{\mathrm{Gamma}(b,1)\le x\}\) for the proper posterior total to be at most \(x\); use the same independence. For \(\gamma>1/b\), choose a fixed \(\delta\in(0,1)\) small so that \(\gamma I_1(\delta)>1/b\). Then \(p_n\le n^{-\beta}\) for some \(\beta>1/b\). Section 1 applies, and a union bound \(O(np_n^b)=o(1)\) rules out every island; all retained expansion is in the spanning core and the gap is at least a fixed constant times \(\delta\). For \(\gamma=\infty\), both edge tails of any fixed relative error about one are at most \(e^{-c t}\); a union bound over \(O(n)\) edges gives uniform multiplicative closeness of the whole Laplacian form, hence exact relative gap recovery.

In the high-girth \(D\)-regular case, apply (8) with \(j=D\) to the vertex degrees. A union bound excludes fixed thresholds \(x\) with \(\gamma I_D(x)>1\), and an independent vertex set of size at least \(n/(D+1)\) shows a degree below fixed \(x\) when \(\gamma I_D(x)<1\). Solving the boundary and using nonnegativity gives the stated minimum degree limit, and its projected indicator trial yields the recovery obstruction. This last one-site test is not claimed to give the gap limit at observation times where that limit is positive.