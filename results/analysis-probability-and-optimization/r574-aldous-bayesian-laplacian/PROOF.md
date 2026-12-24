# A fixed logarithmic-time profile for the Bayesian Laplacian gap

Research draft. This is a one-time posterior theorem on high-girth, spectrally optimal regular graph sequences, not a solution for arbitrary underlying networks.

## 1. Source, observation law, and result

[Aldous, “Spectral gap of Bayesian graph Laplacian”](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html), items (i) and (ii), asks about concentration of the posterior spectral gap and the observation time needed to approximate the true one. The question was cited explicitly in [Eriksson, §7, p. 27, January 2025](https://arxiv.org/pdf/2501.09511v1#page=27). The problem page refers to the 2018 [Aldous–Li imperfectly observed network model](https://www.stat.berkeley.edu/~aldous/Papers/aldous_li.pdf). We take the known simple-graph support and all true edge rates equal to one. The Poisson count of an edge at any given time \(t\) is \(N\sim\mathrm{Pois}(t)\); the sampled posterior weight conditional on \(N\) is
\[
W_{t,\beta}\mid N\ \sim\ \mathrm{Gamma}(N+1,\ \text{rate }t+\beta),\qquad \beta\ge0\ \text{fixed}.
\tag{1}
\]
The gamma shape is \(N+1\), not \(N\). The normalized flat-prior density at \(t>0\) is \(t\,p(N;tw)\), with \(p\) the Poisson mass; the factor \(t^{-1}\) printed on the problem page does not give a probability density. We use both this flat-prior convention (\(\beta=0\)) and the exponential prior of rate one (\(\beta=1\)), which also gives the page's specified \(\mathrm{Exp}(1)\) law at \(t=0\). For \(\beta>0\) general, the prior is exponential of rate \(\beta\). Neither the theorem nor its proof requires a coupling of posterior samples at different times.

For a graph with nonnegative edge weights \(w\), use \(L_w\) for the **positive, unnormalized** Laplacian on counting measure, with quadratic form
\[
  \langle f,L_w f\rangle=\sum_{e=xy}w_e|f(x)-f(y)|^2.
\]
The sum counts each unoriented edge once. On a finite connected graph with positive weights \(\lambda_2(L_w)\) denotes its first eigenvalue orthogonal to the constants. Let \(\mathbb T_d\) be the infinite \(d\)-regular tree, \(d\ge3\), and put
\[
 \lambda_d=d-2\sqrt{d-1},\qquad J(u)=(1-\sqrt u)^2\quad(u\ge0).
\]
For \(B\ge0\) define
\[
 F_d(B)=
 \inf_{\substack{0\le w_e\le1,\ w=1\ \text{off a finite set}\\
                 \sum_{e\in E(\mathbb T_d)}J(w_e)\le B}}
 \inf\sigma_{\ell^2(\mathbb T_d)}(L_w).
\tag{2}
\]

**Theorem.** Let \(G_n\) be deterministic connected simple \(d\)-regular graphs of size \(n\to\infty\) (a subsequence of sizes is allowed) with girth tending to infinity and
\[
  \liminf_{n\to\infty}\lambda_2(L_{G_n})\ge \lambda_d .
\tag{3}
\]
On the edges of \(G_n\), run the independent one-time count and posterior sampling (1), at \(t=t_n>0\). For every \(c\in(0,\infty)\) with \(t_n/\log n\to c\),
\[
  \lambda_2(L_{W_{t_n,\beta}})\ \longrightarrow\ F_d(1/c)
  \qquad\text{in probability and in }L^1.
\tag{4}
\]
In particular the gap concentrates in absolute difference from its expectation. The true unweighted gap tends to \(\lambda_d\). The variational value satisfies
\[
 F_d(B)=0\ \Longleftrightarrow\ B\ge d.
\tag{5}
\]
Thus the fixed-\(c\) limit vanishes exactly for \(c\le 1/d\); this does not assert a finite-size rate or a critical-window law. If one conditions on the Poisson observations, the posterior mass outside any fixed neighborhood of the limit in (4) tends to zero in probability over the observations.

The class (3) includes high-girth Ramanujan families of suitable fixed degrees, for example classical [Lubotzky–Phillips–Sarnak families](https://math1.math.huji.ac.il/~alexlub/PAPERS/ramanujan%20graphs/ramanujanGraphs.pdf). The assertion is conditional only on the two explicit graph hypotheses and does not require an existence claim in every degree.

## 2. Edge probabilities and deterministic preparations

Writing \(Z_t=(t+\beta)W_{t,\beta}\), its moment-generating function at \(s<1\) is exactly
\[
  \mathbb E e^{s Z_t}=(1-s)^{-1}\exp\{t[(1-s)^{-1}-1]\}.
\tag{6}
\]
Indeed it is the sum of \(N+1\) independent unit-rate exponential variables conditionally on \(N\). In particular the normalized log moment-generating function of \(tW_{t,\beta}\), divided by \(t\), tends to \(\ell(s)=s/(1-s)\), locally with its first two derivatives on \(s<1\). Its convex dual on \(u\ge0\) is \(J(u)\): for \(u>0\), the maximum of \(su-\ell(s)\) is attained at \(s=1-u^{-1/2}\), and for \(u=0\) it is the limit at \(s\to-\infty\).

We record only two consequences, for a fixed number \(k\) of independent edge weights. For every compact \(K\subset[0,\infty)^k\),
\[
 \limsup_{t\to\infty} t^{-1}\log\mathbb P((W_1,\ldots,W_k)\in K)
 \ \le\ -\inf_{u\in K}\sum_{i=1}^k J(u_i).
\tag{7}
\]
For every vector \(u\in(0,\infty)^k\) and open neighborhood \(U\) of \(u\),
\[
 \liminf_{t\to\infty} t^{-1}\log\mathbb P((W_1,\ldots,W_k)\in U)
 \ \ge\ -\sum_{i=1}^k J(u_i).
\tag{8}
\]
For (7), at each \(u\in K\) select \(s_i<1\) making \(\sum_i[s_i u_i-\ell(s_i)]\) within any prescribed positive error of \(\sum_iJ(u_i)\). Exponential Markov gives a bound on a small neighborhood of \(u\), where \(\sum_i s_i W_i\) has a uniform lower bound. Use a finite cover and let the error tend to zero. For (8), tilt by \(e^{t\sum_i s_i W_i}\) with each optimizing \(s_i\) at \(u_i>0\). By (6) the tilted means converge to \(u_i\), and the tilted variances are \(O(1/t)\). In any fixed small box around \(u\) contained in \(U\), undoing the tilt costs at most \(\exp[-t(\sum_i J(u_i)+O(\mathrm{diameter})+o(1))]\). Shrinking the box proves (8). Only the upper bound uses neighborhoods of zero.

Both for the tree and degree-\(d\) finite graphs, the unit-weight Laplacian has operator norm at most \(2d\). More generally two bounded weighted Laplacians with the same support differ in operator norm by at most \(2d\) times the supremum norm of their weight difference. On the tree the bottom of \(L_1\) is \(\lambda_d\). To see this, root the tree and put \(h(x)=(d-1)^{-|x|/2}\). The sum of neighboring \(h\)'s divided by \(h(x)\) is \(2\sqrt{d-1}\) off the root and \(d/\sqrt{d-1}\le2\sqrt{d-1}\) at the root. Schur's test bounds the adjacency norm from above by \(2\sqrt{d-1}\). The radial functions equal to \(h\) on levels \(1,\ldots,R\) and zero elsewhere have adjacency Rayleigh quotients \(2\sqrt{d-1}(R-1)/R\), giving the reverse bound. Transplant such a fixed-radius function to \(G_n\) and subtract its average. The energy is unchanged and the correction to the squared norm is \(O(1/n)\) for each fixed \(R\). This gives the matching upper limit on the true gap in (3), and hence its convergence.

In (2) all weights can be increased towards one by shrinking the deficits \(v_e=1-\sqrt{w_e}\). If \(B'\ge B\) and a pattern satisfies \(\sum v_e^2\le B'>0\), replace \(v_e\) by \(\sqrt{B/B'}\,v_e\). Its new cost is at most \(B\), and its weights change by at most \(2(\sqrt{B'}-\sqrt B)\) in supremum norm. Consequently
\[
  0\le F_d(B)-F_d(B')\le4d(\sqrt{B'}-\sqrt B).
\tag{9}
\]
If \(B>0\), an arbitrary finite pattern admissible in (2) can also be approximated in operator norm by patterns of strictly smaller cost than \(B\) and with all weights strictly positive, by multiplying all deficits by a factor tending to one from below.

## 3. Upper bound: a favorable finite pattern occurs

Set \(B=1/c\) and fix \(\epsilon>0\). Choose a weight profile in (2) and a unit finitely supported test function \(f\) whose weighted Rayleigh quotient is less than \(F_d(B)+\epsilon\). Such test functions suffice for any fixed profile, since the weighted operator is bounded on \(\ell^2\). By slightly reducing the defects we may use strictly positive weights and strict cost \(a<B\) without exceeding \(F_d(B)+2\epsilon\). Keep only the weights on edges incident to the support of \(f\); on this finite list their cost is still at most \(a\), and the other weights do not affect the test.

Require these edges to lie in a sufficiently small open neighborhood of the prescribed weights, so the quotient stays below \(F_d(B)+3\epsilon\). For all sufficiently large \(n\) the tree neighborhood containing these edges occurs at each root of \(G_n\). A greedy choice gives at least \(n/C\) disjoint such neighborhoods, with \(C\) depending on \(d\) and the fixed radius only. By (8), each has probability at least \(n^{-c(a+o(1))}\) in the logarithmic sense: for any fixed \(a<a'<1/c\) and all large \(n\) it is at least \(n^{-c a'}\) after absorbing \(t_n/\log n-c\) in the slack. The events for disjoint neighborhoods are independent. Thus with probability tending to one at least one occurrence exists. Transplant \(f\) there, subtract its average, and use the resulting test in \(\mathbf1^\perp\); the squared norm is \(1-|\sum f|^2/n\), and the quadratic form did not change. This proves the upper bound in probability in (4).

## 4. Lower bound: independent rare defects cannot cooperate at fixed accuracy

Fix \(0<\lambda<F_d(B)\); if \(F_d(B)=0\), no lower bound other than positivity is needed. Write \(\Delta=F_d(B)-\lambda\), and choose constants \(\eta\in(0,1)\) and \(\delta>0\), both small enough that
\[
  2d\eta+4d(\sqrt{B+\delta}-\sqrt B)<\Delta/2 .
\tag{10}
\]
Take \(a_0=1-\eta\). Every tree profile with background \(a_0\), exceptional weights in \([0,a_0]\) on a finite set \(S\), and \(\sum_{e\in S}J(w_e)\le B+\delta\), has weighted operator bottom at least \(\lambda+\Delta/2\). In fact replace the background by one, apply (2) and (9), and lower the background back to \(a_0\) at operator cost at most \(2d\eta\).

On \(G_n\), lower all weights exceeding \(a_0\) to \(a_0\); this can only decrease the gap. Write
\[
 H_n=a_0L_{G_n}-\lambda I\quad\text{on }\mathbf1^\perp,\qquad
 H_{\mathbb T}=a_0L_1-\lambda I.
\]
Both are positive invertible for large \(n\), since (10) and \(F_d(B)\le\lambda_d\) imply \(a_0\lambda_d>\lambda\), and then (3) applies. With an arbitrary orientation of each edge \(e=xy\), put \(b_e=\mathbf1_x-\mathbf1_y\). Call the edges with \(W_e<a_0\) bad. For each bad edge take the column \(b_e\sqrt{a_0-W_e}\) of the matrix \(M_n\). The shifted truncated Laplacian on \(\mathbf1^\perp\) is \(H_n-M_nM_n^*\), and \(\|M_n\|^2\le2d\).

We first compare the defect matrices on the tree. If \(M_S\) is the analogous column operator for any of the tree profiles above, then
\[
 H_{\mathbb T}-M_S M_S^*\succeq(\Delta/2)I,\qquad
 \|M_S^*H_{\mathbb T}^{-1}M_S\|\le
 1-\Delta/(2\|H_{\mathbb T}\|).
\tag{11}
\]
For the norm inequality, conjugate the first by \(H_{\mathbb T}^{-1/2}\) and use \(H_{\mathbb T}^{-1}\succeq\|H_{\mathbb T}\|^{-1}I\); the two positive products of \(H_{\mathbb T}^{-1/2}M_S\) have the same norm.

Choose \(a<\lambda_d\) with \(a_0 a>\lambda\). For all large \(n\) the spectrum of \(L_{G_n}\) on \(\mathbf1^\perp\) and the spectrum of \(L_1\) on the tree are inside \([a,2d]\). Uniformly approximate \(x\mapsto(a_0x-\lambda)^{-1}\) on this interval by a real polynomial \(P\) of fixed degree \(D\) so accurately that
\[
 4d\max_{x\in[a,2d]}|P(x)-(a_0x-\lambda)^{-1}|<\Delta/(2\|H_{\mathbb T}\|).
\tag{12}
\]
The value of \(P\) at zero is irrelevant: every finite-graph incidence column lies in \(\mathbf1^\perp\). On the graph of all edges of \(G_n\), join distinct edges if the minimum graph distance between their endpoints is at most \(D\). This auxiliary graph has bounded degree depending only on \(d,D\). The matrix
\[
        M_n^*P(L_{G_n})M_n
\tag{13}
\]
is exactly block diagonal across components of the subgraph induced by bad edges. Indeed a polynomial of degree \(D\) in the graph Laplacian has no entries at graph distance greater than \(D\).

With probability tending to one, the following two statements hold simultaneously:
* each bad-edge component has fewer than \(k\) edges, for a fixed sufficiently large \(k=k(d,D,\eta,c)\);
* its rate cost, \(\sum_{e\in S}J(W_e)\), is at most \(B+\delta\).

For the first statement, any component of size at least \(k\) contains a connected \(k\)-set in the auxiliary graph. The number of candidate \(k\)-sets is \(O(n)\) for fixed \(k,d,D\), by rooting a depth-first walk in a bounded-degree graph. Each such set consists entirely of bad edges with probability at most \(n^{-ckJ(a_0)+o(1)}\) by (7) on \([0,a_0]^k\), since \(J\) decreases there. Choose \(ckJ(a_0)>1\). For the second statement, for each size \(j<k\), the counting bound is again \(O(n)\); apply (7) to the compact subset of \([0,a_0]^j\) with rate cost at least \(B+\delta\). The union bound goes to zero since \(c(B+\delta)>1\). No conditioning on a random component is used in either estimate.

Now fix a realization with these properties. Each component is contained in a ball of radius bounded in terms of \(k,D\): traverse a spanning tree in the auxiliary graph and join closest endpoints by graph paths of length at most \(D\), also adjoining the component edges themselves. Enlarge the ball radius by \(D+1\); for all large \(n\) this fixed ball is a tree ball by the girth hypothesis. Every walk of length at most \(D\) contributing to (13) between incidence columns of the component lies in that ball; the unweighted Laplacian diagonals are \(d\). Thus its whole block in (13) is exactly the corresponding block \(M_S^*P(L_1)M_S\) on \(\mathbb T_d\), up to arbitrary independent orientation signs on the columns. The comparison in (11) applies to this tree \(S\), with its actual exceptional edge weights and constant background \(a_0\) everywhere else.

By the functional calculus, replacing the tree inverse by its polynomial approximation costs in defect-matrix norm at most \(2d\) times the approximation error. The same is true when replacing the polynomial by \(H_n^{-1}\) in the full finite defect matrix; here the uniform bound \(\|M_n\|^2\le2d\) is essential, rather than any bound on the number of blocks. Hence (11)–(13) give \(\|M_n^*H_n^{-1}M_n\|<1\). This also holds trivially if there are no bad edges. Conjugating by \(H_n^{-1/2}\) now gives \(H_n-M_nM_n^*\succeq0\). The original gap is therefore at least \(\lambda\) on an event of probability tending to one. Letting \(\lambda\) approach \(F_d(B)\) proves the lower bound.

## 5. Expectation, threshold, and scope

By (6) or the compound Poisson representation, \(\mathbb E W_{t,\beta}=(t+1)/(t+\beta)\) and \(\operatorname{Var}(W_{t,\beta})=(2t+1)/(t+\beta)^2\). The average of the \(n-1\) nonzero eigenvalues bounds the gap:
\[
 0\le\lambda_2(L_W)\le\frac{2}{n-1}\sum_{e\in E(G_n)} W_e .
\]
The right side is bounded in \(L^2\) for \(t=t_n\to\infty\), since \(|E(G_n)|=nd/2\) and the edge moments are bounded. In particular the gaps are uniformly integrable, proving the \(L^1\) assertion and expectation convergence. If \(\Pi_n\) is the conditional posterior, the expectation over the observations of \(\Pi_n(|\lambda_2-F_d(B)|>\epsilon)\) tends to zero by (4), giving the stated conditional-in-probability conclusion by Markov.

For (5), if \(B\ge d\) set the \(d\) edges incident to a fixed vertex to zero; its point mass has zero energy and the pattern costs \(d\). Conversely, for \(B<d\) select \(u>0\) so small that \(d(1-\sqrt u)^2>B\). Every profile in (2) then has at most \(d-1\) edges of weight less than \(u\). Delete those edges. In the original tree any nonempty finite vertex set \(A\) has edge boundary at least \((d-2)|A|+2\), since the number of internal edges is at most \(|A|-1\). The graph remaining after these deletions has boundary at least \((d-2)|A|+2-(d-1)\ge |A|\). If \(g\ge0\) has finite support, summing these boundary bounds over the level sets of \(g^2\) gives
\[
 \sum_{xy\ \mathrm{remaining}}|g(x)^2-g(y)^2|\ge \|g\|_2^2.
\]
By Cauchy–Schwarz the left side is at most
\[
 \left(\sum_{xy\ \mathrm{remaining}}|g(x)-g(y)|^2\right)^{1/2}
 (2d\|g\|_2^2)^{1/2}.
\]
For arbitrary test functions use \(g=|f|\), which does not increase energy. Since every remaining edge has weight at least \(u\), the original weighted tree operator has bottom at least \(u/(2d)>0\), uniformly over the admissible profiles. This proves (5), including the equality case \(B=d\) in the fixed-\(c\) limit; the finite-\(n\) posterior weights themselves are positive.

## 6. A positive exact-consistency plateau

Let \(q=d-1\). Choose an end of \(\mathbb T_d\) and orient edges toward it, so each vertex has one parent \(p(x)\) and \(q\) children. The operator \(Uf(x)=q^{-1/2}f(p(x))\) is an isometry on \(\ell^2\), and \(\|Uf\|_4=q^{-1/4}\|f\|_4\). By expanding the squared norm,
\[
 \langle f,(L_1-\lambda_d)f\rangle
 =\sqrt q\,\|f-Uf\|_2^2
 \ge (q^{1/4}-1)^2\|f\|_4^2 .
\]
For \(f\ge0\), \(\sum_e|\nabla_e f|^4\le d\|f\|_4^4\), since \(|a-b|^4\le a^4+b^4\) for nonnegative \(a,b\). A defect profile of budget \(B\) therefore loses at most \(2\sqrt{dB}\|f\|_4^2\) of energy, by Cauchy–Schwarz and \(1-w_e\le2(1-\sqrt{w_e})\). One may take \(f\ge0\) in the infimum of the Rayleigh quotient because passage to \(|f|\) does not increase weighted energy.

Thus \(F_d(B)=\lambda_d\) at least for \(B\le(q^{1/4}-1)^4/(4d)\). Conversely a point-mass test at the center of a star of equal weight \(u<\lambda_d/d\) gives \(F_d(dJ(u))\le du<\lambda_d\). By continuity and monotonicity (9), the consistency budget \(B_d^*=\max\{B:F_d(B)=\lambda_d\}\) satisfies \(0<B_d^*\le dJ(\lambda_d/d)<d\). Within the fixed logarithmic-time regime of (4), posterior and true gaps have the same limit exactly when \(c\ge1/B_d^*\), including equality. This characterizes the cutoff in terms of (2), not by an explicit value for \(B_d^*\).

## 7. Prior-work boundaries

The [original Aldous–Li paper](https://www.stat.berkeley.edu/~aldous/Papers/aldous_li.pdf) uses frequentist Poisson observations, rather than independent gamma posterior draws or the tree budget (2). Ordinary connectivity of the graph of observed positive counts is a different question: its cuts may vanish exactly, whereas our posterior graph remains connected and the positive gap may nevertheless tend to zero.

Among related extremal-eigenvalue methods, [Lee–Nam, *Extremal spectral behavior of weighted random d-regular graphs*](https://arxiv.org/abs/2306.03479), Theorem 1 and §§2–3, already use a tree variational problem and rare edge clusters for adjacency eigenvalue extremes on random \(d\)-regular graphs, with fixed Weibull-like tails and a growing extreme scale. The observable, background, and defect scale here differ: the Laplacian has a fixed nonzero tree band edge and weighted diagonal, and both its baseline and defects enter the block comparison (11)–(13). [König–Salvi–Wolff](https://doi.org/10.1214/ECP.v17-1820) and [König–Wolff](https://doi.org/10.20347/WIAS.PREPRINT.1829) give random-conductance local-time large-deviation and eigenvalue lower-tail results on lattice boxes; [Flegel](https://arxiv.org/abs/1608.02415) gives localization and small conductance-eigenvalue results for fixed-disorder lattice boxes. [Bapst–Semerjian](https://arxiv.org/abs/1104.5637) study fixed-disorder Lifshitz tails in an infinite-tree spectral setting. These are directly relevant antecedents, not matches to the Poisson–gamma triangular array on deterministic graph sequences. The exact variational profile (2), the fixed logarithmic-time conclusion (4), and the threshold (5) are the scope of this draft. No claim is made about an identified optimizer of (2), spectral fluctuations, arbitrary base graphs, or joint dynamics in observation time.

## Reviewed companion from the December campaign

Full cold read supports exact uniform relative lower envelope for rates bounded below (not incumbent absolute bounded-above threshold), sharp star profile β(c) and path double-log crossover, fixed-time nonconcentration even bounded-degree leaf expanders, leverage sufficiency. Matrix whitened Laplace using rank-one leverage ≤1 and compound-Poisson transform; star tilt and Rayleigh squeeze; triangular resistance truncation, H1 variational path spectral convergence and exponential lower tail central resistance give uniform Lp; expander cut thinning and 2x2 block gap lower bound valid. Incumbent R574 high-girth fixed regular graph profile and all-rate absolute errors distinct. See [aldous-bayesian-laplacian-sharp-recovery](supporting/aldous-bayesian-laplacian-sharp-recovery.md).
