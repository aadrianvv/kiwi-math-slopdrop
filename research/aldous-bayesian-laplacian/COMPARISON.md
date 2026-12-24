# Bayesian versus empirical gap recovery on high-girth regular graphs

Research draft, companion to [the exact posterior profile](PROOF.md). This note compares the posterior with the empirical Laplacian in the model of [Aldous's spectral-gap question](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html) and [Aldous–Li](https://www.stat.berkeley.edu/~aldous/Papers/aldous_li.pdf). It gives deterministic properties of the two limiting profiles, not a fluctuation theorem.

## 1. Profiles and comparison

Let \(d\ge3\), \(\lambda_d=d-2\sqrt{d-1}\), \(J_{\rm B}(w)=(1-\sqrt w)^2\), and \(J_{\rm P}(w)=1-w+w\log w\), with \(0\log0=0\). Write \(F_{\rm B}\) and \(F_{\rm P}\) for the two versions of
\[
 F_J(B)=\inf_{\substack{0\le w_e\le1,\ w=1\ {\rm off\ a\ finite\ set}\\
               \sum_e J(w_e)\le B}}\inf\sigma(L_w),
\tag{1}
\]
on the infinite \(d\)-regular tree under counting measure. The subscript \({\rm B}\) is Bayesian and \({\rm P}\) is the empirical Poisson-count estimator.

The base graph assumptions in [PROOF.md](PROOF.md) are deterministic connected \(d\)-regular graphs of girth tending to infinity with \(\liminf\lambda_2(L_G)\ge\lambda_d\). Let \(t/\log n\to c\in(0,\infty)\), and observe independent \(N_e\sim\mathrm{Pois}(t)\) on the true edges. In addition to the posterior limit from that note, the empirical weights \(N_e/t\) give
\[
 \lambda_2(L_{N/t})\ \longrightarrow\ F_{\rm P}(1/c)
 \quad\text{in probability and }L^1.
\tag{2}
\]
Here the left side is the second eigenvalue counting multiplicity, hence is zero if the empirical graph is disconnected. 
For both rate functions there is a recovery threshold \(B_J^*\in(0,d)\), namely
\[
 F_J(B)=\lambda_d\ \Longleftrightarrow\ 0\le B\le B_J^*,
 \qquad
 F_J(B)=0\ \Longleftrightarrow\ B\ge d.
\tag{3}
\]
The profiles are strictly decreasing between their two plateaus. The recovery thresholds are strictly ordered:
\[
     0<B_{\rm B}^*<B_{\rm P}^*<2B_{\rm B}^*.
\tag{4}
\]
In particular, the positive finite time coefficient \(c_{\rm B}^*=1/B_{\rm B}^*\) for exact asymptotic recovery of the true gap is strictly greater than \(c_{\rm P}^*=1/B_{\rm P}^*\), and strictly less than \(2c_{\rm P}^*\). For all \(B\ge0\) one has
\[
          F_{\rm B}(B)\le F_{\rm P}(B)\le F_{\rm B}(B/2),
\tag{5}
\]
and on \(B_{\rm B}^*<B<d\) the first inequality is strict.

The two collapse profiles approach zero at different rates. Put \(\delta=d-B\downarrow0\), and define
\[
 S_{\rm B}(\delta)=d(1-\sqrt{1-\delta/d})^2,\qquad
 S_{\rm P}(\delta)(1-\log(S_{\rm P}(\delta)/d))=\delta,\quad 0<S_{\rm P}(\delta)<d.
\tag{6}
\]
Then
\[
 \begin{split}
 F_{\rm B}(d-\delta)
    &= S_{\rm B}(\delta)-\frac{S_{\rm B}(\delta)^2}{d(d-2)}
                    +O_d(\delta^{11/2})
       \ \sim\ \frac{\delta^2}{4d},\\
 F_{\rm P}(d-\delta)
    &= S_{\rm P}(\delta)-\frac{S_{\rm P}(\delta)^2}{d(d-2)}
                    +o_d(S_{\rm P}(\delta)^2)
       \ \sim\ \frac{\delta}{\log(1/\delta)} .
 \end{split}
\tag{7}
\]
The thresholds \(B_J^*\) are characterized by (1) and (3), with the strict quantitative comparison (4); no exact numeric expressions for them or optimizer classification are asserted.

## 2. Empirical limit and rate comparison

The log moment-generating function of the empirical edge multiplied by \(t\), divided by \(t\), is \(e^s-1\); its Legendre transform on \([0,\infty)\) is \(J_{\rm P}\), including at zero by \(s\to-\infty\). At \(w>0\) exponential tilting by \(s=\log w\) changes the mean and variance of the count to \(tw\), so the compact-set upper bound and positive-neighborhood lower bound of [PROOF.md](PROOF.md), equations (7) and (8), hold with \(J_{\rm P}\). Each of \(J_{\rm P},J_{\rm B}\) is convex and continuous on \([0,1]\), decreases strictly to zero at one, and equals one at zero. For either \(J\), shrinking weight differences towards one by \(w'=1-\theta(1-w)\) gives \(J(w')\le\theta J(w)\). Thus (1) is continuous: at \(0\le B\le B'\), \(B'>0\), choosing \(\theta=B/B'\) changes the weighted operator in norm by at most \(2d(1-\theta)\). At zero one can also use \(\max_e(1-w_e)\le 1-J^{-1}(B')\) for \(0<B'<1\), where \(J^{-1}\) is its decreasing inverse on \([0,1]\); this shows continuity at zero. Choosing \(\theta<1\) gives strictly positive weights and a strict budget when \(B>0\).

The polynomial approximation and resolvent localization proof in [PROOF.md](PROOF.md), §§3–4, uses just these statements about the rate function, the two finite-edge probability bounds, and the fixed unweighted graph assumptions. In particular its component union bounds work with \(J_{\rm P}\), allowing bad edges of weight exactly zero, and the Laplacian is always tested on \(\mathbf1^\perp\), where possible extra zero eigenvalues cause no problem. Applying that argument gives (2) in probability. Bounded second moments of \(N/t\) and the same trace bound give \(L^1\). The proof of (5) in that note, by removing at most \(d-1\) very weak edges for budget \(B<d\), uses only the same facts about \(J\) and proves the zero plateau in (3).

For \(0\le w<1\), writing \(v=\sqrt w\) gives
\[
 J_{\rm P}(w)-J_{\rm B}(w)=2v(1-v+v\log v),\qquad
 2J_{\rm B}(w)-J_{\rm P}(w)=1-4v+3v^2-2v^2\log v .
\tag{8}
\]
The second difference is strictly positive on \([0,1)\) because its derivative for \(0<v<1\) is \(-4(1-v+v\log v)<0\) and it vanishes at one. The first difference is strictly positive for \(0<w<1\), **but vanishes also at \(w=0\)**. The non-strict comparison (5) follows immediately. The strict comparisons require a separate treatment of near-zero edges, not a pointwise strict inequality at zero.

## 3. Recovery plateau and spectral strictness

Write \(q=d-1\). For \(\lambda<\lambda_d\), the resolvent \(R_\lambda=(L_1-\lambda I)^{-1}\) on the infinite tree has kernel
\[
 R_\lambda(x,y)=C_\lambda z_\lambda^{\mathrm{dist}(x,y)},\qquad
 0<z_\lambda<q^{-1/2},\quad
 q z_\lambda^2-(d-\lambda)z_\lambda+1=0,\quad
 C_\lambda=(d-\lambda-dz_\lambda)^{-1}\le\frac{\sqrt q}{d-2}.
\tag{9}
\]
Choose the smaller positive root. The formula follows by the homogeneous recurrence off \(y\), normalization at \(y\), and square summability, which ensures uniqueness of the column of the resolvent.

For an admissible pattern let \(D_e=1-w_e\) and \(b_e=\mathbf1_x-\mathbf1_y\) for one orientation of each edge. Then the shift \(L_w-\lambda I\) is \(L_1-\lambda I-M M^*\), where \(M\) has columns \(\sqrt{D_e}\,b_e\). Fix one endpoint \(x_e\) of each edge. At most \(d\) choices have any given endpoint. By (9),
\[
 |\langle b_e,R_\lambda b_f\rangle|^2
       \le C(d)q^{-\mathrm{dist}(x_e,x_f)}.
\tag{10}
\]
This follows by expanding the four terms, whose distances differ from the displayed distance by at most two. The pointwise bound on the squared kernel from (10) is uniform up to the band edge \(\lambda_d\).

For \(K\) the kernel \(q^{-\mathrm{dist}(x,y)}\) on vertices, let \(K_{>R}\) restrict to distances greater than \(R\). Schur's test with positive weight \(h(x)=q^{-|x|/2}\), with depth from any fixed root, gives
\[
  \|K_{>R}\| \le d\sum_{r>R}(r+1)q^{-r/2}.
\tag{11}
\]
Indeed a path of length \(r\) starting at \(x\) ascends \(s\) steps towards the root and descends \(r-s\). For each \(s\) there are at most \(d q^{r-s}\) endpoints. The ratio \(h(y)/h(x)\) is \(q^{s-r/2}\), giving the contribution \(d q^{-r/2}\) per \(s\) after multiplying by \(q^{-r}\). The kernel is symmetric, so the one row estimate suffices.

Put \(a_x=\sum_{e:x_e=x}D_e\). Then \(\sum_x a_x^2\le d\sum_e D_e^2\le4d\sum_e J_{\rm B}(w_e)\). From (10)–(11) the Hilbert–Schmidt norm squared of \(M^*R_\lambda M\), or of its part with the chosen endpoint distance \(>R\), is at most
\[
 C(d)\,\|a\|_2^2\ d\sum_{r>R}(r+1)q^{-r/2},
\tag{12}
\]
where for the whole matrix take \(R=-1\). In particular it is less than one, uniformly as \(\lambda\uparrow\lambda_d\), when the \(J_{\rm B}\) budget is sufficiently small. By the elementary square-root conjugation of \(L_1-\lambda I-M M^*\), there is then no spectrum below \(\lambda_d\). This gives a positive recovery budget for \(F_{\rm B}\), and hence also for \(F_{\rm P}\). Conversely give all edges of one star weight \(w<\lambda_d/d\), leaving the others at one. The indicator test at the center has value \(dw<\lambda_d\), and its cost \(dJ(w)<d\), so the recovery budget is strictly less than \(d\). Continuity and monotonicity of the profiles prove the first half of (3).

A useful additional consequence of (12) is that, for total \(J_{\rm B}\) cost at most \(d\), a crossing pattern (operator bottom below \(\lambda_d\)) necessarily has some weight \(w\le1-\eta_d\) with \(\eta_d>0\) depending only on \(d\). To see this, choose \(R\) large enough that the far part in (12) has norm at most \(1/4\) for all these patterns. The near part of the defect matrix has bounded row length, depending only on \(d,R\), and by (10) its entries are bounded by \(C(d)\max_e D_e\). Its norm is at most \(1/4\) when all deficits are sufficiently small, giving the claim by square-root conjugation.

Both profiles are strictly decreasing when their value is between zero and \(\lambda_d\). Here is a general argument. If \(F_J(B)\) lies strictly between them, choose admissible patterns with bottoms \(E\to F_J(B)\), and norm-one approximate eigenvectors \(f\) of energy \(E+o(1)\) with \(\|(L_w-E)f\|=o(1)\). Such vectors exist by the spectral theorem, and both endpoint margins can be held uniformly positive. The unweighted energy is at least \(\lambda_d\), so \(\sum_e D_e|df(e)|^2\) has a fixed positive lower bound. The contribution from \(D_e<\eta\) is at most \(2d\eta\). There are only a bounded number of edges with \(D_e\ge\eta\), since \(J\) is positive on \([0,1-\eta]\). One of them therefore has \(|df(e)|\) bounded away from zero, so at one of its endpoints \(|f(x)|\) is bounded away from zero. Now \(|L_w f(x)|\) is also bounded away from zero by the eigenvector residual bound and \(E\) bounded away from zero. Since \( |L_w f(x)|^2\le d\sum_{e\ni x}w_e|df(e)|^2\), one incident edge has a uniformly positive weighted energy. Decrease its weight by a small fixed fraction \(\theta>0\); the energy is lowered by a fixed positive amount, while the extra budget is at most \(\max_{w\in[0,1]}|J((1-\theta)w)-J(w)|\), which tends to zero by uniform continuity. For any \(B'>B\) choose \(\theta\) to fit the budget difference and then take the original energies to \(F_J(B)\). This proves \(F_J(B')<F_J(B)\).

The upper strict comparison of the thresholds follows directly from the large-deficit criterion and the second difference in (8). There is \(\rho>0\) such that every crossing pattern with \(J_{\rm B}\)-cost at most \(d\) has \(J_{\rm P}\)-cost at most twice its \(J_{\rm B}\)-cost minus \(\rho\), because some \(w\) lies in \([0,1-\eta_d]\). Taking budgets decreasing to \(B_{\rm B}^*\) from above gives \(B_{\rm P}^*\le2B_{\rm B}^*-\rho\).

For the other direction we give an endpoint-defect argument, which also establishes strictness in (5). Suppose a sequence of finite profiles has uniformly bounded \(J_{\rm P}\)-cost with
\[
 \sum_e[J_{\rm P}(w_e)-J_{\rm B}(w_e)]\longrightarrow0,
 \qquad \inf\sigma(L_w)<\lambda_i<\lambda_d,\qquad
 \lambda_i\longrightarrow E\in(0,\lambda_d].
\tag{13}
\]
On \(w\ge1/2\) the two differences in the ratio \((J_{\rm P}-J_{\rm B})/J_{\rm B}\) give a strictly positive minimum of that ratio when extended continuously by its limit \(1\) at \(w=1\). Thus the total \(J_{\rm B}\)-cost on these edges tends to zero, as does their total \(J_{\rm P}\)-cost by (5)'s rate comparison. There are at most a fixed number of edges with \(w<1/2\) by the bounded cost. Their weights must go uniformly to zero, because \(J_{\rm P}-J_{\rm B}\) is positive on every compact subinterval of \((0,1)\). Pass to a subsequence with a constant number \(k\) of these edges. The total \(J_{\rm P}\)-cost then tends to \(k\).

Use the positive vertex-space defect operator
\[
 T_D(\lambda)=R_\lambda^{1/2}\Big(\sum_e D_e b_e b_e^*\Big)R_\lambda^{1/2}.
\tag{14}
\]
Its norm equals that of \(M^*R_\lambda M\) and it is additive in the deficits. The original operator at \(\lambda_i\) has norm \(>1\) by (13) and square-root conjugation. The part from the edges with \(w\ge1/2\) has norm \(o(1)\) by (12) for the full matrix. Increase the deficits of the other \(k\) edges to one, which only increases their defect operator. Consequently the \(k\)-by-\(k\) incidence resolvent matrix on this set has norm at least \(1-o(1)\). In particular \(k\ne0\).

Pass to another subsequence along which each pair of these \(k\) edges is either at bounded endpoint distance or at distance tending to infinity. Being at bounded distance is an equivalence relation. Each bounded cluster, after transporting one anchor edge to a fixed tree edge, lies in a fixed finite ball, so pass to a subsequence on which its edge pattern is fixed, up to tree automorphisms and orientation sign conjugation. Cross-cluster entries tend to zero by (10). In a fixed finite cluster the matrix from (9) tends entrywise to \(K_C(E)=(b_e^*R_E b_f)_{e,f\in C}\), where \(R_E\) denotes the pointwise band-edge kernel if \(E=\lambda_d\). At least one nonempty cluster \(C\) has norm \(\|K_C(E)\|\ge1\).

We claim that this implies a profile of \(J_{\rm P}\)-cost strictly less than \(|C|\le k\) with bottom strictly below \(E\). If \(\|K_C(E)\|>1\), choose \(\lambda<E\) close enough that \(\|K_C(\lambda)\|>1\), and replace the zero weights on \(C\) by a sufficiently small common \(\epsilon>0\); the defect matrix still has norm greater than one and the cost is strictly less than \(|C|\). If \(\|K_C(E)\|=1\), choose a real unit eigenvector \(v\) with eigenvalue one and use the pointwise function \(f=R_E\sum_{e\in C}v_e b_e\). By the recurrence in (9) it satisfies \((L_1-E)f=\sum_{e\in C}v_e b_e\) pointwise, and the vector of its gradients on \(C\) equals \(v\). Hence \(L_{\rm del} f=E f\), where \(L_{\rm del}\) deletes the edges of \(C\). There is some edge \(e_0\notin C\) with \(g=b_{e_0}^*f\ne0\); otherwise \(L_{\rm del}f=0\) pointwise and \(E>0\) would force \(f=0\), contradicting its gradients on \(C\). This argument does not require \(f\in\ell^2\) at the band edge.

Now give the edges in \(C\) weight \(\epsilon>0\) and \(e_0\) weight \(1-\eta\), where \(\eta=2\epsilon/|g|^2\), and leave every other edge at one. Test (14) on the vector \(\psi_\lambda=R_\lambda^{1/2}\sum_{e\in C}v_e b_e\) for \(\lambda<E\). As \(\lambda\uparrow E\) the Rayleigh quotient tends to
\[
 \frac{(1-\epsilon)\|K_C(E)v\|^2+\eta |g|^2}
 {\langle v,K_C(E)v\rangle}=1-\epsilon+2\epsilon>1 .
\]
Thus the new spectrum has bottom strictly below \(E\). For small \(\epsilon\), its empirical budget is
\[
 |C|J_{\rm P}(\epsilon)+J_{\rm P}(1-\eta)
   =|C|-|C|\epsilon(1-\log\epsilon)+O(\epsilon^2)<|C| ,
\]
proving the claim. Constants in this last \(O(\epsilon^2)\) can depend on the fixed finite pattern, which is selected before sending \(\epsilon\) to zero.

If \(B_{\rm B}^*=B_{\rm P}^*\), choose crossing empirical profiles of budget at most \(B_{\rm P}^*+1/i\), and take shifted locations \(\lambda_i\) above their bottoms converging to \(\lambda_d\) from below. Their Bayesian budgets are at least \(B_{\rm B}^*\), so (13) applies with \(E=\lambda_d\) and \(k=B_{\rm P}^*\). The preceding claim produces an empirical crossing strictly below that budget, a contradiction. This proves the other strict threshold comparison in (4).

Finally suppose \(B_{\rm B}^*<B<d\) and \(F_{\rm B}(B)=F_{\rm P}(B)\). Their common value \(E\) is in \((0,\lambda_d)\). Choose empirical near-infima at budget \(B\). Their total rate difference must tend to zero: otherwise along a subsequence their Bayesian budgets are at most \(B-\alpha\) for some \(\alpha>0\), so \(F_{\rm B}(B-\alpha)\le E\); monotonicity and the strict decrease proved above contradict \(F_{\rm B}(B)=E\). Choose \(\lambda_i<\lambda_d\) above their bottoms converging to \(E\). Then (13) and the claim produce a profile of empirical cost strictly below \(k\le B\) with bottom strictly below \(E\), again a contradiction. This proves the asserted strictness.

## 4. Near collapse: one weak star is forced

Fix a tiny \(u>0\) with \((d+1)J(u)>d\), for each rate separately, and delete all edges of weight below \(u\). At most \(d\) edges are deleted in any profile with budget at most \(d\). Any finite vertex set \(A\) of size at least two has remaining boundary at least
\[
 (d-2)|A|+2-d\ \ge\ (d-2)|A|/2
\]
by acyclicity. A singleton also has strong boundary at least one unless it is an isolated vertex. Thus if no vertex was isolated, the weighted operator has bottom at least a fixed \(\gamma>0\) by the coarea and Cauchy–Schwarz argument in [PROOF.md](PROOF.md), §5. If a vertex \(x\) was isolated, the deleted edges are exactly its full star, and the same lower bound \(\gamma\) applies to the weighted Laplacian \(A\) of the complement, with the star omitted and its own degrees used. The boundary estimates there are unchanged: no remaining edge leads to the isolated vertex, and all other singletons have positive strong boundary.

Let \(S=\sum_{y\sim x}w_{xy}\). A delta test at \(x\) gives bottom at most \(S\), and completing squares against \(\gamma/2\) of the complementary coercivity gives bottom at least \(S/(1+2S/\gamma)\). In detail, keep \((\gamma/2)\|f|_{x^c}\|^2\) and use the rest of the bound once for each distinct neighbor \(y\), via
\[
 w_{xy}|f(x)-f(y)|^2+(\gamma/2)|f(y)|^2
 \ge \frac{w_{xy}}{1+2w_{xy}/\gamma}|f(x)|^2 .
\]
The lower coefficient on \(f(x)\) is at least \(S/(1+2S/\gamma)<\gamma/2\).

Since the rest of the cost is nonnegative and the star consists of \(d\) edges, budget \(d-\delta\) requires
\[
  \begin{cases}
    2\sqrt{dS}-S\ge\delta, & J=J_{\rm B},\\
    S(1-\log(S/d))\ge\delta, & J=J_{\rm P}.
  \end{cases}
\tag{15}
\]
The former is Cauchy–Schwarz on \(\sum\sqrt{w_{xy}}\); the latter is Jensen for \(w(1-\log w)\). Equal arms with all other weights one saturate these budget bounds, yielding \(S=S_J\) from (6). Both left sides in (15) increase strictly on \([0,d]\). Thus all patterns of value \(E\le S_J+o(S_J^2)\) for small \(\delta\) must have an isolated center after deletion, and \(S_J\le S\le S_J+O_d(S_J^2)\). Such near-optimal patterns exist by the equal-arm upper test. This proves the leading equivalents in (7), since \(S_{\rm B}\sim\delta^2/(4d)\), and inversion of \(S_{\rm P}(1-\log(S_{\rm P}/d))=\delta\) gives the stated empirical equivalent.

To justify the displayed refinements, in the Bayesian case put \(P=\sum_{y\sim x}\sqrt{w_{xy}}\). The rate constraint gives \(P\ge(\delta+S)/2\), while \(P\le\sqrt{dS}\). Hence the cost off the star is at most \(2\sqrt{dS}-S-\delta=O_d(\delta^3)\), since \(S-S_{\rm B}=O_d(\delta^4)\). Also \(S-P^2/d\le S-(\delta+S)^2/(4d)=O_d(\delta^4)\), by comparing this function at \(S_{\rm B}\). It follows that \(w_{xy}=S/d+O_d(\delta^3)\) for each arm, and
\(\sum_{y\sim x}w_{xy}^2=S_{\rm B}^2/d+O_d(\delta^6)\). No division by individual arm weights has been used; in fact these estimates force every arm in a near-infimum to be positive for sufficiently small \(\delta\). In the empirical case, for \(p_y=w_{xy}/S\), the difference between the bound in (15) and the true star contribution is \(S\sum p_y\log(dp_y)\). The near-optimal bound on \(S-S_{\rm P}\) shows that both the cost off the star and this difference are \(O_d(S_{\rm P}^2\log(1/S_{\rm P}))\). Thus \(\sum p_y\log(dp_y)=o(1)\), so \(p_y\to1/d\) by continuity on the compact simplex and its unique minimum there. It follows that \(\sum_{y\sim x}w_{xy}^2=S_{\rm P}^2/d+o_d(S_{\rm P}^2)\). In each case, the vanishing cost off the star forces all its weights uniformly to one; for the Bayesian case the uniform deviation is \(O_d(\delta^{3/2})\).

Let \(U\) be the diagonal on the branch roots with entries \(w_{xy}\) and \(v=\sum_{y\sim x}w_{xy}\mathbf1_y\). Relative to \(x\) and its complement, the weighted operator is the block matrix with diagonal blocks \(S,A+U\) and off-diagonal blocks \(-v^*,-v\). At its bottom \(E<\gamma\), the complementary block \(A+U-E\) is invertible, and block elimination yields exactly
\[
 E=S-v^*(A+U-E)^{-1}v.
\tag{16}
\]
Indeed invertibility of the full shifted operator is equivalent to nonvanishing of the scalar Schur complement; \(E\) is in its spectrum. The graph of \(A\) has \(d\) disjoint branches. For unit weights on one branch, with root \(y\), its inverse at the root has diagonal \(1/(d-2)\): the function \(q^{-\mathrm{dist}(y,z)}/(d-2)\) is square summable and solves \(A_1 f=\mathbf1_y\). Norm convergence of the complementary operators, the uniform lower bound \(\gamma\), and (16) therefore give the lower refinements in (7), with error \(O_d(\delta^{11/2})\) in the Bayesian case by the resolvent identity. For the matching upper bounds use the equal-arm pattern with the rest of the weights exactly one, and apply (16) with \(S=S_J\). The diagonal resolvent in that example deviates from \(1/(d-2)\) by \(O_d(S_J)\), so the upper error is \(O_d(S_J^3)\). Approximate infimizers can be chosen with error as small as required in both comparisons.

## 5. Scope note

The exact budgeted profiles, the near-collapse expansions, and the existence of a finite recovery coefficient concern the one-time unnormalized Laplacian on the graph class stated above. Standard Birman–Schwinger weak-coupling comparisons are antecedents to §3; the explicit resolvent proof here addresses the proximity to the tree spectral edge with an \(\ell^2\) deficit budget, even when the number of modified edges is unbounded. The statistical model and the motivation to compare estimators come from Aldous and Aldous–Li, not from the present note. No empirical threshold claim for arbitrary supports or observation-time dynamics is made.
