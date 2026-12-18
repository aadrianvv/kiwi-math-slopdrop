# The first law-dependent term for fixed-density partial assignment

Same-package companion to the square, strictly rectangular and all-aspect manuscripts, 18 December 2026. Proof independently checked; first-priority attribution remains provisional. Here it is essential that the larger side is not the only side allowed unmatched.

Let \(n\le m\), \(n/m\to\rho\in(0,1]\), and \(k/n\to q\in(0,1)\). Write \(C_k(g)\) for the least cost of a \(k\)-matching in \(K_{n,m}\), where edge costs are \(g_e(X_e)\), independent \(X_e\sim{\rm Exp}(1)\). Assume that the nonnegative nondecreasing \(g_e\)'s have uniformly bounded first moments and a common leading slope \(a>0\):
\[
 g_e(x)=a x+b_e x^2+x^2r_e(x),\qquad
 \sup_{\text{arrays},e}|b_e|<\infty,\qquad
 \sup_{\text{arrays},e,\,0<x\le t}|r_e(x)|\longrightarrow0 .
\]
Set \(\rho_m=n/m,\ q_m=k/n,\ \bar b=(nm)^{-1}\sum_e b_e\), and denote the exponential model by \(C_k(X)\). Then
\[
 \mathbb E C_k(g)=a\,\mathbb E C_k(X)+
       \frac{\bar b}{m} J_k(\rho_m,q_m)+o(m^{-1}),
 \qquad
 J_k(\rho,q)=\frac{\rho}{3}\mathbb E[(\tau-X-Z)_+^3].
 \tag{1}
\]
The independent \(X,Z\) on the right of (1) are the cavity variables below, not the original Exp costs. For \(0<x<\tau\) their CDFs are explicitly
\[
 \alpha=1-q,\quad \beta=1-\rho q,\quad C=1+\rho\alpha,\quad
 \tau=-\frac{\log(\alpha\beta)}{C},\qquad
 F_X(x)=\frac{C\alpha e^{Cx}}{1+\rho\alpha e^{Cx}},\quad
 F_Z(z)=C-\rho F_X(\tau-z).
 \tag{2}
\]
They are supported on \([0,\tau]\), with atoms \(\alpha,\beta\) at zero respectively. The exponential base in (1) is the known exact Coppersmith–Sorkin sum. The theorem makes no claim for moving endpoint fractions \(q\downarrow0\) or \(q\uparrow1\) in this partial-cardinality model. The prior companion treats \(k=n\).

## 1. Two optional sides: explicit penalty messages and endogeny

Use \(\xi_e=mX_e\) for scaled lengths. At a deterministic reward parameter \(t>0\), give a matched edge reward \(t-\xi_e\), and allow unmatched vertices of either type. The two-type Poisson tree is as in the strictly rectangular companion: rates 1 and \(\rho\) from left and right respectively, all-vertex root type probabilities \(\rho/(1+\rho),1/(1+\rho)\), with involution invariance. Only edges of length less than \(t\) can have positive reward; there are almost surely finitely many such child edges at each vertex.

The left and right nonnegative cavity bonuses \(X,Z\in[0,t]\) follow
\[
 X=\max(0,\max_i(t-\xi_i-Z_i)),\qquad
 Z=\max(0,\max_i(t-\xi_i-X_i)),
\]
with the respective child rates as above. The updates are order reversing. Starting the simultaneous iterations at all 0 and all \(t\), the even iterations increase and decrease respectively and give bounded limiting lower and upper families. The update interchanges these two families: indeed the first update takes all \(t\) to all 0, and the max is over finitely many potentially positive terms. In a descendant subtree the two cross-pairs of limiting marginals (left-lower/right-upper and left-upper/right-lower) each satisfy the paired CDF equations by independent child subtrees and Poisson thinning:
\[
 F_X(x)=\exp\Big(-\!\int_0^{t-x} F_Z(s)\,ds\Big),\qquad
 F_Z(z)=\exp\Big(-\rho\!\int_0^{t-z} F_X(s)\,ds\Big),\quad 0\le x,z\le t.
\]
Both distributions are continuous on \((0,t]\) and can have atoms only at zero. In the interior,
\(F_X'(x)=F_X(x)F_Z(t-x)\), and \((F_Z(t-x))'=-\rho F_X(x)F_Z(t-x)\); hence their combination \(F_Z(t-x)+\rho F_X(x)=C\) is constant. Put \(\alpha=F_X(0)\), so \(C=1+\rho\alpha\), \(\beta=F_Z(0)=C-\rho\). Solving the scalar logistic equation \((F_X/(C-\rho F_X))'=C(F_X/(C-\rho F_X))\), with \(F_X(t)=1\), gives exactly (2), with \(t=-(\log(\alpha\beta))/C\). The latter is strictly decreasing as \(\alpha\) varies from 0 to 1, with limits \(+\infty,0\). Thus the paired marginal solution is unique. The two ordered limiting message families coincide in law at each component and hence coincide almost surely there. All opposite-directed cavity messages are then also determined, either by the same root-free iterations or by propagating from the descendant solutions along the finite path of ancestors (each new oriented component adds only one parent contribution). Thus the messages are a measurable and rerooting-equivariant function of lengths and types.

The canonical matching \(M_t\) chooses at each vertex the highest score \(t-\xi-\text{opposite cavity bonus}\) if positive, else leaves that vertex unmatched. The two choices agree on an edge exactly when \(t-\xi>X+Z\) for the two directions of that edge. At the root all scores from children are continuous in their raw lengths under marked Poisson sampling, so there are no ties between scores and no score exactly zero. The assertions extend to every vertex by involution invariance along edges of bounded length and iteration. At a left root the unmatched probability is \(\alpha\), while on the right it is \(\beta\). The number of matches per \(m\) vertices on the right is therefore \(\rho(1-\alpha)\). Choosing \(t=\tau\) matches the intended density \(\kappa=\rho q\).

## 2. Uniqueness of the invariant penalty optimizer

Normalize expectation at the all-vertex root. At a vertex let \(A_1\ge A_2\) be the largest and second largest among its scores and two additional zeros, and \(d=A_1-A_2\). In any other invariant matching \(M\) let \(D=A_1\) minus the chosen edge's score (score 0 for unmatched), and \(I\) be the disagreement indicator from \(M_t\). Then \(D\ge d I\). If \(M\) has finite expected selected length, involution invariance along its marked edges gives the exact identity
\[
 \mathbb E[w(M_t)-w(M)]
   =\mathbb E[D-dI]+\mathbb E[A_1\,\mathbf1_{\{\mathrm{root\ unmatched\ in}\ M\}}]\ge0 ,
 \tag{3}
\]
where \(w(M)=t-\xi_M\) at matched roots and 0 at unmatched roots. Indeed \(w(M)=A_1-D\) plus the opposite cavity bonus along its chosen edge when matched. Transport of that last term makes its expectation the root's outgoing cavity bonus, namely \(A_1-d\) when matched on the canonical edge and \(A_1\) when matched on a different edge. For \(M_t\) this gives \(\mathbb E w(M_t)=\mathbb E(2A_1-d)\), since \(A_1=d=0\) at canonically unmatched vertices. Subtract to obtain (3). The bonuses and \(D\) are integrable because all bonuses are bounded by \(t\) and the selected length of \(M\) is integrable.

Equality in (3) forces every canonically matched vertex to remain matched, since \(A_1>0\) there; and every canonically unmatched vertex remains unmatched, since any new edge there has strictly negative score and would give \(D>0=d\). At each changed matched vertex the new partner must be its strictly positive second score. Thus disagreement at a root forces an infinite alternating path obtained by taking its second choice, then the canonical edge at that endpoint, then the next second choice, and so on. It is downward and injective, since a chosen second edge is noncanonical and the return edge at the next step is canonical.

There is in fact no such surviving candidate path, without conditioning on \(M\). In the marked child Poisson process of adjusted costs \(s=\xi+\text{child bonus}\), conditional on an adjusted arrival \(s\), the bonus mark has law given by its original distribution restricted to \([0,s]\) and normalized, by the change of variables \(\xi=s-\text{bonus}\). In particular it is zero with conditional probability at least \(\min(\alpha,\beta)>0\). If a newly followed second candidate has zero cavity bonus on the opposite side, that vertex is canonically unmatched, since the current edge is also rejected canonically and all other scores there are nonpositive. This stops an equality path. At the initial rooted stage use the second adjusted arrival; if its score is not positive the path has already stopped. At later stages the incoming edge is canonical at the reached vertex, so its second choice is its minimum among the **children** with parent excluded. The adjusted value of the minimum is the cavity bonus information used by its parent to select it (equivalently, the positive bonus gives \(t-s\), and if no positive child score exists the path already stops). Conditioning on this information and previously revealed ancestors does not alter the conditional child-mark rule: each previous choice of canonical child depends on that child's subtree only through its scalar cavity bonus; independent subtrees and Poisson marking then give the rule at the newly exposed minimum. Consequently survival through \(j\) fresh second choices has probability at most \((1-\min(\alpha,\beta))^j\). This proves strictness of (3) if the matchings disagree with positive probability.

## 3. Calibration by the exact exponential leading cost

Write \(\kappa=k/m\). The [Coppersmith–Sorkin exact mean](https://doi.org/10.1007/s00440-003-0306-3) for the exponential \(k\)-assignment is
\[
 \mathbb E C_k(X)=\sum_{i+j<k}\frac1{(n-i)(m-j)}.
\]
For \(\kappa\to \rho q<\rho\), its Riemann-sum limit is
\[
 L(\rho,\rho q)=
 \int_{u,v\ge0,\ u+v<\rho q}\frac{du\,dv}{(\rho-u)(1-v)} .
\]
Differentiating with respect to the second argument gives exactly \(t=\tau(\rho,q)\) of (2), since
\[
 \partial_\kappa L(\rho,\kappa)
 = \int_0^\kappa\frac{du}{(\rho-u)(1-\kappa+u)}
 = \frac{-\log[(1-\kappa/\rho)(1-\kappa)]}{1+\rho-\kappa}.
 \tag{4}
\]
This calculation calibrates the canonical cost without a separate construction of near-optima. Define \(F(t)=\rho E_L w(M_t)\), the penalty reward per right population, and \(\kappa(t)=\rho(1-\alpha(t))\). For \(t_2>t_1>0\), (3) comparing the two canonical matchings under each parameter gives
\[
 (t_2-t_1)\kappa(t_1)\le F(t_2)-F(t_1)
                            \le(t_2-t_1)\kappa(t_2).
\]
Here \(\rho E_L w\) is a fixed multiple of the all-root expected reward by transport. The density \(\kappa(t)\) is continuous, increases from 0, and \(F(t)\to0\) as \(t\downarrow0\). Thus \(F(t)=\int_0^t\kappa(s)\,ds\); at \(t=\tau\) the canonical mean cost per right population is \(\tau\kappa-F(\tau)=\int_0^\kappa\tau(u)\,du=L(\rho,\kappa)\) by (4).

For a sequence of finite \(k\)-assignments with expected exponential cost tending to this minimum \(L\), every joint subsequential local marked limit has the two-type Poisson-tree law as in §4 of the strictly rectangular manuscript. Bounded mean scaled edge length at either selected type makes matching flags tight under edge cutoffs; hence the left/right matched probabilities in the limit are \(q,\rho q\), and the cost per right population is at most \(L\) by Fatou. At \(\tau\) this means reward at least the canonical reward \(F(\tau)\). By (3) and strictness, every such limit must agree with the canonical matching. This conclusion holds jointly for two candidate assignments on the same matrix, since the canonical matching is a function of the tree lengths. By first ignoring selected lengths above a large fixed cutoff, the expected fraction of left vertices at which the two assignments disagree (including unmatched as a distinct choice) consequently tends to zero. The local limit also gives the selected-length law with an unmatched atom. In particular Mecke's formula gives the defective density \(\mathbb P(X+Z<t_*-s)\,ds\) for a selected left edge of length \(s>0\), where \(t_*=\tau\); the two cavity variables are independent on the split edge. Its mass is \(q\), and its second moment per right population is
\[
 \rho\int_0^\tau s^2\mathbb P(X+Z<\tau-s)\,ds
     =\frac{\rho}{3}\mathbb E[(\tau-X-Z)_+^3].
 \tag{5}
\]

## 4. Uniform comparison at scale \(1/m\)

All partial assignments obtained by removing one edge from a \(k\)-matching have at least \(\delta m\) unmatched vertices on each side for some fixed \(\delta>0\), since \(\rho>0,q<1\). With probability \(1-e^{-c m}\), every pair of sets of at least \(\lfloor\delta m\rfloor\) opposite vertices contains an edge with \(X_e\le A/m\) for sufficiently large fixed \(A\): use \(4^m\exp[-A\lfloor\delta m\rfloor^2/m]\). This is simultaneous and independent of any choice of matching. Thus if we remove any edge of an optimum under either model and restore the cardinality by one cheap edge, optimality bounds the removed cost by \(O(1/m)\). Uniform monotone small-\(x\) comparability intertwines transformed and underlying amounts as in the companion, so *all* selected underlying \(X_e\)'s in either optimum are \(O(1/m)\) on this event.

The event depends only on threshold labels. Conditional first moments are bounded uniformly on any label, as shown in §1 of the all-aspect companion; hence the whole raw or transformed cost summed over the array, even multiplied by \(m\), has negligible expectation on the exceptional event. Underlying power sums have polynomial \(L^2\) bounds from all exponential moments, so their expectations on that event are negligible too. The uniform first-order Taylor comparison shows the \(g\)-optimal \(k\)-matching is exponential near-optimal in expectation, as its extra raw cost is \(O(1/m)\) on the good event. Thus it shares the same marked limit and vanishing disagreement fraction with the exponential optimum. Their second-moment averages \(m^{-1}\sum_{\mathrm{selected}} (mX_e)^2\) converge in expectation to (5), using the uniform selected-length bound and the exponentially small exceptional event. For edge-dependent quadratic coefficients use rowwise cancellation Cauchy–Schwarz with the fourth-moment average and disagreement fraction, exactly as in the all-aspect companion: the two weighted moment averages agree to \(o(1)\) in expectation. The exponential optimum is exchangeable, so its weighted expectation is \(\bar b\) times the unweighted one. Finally the two optimality inequalities yield the Taylor sandwich (4) of that companion, now around \(\mathbb E C_k(X)\). Its coefficient is exactly (1), using continuity of (2)–(5) in positive \(\rho\) and interior \(q\).

**Sources and exact scope.** The sparse penalty viewpoint is related to maximum-weight matching and diluted monomer–dimer optimization; see [Gamarnik–Nowicki–Świrszcz (2006)](https://www.mit.edu/~gamarnik/Papers/MaxWeightIndPublished.pdf) and [*Optimal unimodular matching*, arXiv:2407.03141](https://arxiv.org/abs/2407.03141) for general local-matching methods. Our explicit two-type CDF solution, the zero-mark uniqueness for the calibrated fixed-cardinality model, and the distributional \(1/m\) coefficient are the claimed scope, not an assertion of inventing penalty matching or objective-method compactness. The exact exponential expectation is Coppersmith–Sorkin, [Linusson–Wästlund](https://doi.org/10.1007/s00440-003-0306-3) and [Nair–Prabhakar–Sharma](https://web.stanford.edu/~balaji/papers/05proofsof.pdf). The strictly rectangular/full smaller-side manuscripts use related but different messages and cost calibrations. A targeted search found no prior law-dependent correction for the fixed-density \(k<n\) regime.
