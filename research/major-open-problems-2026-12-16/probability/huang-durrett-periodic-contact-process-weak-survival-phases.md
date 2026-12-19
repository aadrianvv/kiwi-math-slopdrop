# Weak survival on periodic trees: the geometric, crossover, and separated logarithmic regimes

Research manuscript, 19 December 2026. The proof was independently checked within this campaign. A continuation of the period-two calculation, not a second answer counted against the same problem.

[Huang–Durrett, *The contact process on periodic trees*, arXiv:1909.10441, p. 2, Problem 1](https://arxiv.org/pdf/1909.10441#page=2) ask for the weak-survival critical value on the rooted tree with periodic offspring \((n,a_1,\dots,a_k)\), and propose a coefficient in the logarithmic regime. The [2023 corrigendum](https://scholars.duke.edu/publication/1608573) changes their earlier formula for the **local** critical value, not this weak-survival calculation. [Huang's Theorem 2](https://arxiv.org/abs/1911.03330) proves a strict weak/local gap for each fixed periodic tree, not the weak asymptotic. The original paper's (2.1), Theorem 1.3, and §4 already give the small-branch path resolvent, the full finite-cell lifetime upper bound at fixed logarithmic rates, and the isolated-star loss mechanism, respectively. We give enough details to handle the vanishing and crossover scales as well. A targeted search for the weak asymptotic in these regimes did not turn up a direct prior theorem.

## 1. Result and precise scope

At every vertex the recovery rate is \(1\), and every oriented edge sends births at rate \(\lambda\). Write \(a_0=n\), \(D=n\prod_{i=1}^k a_i\), and suppose \(k\ge1\) is fixed, all offspring are positive integers, \(\max_{i\ge1}a_i\le Cn^{1-\delta}\) for fixed \(\delta>0\), and \(\log(\prod_i a_i)/\log n\to b\). Here and below a product over the \(a_i\) without the initial \(n\) uses \(1\le i\le k\). Set
\[
 c_0=(k-1)/2-b,\qquad
 \ell_n=\max\{0\le i\le k:a_i\ge2\},\qquad
 c_{\rm cut}=\liminf_n\left(k+1-\ell_n-\frac{\log a_{\ell_n}}{\log n}\right).
\]
With \(\lambda_1\) the infimum of parameters giving positive probability of survival from the root, we prove:

* If \(c_0<0\), \(\lambda_1\sim D^{-1/(k+1)}\).
* If \(c_0=0\), let \(q_n>0\) be the unique root
  \[
       \frac{D}{n^{(k+1)/2}}\,q_n^{(k-1)/2}(e^{q_n}-1)=1.
       \tag{1}
  \]
  Then \(\lambda_1\sim\sqrt{q_n/n}\), including arbitrary oscillation of the subpolynomial multiplier \(D/n^{(k+1)/2}\).
* If \(c_0>0\), then
  \[
  \min(c_0,c_{\rm cut})\le
  \liminf_n\frac{n\lambda_1^2}{\log n}
  \le \limsup_n\frac{n\lambda_1^2}{\log n}
  \le c_0.
  \tag{2}
  \]
  In particular the proposed coefficient \(c_0\) holds whenever \(c_0\le c_{\rm cut}\). No conclusion identifying the coefficient in the remaining sibling-dominated logarithmic regime is asserted here. No local-survival theorem is required for (1)–(2).

For \(k\le3\), the logarithmic criterion is automatic: \(c_0\le1-b\le c_{\rm cut}\) (for \(\ell_n=0\) the cut term is \(k\)). Thus all the regimes above determine the equivalent for periods at most four. The logarithmic criterion also includes \((n,1,\dots,1)\) for every fixed \(k\). The earlier period-two proof allows unrestricted \(a_1\); (1) specializes to its formula when \(a_1=n^{o(1)}\).

## 2. Finite cells: a path estimate, a lifetime bound, and entrances

A cell contains a hub and \(n\) descendant branches, cut at a fixed depth \(s\le k\), possibly together with a single attached upward path of length \(r\le k\). Remove its hub. Each remaining component is a rooted tree of depth at most \(k\) and outward degree at most \(\Delta=\max(1,\max_i a_i)\), with top vertex \(o\) adjacent to the hub. Write
\[
 G=(I-\lambda A)^{-1}
\]
on that component, where \(A\) is adjacency. A walk from \(x\) to \(y\) at distance \(d\) using \(d+2j\) steps has \(j\) steps away from \(y\), with at most \(\Delta+1\) choices on each, and unique toward steps. Consequently
\[
 \lambda^d\le G(x,y)\le
 \lambda^d\left[1+\sum_{j\ge1}\binom{d+2j}{j}((\Delta+1)\lambda^2)^j\right]
 =\lambda^d(1+O_k((\Delta+1)\lambda^2)).
 \tag{3}
\]
This holds uniformly whenever \(\lambda=O(\sqrt{\log n/n})\); \(d\le2k\). The same walk count with factor \(2j+1\) gives \((G^2)(o,o)=1+O_k((\Delta+1)\lambda^2)\). Also \(\|A\|_{2\to2}\le2\sqrt\Delta\): apply \(2|x_px_c|\le\Delta^{-1/2}|x_p|^2+\Delta^{1/2}|x_c|^2\) at each parent–child edge and sum. In particular rootless branching random walk (BRW) with death rate \(1\) has mean semigroup \(e^{t(\lambda A-I)}\), with norm at most \(e^{-t/2}\) for large \(n\).

Put \(q=n\lambda^2\), and let \(T\) be the largest expected lifetime of the cell process, over all initial states. Uniformly for \(q\le C_1\log n\),
\[
 T\le C_2\log n\ \exp((1+o(1))q),\qquad
 \sup_{\text{initial states}}\mathbb E[\tau^2]\le C_2(\log n)^2\exp((2+o(1))q).
 \tag{4}
\]
Here is a direct proof. Pin the hub until its first recovery mark after time \(t_0=B\log n\); restrict that mark to occur by \(t_0+1\), an independent event of probability \(1-e^{-1}\). Up to this mark permanent occupation dominates the actual cell. The descendants from time-zero occupations without hub immigration are all extinct at the mark except with probability \(n^{-M}\), for any fixed \(M\) by choosing \(B\): the total number of sites is bounded by a fixed power of \(n\), and the rootless semigroup estimate bounds the expected residual population starting full. By additivity the remaining occupied sites are dominated by the independent pinned-hub stationary processes, obtained by including all immigrants from times \(-\infty\). Their mean vector is at most \(\lambda G\mathbf1_o\), by the immigration BRW comparison. Now turn off immigration. The expected total future occupation of \(o\) in each branch, neglecting reinfection of the hub, is at most \(\lambda (G^2)(o,o)\). By Markov's inequality for the number of prospective return arrows, the probability of none is at least \(1-\lambda^2(G^2)(o,o)\). The branches, including prospective upward arrows from their top sites, are independent conditional on the hub recovery time; their laws at that time are stationary. The product over at most \(n+1\) branches is at least \(\exp(-(1+o(1))q)\). Subtract both the probability of a surviving initial descendant and the probability that a branch, even started full at the hub mark, has not cleared by the following \(B\log n\) units when there is no hub immigration. Each is at most \(n^{-M}\), with \(M\) as large as needed. On the resulting event the actual cell is empty by a deterministic time \(2B\log n+1\). This uniform trial probability at each deterministic repeat gives (4), including the second moment by geometric domination. The same proof applies to the isolated star.

For a cell started deterministically at one vertex \(x\), denote its expected integrated vertex occupation by \(B_y=\mathbb E\int_0^\tau \mathbf1_{\{y\text{ occupied at }t\}}\,dt\). For \(y\) in one of the removed-hub components, the linear first-moment inequality, with hub occupation as immigration, gives
\[
 B_y\le \mathbf1_{\{x\text{ in that component}\}}G(y,x)+\lambda G(y,o) B_{\rm hub}.
 \tag{5}
\]
From an off-hub seed at distance \(d\), the probability ever to reach the hub is at most \(\lambda G(o,x)\): the process before the first hit is dominated by the rootless BRW and the expected number of prospective hub arrows is that bound. The strong Markov property gives \(B_{\rm hub}\le C\lambda^dT\); for a seed at the hub use \(d=0\).

For lower bounds take the ordinary downward cell cut at depth \(k\), with no upward path and with its hub initially occupied. Let \(B_H\) denote the mean integrated hub occupation. At any vertex \(y\) with parent \(y'\), integrating the birth-death equation and retaining just that parent's contribution gives \(B_y\ge\lambda(B_{y'}-B_y)\), since \(y\) is initially vacant and the joint occupation is at most its own occupation. Iterating and comparing with (5), uniformly for all level-\(k\) vertices,
\[
  \left(\frac{\lambda}{1+\lambda}\right)^k B_H\le B_y\le(1+o(1))\lambda^k B_H.
 \tag{6}
\]
For an arbitrary initial set the same argument as (5) uses the summed row \(\sum_xG(y,x)\) in place of its first term. This is \(O_k(1)\) for a terminal \(y\): with the lowest common ancestor \(u\) steps up, the other route uses \(v\le u\) steps down and has at most \(\Delta^v\) choices, and \(\lambda^{u+v}\Delta^v=\lambda^{u-v}(\Delta\lambda^2)^v\le1\). Thus every mean terminal occupation over every starting state is at most \(C(1+\lambda^k T)\). For the occupation random variable \(A_y=\int_0^\tau \mathbf1_{\{y\text{ occupied}\}}\,dt\), integration over the two ordered times and the Markov property give
\[
 \mathbb EA_y^2\le C(1+\lambda^k T)\,\mathbb EA_y.
 \tag{7}
\]

## 3. Comparing cells by branching systems

If outward crossings are allowed but never return, and every child hub starts at its first arrow from the parent's cell, the hub genealogy is a one-type Galton–Watson process. The trials determining births out of a parent cell read only that cell's clocks and the outward boundary arrows, not the unused child-cell clocks; disjoint future internal clocks therefore give independent offspring laws, regardless of spatial dependencies among siblings. A child of a terminal \(y\) receives an arrow with probability \(\mathbb E[1-e^{-\lambda A_y}]\). From (6)–(7), if \(\lambda^{k+1}T=o(1)\), the offspring mean is
\[
       D\lambda^{k+1}B_H(1+o(1)).
       \tag{8}
\]
For fixed \(n\), a surviving genealogy implies survival of the contact process. Infinitely many births cannot occur in finite time, by the linear rate bound for a process begun from one infection.

For extinction, instead start an independent cell copy at **every** outward or upward arrow from every live copy, even when the target cell already has other copies. These copies still dominate the actual process. Explicitly, on a vertex with exactly one covering copy, couple the actual recovery if occupied to that last copy's recovery; with more than one live covering copy use a separate rate-one actual recovery. For each actual occupied source and an actual vacant target not currently covered by any copy, use the corresponding arrow clock of a designated covering source copy to effect the actual transition; that arrow either infects the target in its copy or seeds a new copy. If the target is already covered but actually vacant, an independent actual arrow can be used. The marginal rates of every copy, and of the actual process, are unchanged under this predictable choice. For fixed \(n\), all these processes are nonexplosive by a linear bound in total live copy particles. A cell-entrance type has offspring mean equal to the expected number of corresponding boundary arrows. If the mean matrix has spectral radius below one, the copy genealogy is finite almost surely (sum its expected generation sizes); every finite-cell copy dies out.

For the downward depth-\(k\) cut the two types are \(H\) (hub seed) and \(L\) (terminal seed). By (3), (5)–(6) their mean matrix satisfies
\[
 M_{HH}\le(1+o(1))D\lambda^{k+1} B_H,\quad
 M_{HL}=\lambda B_H,\quad M_{LL}\le C\lambda^{k+1}T,\quad
 M_{LH}\le C a_k\lambda+C\lambda^k T\,D\lambda^{k+1}.
 \tag{9}
\]
For the last bound, the initial terminal gives at most \(C a_k\lambda\) arrows by the same-depth part of the row sum in (7); the other term accounts for the hub. When \(q=o(\log n)\), \(T=n^{o(1)}\), so \(M_{LL}=o(1)\) and \(M_{HL}M_{LH}=o(1)\) whenever \(D\lambda^{k+1}=n^{o(1)}\).

For fixed logarithmic rates \(q=c\log n\) we use a different cut. Let \(s=\max(\ell_n,\lceil(k-1)/2\rceil)\), \(r=k-s\). All original levels after \(s\) have just one child, so assign their full intervening path to the *child* cell as its upward arm of length \(r\). The parent cell has descendant branches to depth \(s\); its edge from depth \(s\) is now the cell boundary, with \(a_s\) children per terminal. The two types are \(U\) (upper tip, distance \(r\)) and \(L\) (lower terminal, distance \(s\)); if that distance is zero the type simply starts at the hub. The root cell can be treated as a full cell with its missing upper boundary suppressed. The number of downward boundary edges is \(D\). Equations (3), (5) and the equal-depth row sum give the bounds
\[
\begin{array}{ll}
 M_{UU}\le C T D\lambda^{k+1}, & M_{LL}\le C T\lambda^{k+1},\\
 M_{UL}\le C\lambda(1+T\lambda^{2r}), &
 M_{LU}\le C(a_s\lambda+T D\lambda^{2s+1}).
\end{array}
\tag{10}
\]
Indeed \(U\)'s direct rootless contribution can only be an upward exit; the rootless contribution from one \(L\) to descendant exits in its branch costs \(O(a_s\lambda)\). For all remaining terms one must reach the hub and then go to a boundary, and (3), (5) apply. If \(s=0\), there is simply one terminal, the hub, with \(a_0=D=n\); the superfluous rootless term is harmless. By (4), the matrix has spectral radius \(o(1)\) if \(c<\min(c_0,c_{\rm cut})\). In detail its diagonal entries tend to zero; its off-diagonal product is bounded by a constant times
\[
 a_s\lambda^2(1+T\lambda^{2r})+
          T D\lambda^{2s+2}+ T^2D\lambda^{2(k+1)}.
\]
The second term is at most \(T D\lambda^{k+1}\) and the third no larger asymptotically. The first without \(T\lambda^{2r}\) tends to zero when \(s\ge1\). Here \(c_0>0\) forces \(k\ge2\) and hence \(s\ge1\). For \(s=\ell_n\) the remaining term has exponent at most \(c-(r+1-\log a_s/\log n)+o(1)\). For \(s>\ell_n\), \(a_s=1\) and \(r+1>c_0\). This proves the lower bound in (2).

## 4. Hub occupation on all needed scales

Use the downward depth-\(k\) cell, with its hub initially occupied. Let \(B_*(n,\lambda)\) be the *mean on-time* of the hub of its isolated \(n\)-leaf star. If \(q=o(\log n)\), then
\[
 B_H=B_*(n,\lambda)+o(1).
 \tag{11}
\]
To see this, share all central-star clocks. Up to their first hub discrepancy, every extra difference at a leaf begins with a birth arrow from a level-two site, and that difference disappears at the next shared leaf recovery, if not earlier. The occupation probability of each level-two site in the larger cell is at most \(C\lambda^2\) at every deterministic time: compare with the stationary, permanently occupied hub and apply (3) to its immigration BRW mean vector. The expected number of discrepant occupied leaves at any time before the first hub difference, counted by all extra arrows not yet followed by a recovery, is therefore bounded by \(C n a_1\lambda^3\). More explicitly, an extra arrow at time \(v\) has a predictable occupation indicator for its source, and the probability of no recovery at its target through \(t\) is \(e^{-(t-v)}\), independently of the past at \(v\). Integrate this compensator over \(v<t\). Until the hub difference the hazard of such a difference is at most \(\lambda\) times that discrepancy count. Its probability by \(t_*=n^{\delta'/4}\), where \(0<\delta'\le\min(\delta,1)\), is \(O(t_* n a_1\lambda^4)=n^{-3\delta'/4+o(1)}\); when \(k=1\) there are no level-two sites and (11) is exact. By (4) the probability either lifetime exceeds \(t_*\) is \(n^{-\delta'/4+o(1)}\), while their second moments are \(n^{o(1)}\). On the good event their hub occupations agree, so Cauchy–Schwarz proves (11).

If \(q\to q_*\in[0,\infty)\), the isolated-star on-time calculation in the companion [period-two manuscript](huang-durrett-period-two-contact-process-weak-threshold.md), §§2–3, gives
\[
 B_*(n,\lambda)\longrightarrow F(q_*)=\frac{e^{q_*}-1}{q_*},\qquad F(0)=1.
 \tag{12}
\]
In brief, on the hub clock each recovery loses \(G_0\) leaves with \(\mathbb P(G_0\ge m)=(1+\lambda)^{-m}\), and kills the clock if this exceeds the available count (including equality). Between recoveries the independent leaf chains relax on an \(\operatorname{Exp}(1)\) interval. After division by \(n\lambda\) the positive-\(q_*\) limit relaxes from \(x\) to \(1+(x-1)e^{-E}\), then subtracts an exponential of rate \(q_*\), with killing at zero; a simple first-step integral equation gives \(F\). The companion proves a uniform exponential on-time tail for bounded \(q\), and the \(q_*=0\) single-episode limit.

We also need the isolated-star exponential scale, in on-time rather than physical time:
\[
    \log B_*(n,\lambda)\sim q
    \qquad(q\to\infty,\ q=O(\log n)).
    \tag{13}
\]
Here is a verification useful even for very slowly diverging \(q\). In on-time, let \(j\) be the live leaves, with nearest-neighbor rates \(\lambda(n-j),j\), and rate-one geometric losses as above. Treat extinction as a separate cemetery. Fix small \(\epsilon>0\), set \(L=\lfloor(1-\epsilon)n\lambda\rfloor\), \(\theta=(1-\epsilon)\lambda\), and take \(V(j)=\exp(-\theta\min(j,L))\), with \(V=1\) in the cemetery. For \(j<L\), the birth-death contribution divided by \(V(j)\) is at most \(-c_\epsilon q\), by the Taylor expansion of \(e^{\pm\theta}\); the recovery contribution is at most \(\mathbb E e^{\theta G_0}-1=O_\epsilon(1)\), finite by its geometric law. This also covers a loss killing the clock. At \(j=L\) the death contribution is \(O(q)e^{-\theta L}\) and higher \(j\) contribute only from recoveries, bounded above by \(O_\epsilon(e^{-\theta L})\). Thus \(\mathcal LV\le C_\epsilon(1+q)e^{-\theta L}\) globally. Starting with \(j\ge L\), the probability of extinction in on-time \(v\) is at most \(e^{-\theta L}(1+C_\epsilon(1+q)v)\), by stopped Dynkin. Starting the star from the hub only, keeping it occupied for a sufficiently long fixed time has probability \(e^{-t_\epsilon}>0\), and at that time independent Bernoulli leaves give \(j\ge L\) with probability tending to one. Taking \(v=e^{(1-3\epsilon)q}\) proves the lower exponent.

For the upper exponent couple the on-time leaf count to the larger lossless chain \(Y\) with stationary initial law \(\operatorname{Bin}(n,\lambda/(1+\lambda))\), not reading the rate-one recovery marks or their independent loss sizes. At any recovery mark with \(G_0\ge Y\), the original clock must die if still live. Conditional on the entire \(Y\) path, the probability of no such mark through \(v\) is \(\exp(-\int_0^v(1+\lambda)^{-Y_t}\,dt)\). By the binomial Chernoff bound and Markov's inequality for the high-state occupation of \(Y\), the amount of time with \(Y_t>(1+\epsilon)n\lambda\) exceeds \(v/2\) with probability at most \(2\exp(-c_\epsilon n\lambda)\), uniformly in \(v>0\). Hence the survival probability on this clock through \(v\) is bounded by
\[
 e^{-(v/2)e^{-(1+2\epsilon)q}}+2e^{-c_\epsilon n\lambda}.
\]
Integrate up to a deterministic \(n^B\), with \(B\) fixed larger than \(2+(1+2\epsilon)\sup(q/\log n)\). At that cutoff the remainder in expectation is at most (4)'s worst-state physical lifetime times the displayed survival probability, by the strong Markov property on the hub clock. This is \(o(1)\), so the upper exponent in (13) follows on letting \(\epsilon\downarrow0\). Equations (11)–(13) in particular give \(\log B_H\sim q\) for the slowly divergent crossover \(q=o(\log n)\); for the lower bound at fixed positive logarithmic rates it suffices that \(B_H\ge B_*\), by attractiveness.

## 5. Concluding the phase assertions

If \(c_0=0\), the multiplier \(\zeta_n=D/n^{(k+1)/2}=n^{o(1)}\), so (1) gives \(q_n=o(\log n)\) and, when \(q_n\to0\), \(q_n=n^{-o(1)}\). Test \(\lambda=(1\pm\eta)\sqrt{q_n/n}\), with fixed \(0<\eta<1\). Along a subsequence \(q_n\to q_*\in(0,\infty)\), (11)–(12) give that the lower colony mean (8) and the leading upper mean in (9) converge to
\[
 \frac{\big((1\pm\eta)^2q_*\big)^{(k-1)/2}(e^{(1\pm\eta)^2q_*}-1)}
 {q_*^{(k-1)/2}(e^{q_*}-1)}.
\]
Along \(q_n\to0\) their common limit is \((1\pm\eta)^{k+1}\); along \(q_n\to\infty\), (11), (13) make them tend to \(0\) or \(\infty\), respectively. In (9) the other diagonal term and the off-diagonal product are \(o(1)\) by the displayed scale assumptions, and (8) applies by (4). The subsequence principle proves extinction below and survival above, whence (1).

If \(c_0>0\), take any fixed \(c_0<c<(k+1)/2\), arbitrarily close to \(c_0\); (4) gives \(\lambda^{k+1}T=o(1)\). The lower exponent in (13), (8), and \(D=n^{(k+1)/2-c_0+o(1)}\) give offspring mean at least \(n^{c-c_0+o(1)}\), hence survival. The cut estimate in §3 gives extinction for \(c<\min(c_0,c_{\rm cut})\). This proves (2).

Finally, if \(c_0<0\), test at \(\lambda=(1\pm\eta)D^{-1/(k+1)}\), so \(n\lambda^2\to0\). For survival, allow only one lifetime per infected vertex, and only infection of its children before death. Descendant hubs form a Galton–Watson process with mean \(D(\lambda/(1+\lambda))^{k+1}\), which exceeds one for the plus sign. For extinction dominate with BRW on the full tree. To one level-\(m(k+1)\) hub at distance \(d=m(k+1)\), the expected total number of visits is at most
\[
 \lambda^d\sum_{j\ge0}\binom{d+2j}{j}((n+1)\lambda^2)^j
 \ \le\ \lambda^d(1-4(n+1)\lambda^2)^{-d-1}.
\]
Indeed the binomial factor is bounded by \(4^j\binom{d+j}{j}\) by a ratio of products. For the minus sign, summing over \(D^m\) hubs gives a bound tending to zero as \(m\to\infty\) for every sufficiently large fixed \(n\). A surviving process must leave every finite set, since a finite cell with no continuing immigration has finite mean extinction time, and cannot pass this depth without such a hub. This proves extinction and the geometric equivalent.
