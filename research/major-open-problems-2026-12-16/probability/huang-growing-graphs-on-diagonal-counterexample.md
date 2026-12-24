# An on-diagonal counterexample for Huang’s growing-graph speculation

Research draft. Separate companion to the volume-clock recurrence theorem; not a counterexample to recurrence.

**Theorem.** There is a deterministic increasing sequence of finite connected induced subtrees \(G_t\) of a fixed one-ended tree of maximum ordinary degree three, containing a common root \(o\), for which the half-lazy simple random walk started at \(o\) satisfies
\[
  \liminf_{t\to\infty}|V(G_t)|\,\mathbb P_o(X_t=o)=0 .
\tag{1}
\]
The same sequence of vertex sets works for ordinary simple random walk on the multigraph with exactly three fixed self-loops at every active vertex. Thus in the latter model the counterexample even has nested *induced weighted* graphs, \(\frac12\)-laziness and reversible vertex weights between four and six. In both versions \(\sum_t |V(G_t)|^{-1}=\infty\).

## 1. The source and the scope

Ruojun Huang, *On random walk on growing graphs*, Ann. Inst. H. Poincaré Probab. Statist. **55** (2019), 1149–1162, [DOI](https://doi.org/10.1214/18-AIHP913); [arXiv:1607.00552, p. 7, Remark 1.15](https://arxiv.org/pdf/1607.00552#page=7), proposes the on-diagonal specialization of (21) for “any growing \(G_t\uparrow G_\infty\) of uniformly bounded degrees.” Its right side is \(c/v(t)\), with \(v(t)\) the sum of reversible vertex weights, not the graph radius. The explicit model is in (3)–(8) on PDF pp. 3–4: each self-loop is counted once, and the step from \(t\) to \(t+1\) uses the graph at \(t\). Three fixed loops meet the original model exactly and make \(v(t)\) comparable to the cardinality above. Alternatively the usual half-lazy walk can be represented by an increasing number \(d_t(x)\) of loops at vertex \(x\), all weights between two and six. The ambient unweighted graph is a tree in either case.

This refutes Remark 1.15 even with constant \(c\) allowed to depend on the entire deterministic sequence. It does not refute Proposition 1.13, which imposes geometry, isoperimetry, and volume regularity, or the distinct recurrence conjecture discussed immediately afterward. The pointwise assertion is strictly stronger than what is needed for recurrence.

## 2. A stage

Use the ray \(r_0=o,r_1,r_2,\ldots\). Begin with \(\{r_0,r_1\}\). In stage \(j\geq1\), first extend the old graph on the ray through \(r_{2j}\). At \(r_{2j-1}=b\) reveal a fresh simple path beginning with \(L=L_j\) edges from \(b\) to a vertex \(a\), then continuing beyond \(a\). Write \(A\) for the segment starting at \(a\), including \(a\), with a total of \(M=2^{H+1}-1\) vertices, where \(H=\lceil4\log_2 L\rceil\). The \(L-1\) intermediate stem vertices are outside \(A\). All newly revealed edges remain present forever. Choose the integer \(L_j\) larger than the total size of the preceding graph plus \(2j+10\), and at least \(e^{j+10}\). Thus the graph before the next addition has \(M+O(L)\) vertices and its stationary mass outside \(A\) is at most \(CL/M\).

Keep this graph unchanged for a deterministic number of steps, at least \(M\), long enough that the law starting from any vertex is within \(M^{-2}\) in total variation of its stationary law. This is possible by finite irreducible lazy convergence, and hence holds also for the actual incoming law. Let \(s=s_j\) be the next time just after those steps. At graph time \(s\) attach by one edge from \(r_{2j}\) the root \(g\) of a fresh complete binary tree \(B\) of height \(H\), having \(M\) vertices. Keep the resulting graph fixed at least through time \(s+T\), where
\[
 T=\left\lfloor L^2/(100\log L)\right\rfloor.
\]
The position \(X_s\) has used only steps on earlier graphs, so under the starting law for this new interval it lies outside \(A\) with probability at most \(CL/M+M^{-2}\). All volumes during the interval are \(\asymp M\).

Let \(\tau_o\) be the first hit of \(o\) after activation, counting time zero as a hit if the walk starts at \(o\). A walk starting in \(A\) cannot hit \(o\) without some excursion into its private stem crossing all the way to \(b\) without first returning to \(a\). At the entrance to the stem, the distance in the direction toward \(b\), stopped at its endpoints, is a martingale with increments of absolute value at most one. The distance still to travel is \(L-1\). Maximal Azuma gives conditional probability at most \(\exp(-(L-1)^2/(2T))\) for that excursion to succeed in at most \(T\) steps. Union over the at most \(T\) departures from \(a\) to the stem in the observation interval, using the strong Markov property at entrance times. In particular
\[
 \mathbb P(\tau_o\leq T)\leq CL/M+M^{-2}+T L^{-12}.
\tag{2}
\]
Indeed \(L\geq2\) gives \((L-1)^2\geq L^2/4\). Nothing about moves after unsuccessful excursions is conditioned on in this estimate.

## 3. Uniform return counts across the outside excursions

On the frozen graph after activation, uniformly over starting vertices \(x\),
\[
 \mathbb E_x\left[\sum_{u=0}^T{\bf1}_{\{X_u=o\}}\right]\leq C j(1+T/M).
\tag{3}
\]
To see this before the first visit to \(g\), start at the first visit to \(o\), if any, by the strong Markov property. The root hit count until \(g\), starting from \(o\), has mean at most \(4(2j+1)\). Indeed the direct path from \(o\) to \(g\) has \(2j+1\) edges. Deleting holding and excursions away from that path makes the successive path moves nearest-neighbor simple random walk there. Every excursion returns to its attachment vertex in the finite tree; uniformity of the next path direction follows on removing the failed choices. Each visit to \(o\) has probability at least \(1/4\) to step along the path and then probability \(1/(2j+1)\) to reach \(g\) before \(o\). This gives the asserted geometric bound, including holding visits.

After the first visit to \(g\), consider, in a copy frozen at its interval graph forever, the infinite trace of genuine moves within \(B\). Delete holding steps and all excursions outside \(B\), which necessarily leave and return at \(g\). This trace is ordinary nonlazy simple random walk on \(B\) from \(g\). At every trace visit to \(g\), before the next genuine move the mean number of outside excursions is \(1/2\): among the three nonholding choices, exactly one goes outside and two go to the children. By the same Markov bound just proved, each outside excursion, conditional on beginning, contributes at most \(4(2j+1)\) expected visits to \(o\) before returning to \(g\). These conditional expectations apply even for excursions taking very long. The count of visits up to time \(T\) is bounded by counting the *entire* excursions initiated before each of the first \(T+1\) possible internal departures, including any visits after time \(T\). The Markov property at the begin-times of trace steps therefore bounds the post-\(g\) contribution by \(Cj\) times the expected number of visits to \(g\) at trace indices \(0,\ldots,T\).

The trace's depth from \(g\) moves outward with probability \(2/3\) and inward with probability \(1/3\) at positive interior depths, with forced reflection at both endpoints. Before its first visit to depth \(H\), the expected count of depth-zero visits is at most two: from depth one the chance of returning to zero before \(H\) is at most \(1/2\). Thereafter, each departure from depth \(H\) initiates a trial starting at \(H-1\) whose chance of hitting zero before \(H\) is \((2^H-1)^{-1}\), by the gambler's ruin formula. Conditional on such a hit it initiates a group of mean at most two visits to zero before \(H\) is reached again. There are at most \(T\) trial starts by trace time \(T\). Counting whole groups, possibly extending beyond that horizon, bounds the expected depth-zero count at indices \(0,\ldots,T\) by \(2+2T/(2^H-1)\le C(1+T/M)\). This proves (3), without an assumption about the return-time duration of an outside excursion.

## 4. Choice of observation times

Apply the strong Markov property at the first post-activation hit of \(o\). From (2)–(3),
\[
 \sum_{u=0}^{T}\mathbb P_o(X_{s+u}=o)
 \le Cj(1+T/M)\left(CL/M+M^{-2}+T L^{-12}\right).
\]
Choose a deterministic minimizer \(u_j\) in the integer interval \([\lceil T/2\rceil,T]\), of length \(\asymp T\). Since \(M\asymp L^4\) and \(L=L_j\ge e^{j+10}\), its volume times the probability is at most
\[
 Cj(1+T/M)\left(\frac{L}{T}+\frac1{MT}+ M L^{-12}\right)
   \longrightarrow 0.
\]
This proves (1); one could equally use the mean normalized probability throughout that interval. Both ordinary degrees and vertex weights stay uniformly bounded; all displayed \(G_t\) are induced on their active vertices in the respective tree or fixed-loop model. Their union has one end because only finite trees attach to the ray. The waiting interval of length at least \(M\) in each stage contributes a positive constant to the reciprocal-volume sum. It can if desired be made long enough that on the waiting interval a visit to \(o\) has probability at least \(1-2^{-j}\), uniformly over all incoming states, giving recurrence of this very example directly by Borel–Cantelli. Thus the failure is genuinely about the pointwise lower bound, even in a recurrent example.

Priority check: the printed conjectural sentence and original walk convention are as above. Targeted searches for Huang's remark, pointwise growing-graph lower bounds, and later recurrence work did not find this counterexample. No new proof of the positive estimates under Huang's stated stronger geometric assumptions is claimed.