# Chronological trace resistance: no universal rate, but a logarithm at bounded degree

Research draft. This answers the uniform-rate question of Benjamini–Gurel-Gurevich–Lyons (2007), and establishes a contrasting positive rate for all bounded-degree simple random walks. A [sharp bounded-degree companion](benjamini-gurel-gurevich-lyons-trace-resistance-sharp-bounded-degree.md) proves the squared-log rate fails even at degree three.

[Original, *Recurrence of random walk traces*, printed pp. 732–733](https://rdlyons.pages.iu.edu/pdf/AOP0204.pdf#page=2). For the graph \(T_n\) of edges traversed in the first n steps of the network walk from o, endow each traversed edge with unit conductance and define \(R(n)=\max_{x\in T_n}R_{T_n}(o,x)\). The authors ask whether there exists \(f(n)\to\infty\) such that \(\limsup R(n)/f(n)>0\) a.s. on every transient locally finite network; their specific speculation is \(f(n)=(\log n)^2\) (the source has a superscript). Their network definition permits arbitrary nonnegative conductances and locally finite, not necessarily bounded-degree, graphs. [Benjamini–Gurel-Gurevich–Schramm (2011), *Cutpoints and resistance of random walk paths*](https://arxiv.org/abs/0902.0115) provides a related lower bound on expected resistance to a fixed target for a finite-network walk **stopped at that target**. It is not a deterministic chronological almost-sure limsup statement. Targeted searches did not identify these exact chronological conclusions.

**Results.** (i) For every function \(f(n)\to\infty\) there is a transient unweighted simple tree on which \(R(n)/f(n)\to0\) almost surely. The same holds on a weighted network with maximum degree three. (ii) For every infinite connected simple graph of maximum degree \(D<\infty\), \(D≥2\), simple random walk satisfies
\[
  \limsup_{n\to\infty}\frac{R(n)}{\log n}\ \ge\ \frac{1}{5\log D}
  \qquad\text{a.s.}
\tag{1}
\]
Part (ii) does not assume transience and uses the chronological unit-edge trace. No monotonicity of \(R(n)\) is needed (adding shortcut edges to a trace can decrease a resistance).

## 1. Arbitrarily slow clocks without bounded-degree simple walk

Choose increasing integers \(N_k\) so that \(\inf_{n\ge N_k}f(n)\ge(k+1)^2\). Start with a rooted binary tree, and at every skeleton vertex of depth j attach \(M_j\) new leaves by unit edges. These finite pendant additions do not destroy transience: a finite-energy unit flow on the binary tree remains such a flow on the decorated network by assigning zero current to the added edges. The graph is still a locally finite unweighted simple tree.

Let \(\tau_k\) be the time the walk first reaches skeleton depth k; these times are almost surely finite since each finite union of depth levels and its leaves contains finitely many vertices and the walk is transient. On first arriving at depth \(k-1\), until taking a skeleton edge the walk alternates between that vertex and its leaves. At each step the conditional probability of taking a skeleton edge before any previous such departure is at most \(3/(M_{k-1}+3)\). Thus
\(\mathbb P(\tau_k<N_k)\le 3N_k/(M_{k-1}+3)\).
Choose the integers \(M_{k-1}\) to make these bounds summable. By Borel–Cantelli, \(\tau_k\ge N_k\) for all sufficiently large k. If \(n\in[\tau_k,\tau_{k+1})\), the trace is a tree of depth at most \(k+1\), so \(R(n)\le k+1\). Together with \(n\ge N_k\), this proves \(R(n)/f(n)\to0\).

For maximum degree three use instead a single ray of conductances \(2^{i+1}\) on successive skeleton edges and attach one leaf to each skeleton vertex with a sufficiently large edge conductance. The finite sum of ray resistances gives transience; taking the leaf conductance at depth \(k-1\) very large makes the conditional probability of a skeleton departure in the next \(N_k\) steps at most \(2^{-k}\), by the same per-step bound using the sum of its skeleton incident conductances. The resulting trace is again measured with **unit** weights, so the same depth estimate applies. Outgoing transition probabilities are not uniformly bounded below in this example.

## 2. Bounded-degree simple walk: productive fresh excursions

Fix \(D≥2\), and fix an integer \(k≥1\) for a block of trials. At a trial start let \(W\) be the finite visited set. Define \(U(W)\) to be W together with all connected components of \(G\setminus W\) with at most \(D^k\) vertices. Every component touches W because the graph is connected, and at most \(D|W|\) components do, so \(U(W)\) is connected and
\[
 |U(W)|\le (1+D^{k+1})|W|.
\tag{2}
\]
Wait until the first exit from \(U(W)\), which enters a previously unvisited component of \(G\setminus W\) with more than \(D^k\) vertices. There is a simple path of length k from the exit vertex inside that component, since a radius-\((k-1)\) ball has at most \(1+D+\cdots+D^{k-1}\le D^k\) vertices. Fix one such path measurably using a countable vertex enumeration. Run the walk for k further steps. With conditional probability at least \(D^{-k}\) it follows the chosen path exactly. In that case the path was wholly fresh and at its completion all k added edges are bridges to its endpoint in the **current trace**; hence \(R(n)\ge k\) at that chronological time. Regardless of success, begin the next trial from this new visited set.

Two estimates control the number of trials that fit in a time block. First, for any finite connected nonempty U, from any \(x\in U\) the mean exit time of simple random walk is at most \(2D|U|^2\). Wire the exterior to one vertex retaining the boundary edges (including parallel edges there). The wired finite network has at most \(D|U|\) edges, and the resistance from x to its exit vertex is at most \(|U|\) by a simple path. The commute-time identity bounds the one-way hitting expectation by their product times 2. The exit clock before wiring is identical.

Second, for k held fixed, the size of the next \(U(W')\) grows **additively**:
\[
 |U(W')|\le |U(W)|+(k+1)(1+D^{k+1}).
\tag{3}
\]
All added visited points before exit lie inside \(U(W)\), and at most \(k+1\) after exit lie outside \(U(W)\). Old small components can only shrink. An old large component which sees no newly visited point remains intact and large. If one sees \(a\) newly visited points, every component left after deleting those points touches a deleted point (by initial connectedness); hence at most \(Da\) can be newly small, of size at most \(D^k\) each. Sum over old large components, using \(\sum a\le k+1\), and add the \(k+1\) new visited points themselves. This proves (3) regardless of the path taken or the time spent in the old small components.

## 3. Converting the trials to deterministic chronological rates

Start successive epochs \(j=1,2,\ldots\) at their stopping times \(s_j\), beginning with \(s_1=0\). At the start of epoch j set \(k=\max(j,\lceil\log_D(s_j+1)\rceil)\), so \(|W|\le s_j+1\le D^k\), and hold this k fixed for \(J=kD^k\) successive trials. Then \(s_{j+1}\) is the end of the last trial. Each trial has finite expected waiting time conditional on its starting state, so all these stopping times are finite almost surely. The conditional probability that no trial in the epoch succeeds is at most \((1-D^{-k})^{kD^k}\le e^{-k}\); iterate the conditional success bound, without independence.

By (2)–(3), throughout that epoch every relevant U has size at most \(C_D k^2 D^{2k}\) deterministically, given k. The commute estimate and the k additional steps per trial therefore give
\[
 E[s_{j+1}-s_j\mid{\cal F}_{s_j}]\le C_D k^5 D^{5k}.
\]
For any fixed \(\varepsilon>0\), Markov bounds the conditional probability that the epoch lasts more than \(D^{(5+\varepsilon)k}\) by \(C_D k^5 D^{-\varepsilon k}\). These error probabilities, and the failure probabilities \(e^{-k}\), are summable over epochs since \(k\ge j\). Thus almost surely for every sufficiently late epoch it succeeds by time
\(s_j+D^{(5+\varepsilon)k}\le2D^{(5+\varepsilon)k}\).
At one time n in that epoch the fresh bridge path gives \(R(n)\ge k\), so \(\log n\le (5+\varepsilon)k\log D+\log2\). The successful epoch times tend to infinity. Taking a countable sequence \(\varepsilon\downarrow0\) gives (1).

The mechanism distinguishes the two kinds of uniformity: finite leaf stars of arbitrarily large degree defeat every prescribed clock rate, while a bound on degree controls both the fresh-path probability and the time/volume cost of looking for the next one. The [sharp bounded-degree companion](benjamini-gurel-gurevich-lyons-trace-resistance-sharp-bounded-degree.md) shows that the original squared-log speculation fails even on a transient simple tree of maximum degree three.