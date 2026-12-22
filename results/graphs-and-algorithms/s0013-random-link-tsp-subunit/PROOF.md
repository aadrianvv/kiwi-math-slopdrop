# The exact mean-field travelling salesman limit below pseudo-dimension one

Proposed proof, independently checked; not externally refereed. It imports the [exact 2-factor theorem](mean-field-exact-factors-all-pseudodimensions.md) and its constructive reserve lemma; it makes no Euclidean TSP claim or assumption on upper tails of the raw edge law.

**Theorem.** For every fixed real \(q>0\), give the unordered edges of \(K_n\) iid nonnegative real lengths with distribution function \(F(x)\sim x^q/q\) as \(x\downarrow0\). The length \(L_n\) of the shortest Hamiltonian tour satisfies
\[
 n^{1/q-1}L_n \ \longrightarrow\ \frac{\mathbb E(X+X')_+^{q+1}}{2(q+1)}
 \quad\text{in probability},
\tag{1}
\]
where \(X,X'\) are independent with the unique uncapped stationary law for the second-minimum Poisson recursion at intensity \(t^{q-1}\,dt\). Thus the normalized 2-factor/TSP gap tends to zero. For \(F(x)\sim Cx^q\) the right side rescales by \((qC)^{-1/q}\).

**Prior.** [Frieze, *On random symmetric travelling salesman problems*, 2004, Theorem 1 and §4](https://scispace.com/pdf/on-random-symmetric-travelling-salesman-problems-2aje4mpbwa.pdf) proves equality of the leading TSP and 2-factor costs for the uniform law via greedy joining and Pósa endpoint rotations with separately colored reserve edges. [Wästlund, arXiv:0908.1920, Theorem 3.1 and §3](https://arxiv.org/pdf/0908.1920#page=24) gives the TSP limit for \(q\ge1\); §3.1 remarks that the Frieze patching step can be modified for \(0<q<1\), but does not give the details or establish the exact finite 2-factor limit there. [D'Achille–Goldman–Grotto–Mattesini–Trevisan, 2026, Theorem 1.1](https://hexagonmath.org/pdf/2612.01782v1) give the independent-edge TSP/2-factor equality for their cost exponent \(r=1/q<1\), plus geometric comparison in that range. The new finite-limit scope here is \(0<q<1\), using the constructive exact-factor companion and a simpler reserve-based patch (fresh directed greedy rows and a separately screened, adaptively queried closure array). The earlier patching antecedents are essential credit, not novelty claims.

## 1. Independent arrays and a short-edge base factor

Write \(Q(e)=F^{-1}(1-e^{-e})\) using the generalized inverse. A unit exponential clock transformed by \(Q\) has the raw cost law. For any fixed \(0<\varepsilon<1/4\), realize the true clock on an unordered pair as the minimum of independent colored clocks:

* red rate \(1-4\varepsilon\) and augmentation rate \(\varepsilon\), each on unordered pairs, to obtain the base 2-factor;
* greedy rate \(\varepsilon/2\) **for each ordered direction**, both directions independent;
* rotation rate \(\varepsilon/2\) for each ordered direction, both directions independent;
* closure rate \(\varepsilon\) on unordered pairs.

The total rate per unordered pair is one. A chosen edge can be charged its own-color clock, after transforming by \(n^{1/q}Q\), since the true weight is no larger. All arrays are independent of one another; opposite clocks are independent within each directed array. For a fixed small \(e_0>0\) there is \(C_q<\infty\) with \(n^{1/q}Q(e)\le C_q(ne)^{1/q}\) whenever \(0<e\le e_0\), by the assumption on \(F\).

Apply the exact-factor construction with \(k=2\) to the red and augmentation arrays: take the red optimizer at fixed dilution parameter \(\theta\), then apply its independent reserve augmentation. At fixed \(\varepsilon\), its normalized cost per vertex (charged the indicated red or augmentation costs) is as close in probability as desired to at most \((1-4\varepsilon)^{-1/q}\beta_{q,2}\), by taking \(\theta\) large and then \(n\to\infty\); here \(\beta_{q,2}\) is the right side of (1). This uses the two-array proof, with independent rate-\(\varepsilon\) augmentation and red rate \(1-4\varepsilon\). No knowledge of the other arrays is needed to choose it.

Also, with probability tending to one at each such fixed \(\theta,\varepsilon\), every base edge has its red or augmentation clock at most \(C_{\theta,\varepsilon}\log n/n\). Indeed no red optimizer uses normalized cost \(>2\theta\), so a used red clock \(e\) has \(1-e^{-e}\le F(2\theta n^{-1/q})=O_\theta(n^{-1})\). For augmentation use the fixed-order-statistic exponential bound in the factor companion and a union bound on the \(2n\) lists. Their combined unordered clock graph at the stated threshold is contained in an independent-edge graph of density \(C'\log n/n\).

Consequently, with high probability the base 2-factor has at most \(n^{1/2}\) cycles of length at most
\[
 d_n=\left\lfloor \frac{\log n}{4\log\log n}\right\rfloor,
\tag{2}
\]
and has \(O(n\log\log n/\log n)\) cycles overall. To see this, for density at most \(C'\log n/n\) the expected count of all cycles of lengths \(3,\ldots,d_n\) in the whole threshold graph is at most \(\sum_{\ell=3}^{d_n}(C'\log n)^\ell/(2\ell)=n^{1/4+o(1)}\); the Markov inequality gives the first bound. The remaining cycles each use more than \(d_n\) disjoint vertices. This argument is uniform over all successful choices of the base in this clock threshold, so does not require a law for the optimizer's individual cycles.

## 2. Greedy phase uses fresh rows

Fix \(0<\gamma<q\). Open any base cycle by discarding one edge. Keep a single path \(P\) on the vertices already absorbed and let \(R\) be the union of remaining cycles. While \(|R|\ge n/(\log n)^\gamma\), from the current path endpoint \(a\) use its shortest outgoing greedy clock to some \(x\in R\). Open the cycle of \(x\) by deleting one incident edge \(xx'\) and attach it at \(x\), obtaining a path with new endpoint \(x'\). Orienting or cutting a cycle can be decided without consulting rows of unused vertices. In particular the row of the new endpoint has never been examined: it belonged to a remaining cycle until this step, and only rows of successive current endpoints are queried. Earlier information may contain incoming clocks at this vertex, but these are independent of its outgoing row. The base array and all later reserves are also independent of this adaptive greedy exploration.

Conditionally on the past, the chosen clock is exponential of rate \((\varepsilon/2)|R|\). Thus its conditional \(\mathbb E[(nE)^{1/q}]\) is \(O_{\varepsilon,q}((\log n)^{\gamma/q})\). At most one greedy choice is made per base cycle; condition on a base satisfying §1 to bound the total conditional expected normalized power of the greedy clocks by
\[
 O_{\varepsilon,q}\bigl(n\log\log n/(\log n)^{1-\gamma/q}\bigr)=o(n).
\tag{3}
\]
All such clocks are \(\le e_0\) with high probability by the same conditional exponential law and a union bound of \(n\) steps. Therefore the added normalized cost is \(o_{\mathbb P}(n)\). On termination, using (2), the number of cycles still outside the path is at most
\[
 m_n\le n^{1/2} + (n/(\log n)^\gamma)/d_n
      =O(n\log\log n/(\log n)^{1+\gamma}).
\tag{4}
\]

## 3. A rotation reserve and the bounded-depth endpoint count

In each directed rotation row take its fixed \(K\) shortest outgoing clocks, and write \(D\) for the undirected union of their proposed edges. The proposal destination sets are independent uniform \(K\)-subsets of the other \(n-1\) vertices. For a fixed sufficiently small \(\alpha>0\) and then large fixed \(K\), with high probability \(D\) is connected and
\[
 |N_D(S)|\ge8|S| \qquad(1\le |S|\le\alpha n),
\tag{5}
\]
where \(N_D(S)\) includes any vertices incident to an edge from \(S\) (it need not discard \(S\)). If the inequality fails at size \(s\), there is a set of \(8s\) vertices containing all destinations of the \(K\) proposals in every row of \(S\). A union bound is
\[
 \sum_{1\le s\le\alpha n}\binom ns\binom n{8s}(8s/(n-1))^{Ks}=o(1).
\]
For instance the bracket after bounding the binomials is \(C_K(s/n)^{K-9}\); choose small fixed \(16\alpha<1\), then \(K\) to make its value at \(\alpha\) less than \(1/2\), and split at \(\sqrt n\). A connected component of size at most \(\alpha n\) would violate (5); one of size between \(\alpha n\) and \(n/2\) would have all its own rows choosing internally, of probability at most \(2^n(0.51)^{K\alpha n}=o(1)\) after another increase in \(K\). This proves the joint assertion. Unconditionally, the sum of \((nE)^{2/q}\) over all the directed proposals (including both even if they share the same unordered edge) is \(O_{\mathbb P}(n)\), since the \(K\)-th exponential order statistic in a row has bounded \(n\)-scaled moments. All proposed clocks are \(\le e_0\) with high probability.

Here is a deterministic bounded-depth Pósa argument given (5). Given a path \(P\) with one original endpoint \(a\) kept fixed, let \(S_t\) be the other endpoints reachable using at most \(t\) ordinary rotations along edges of \(D\), all paths on the same vertex set and keeping \(a\) fixed. A rotation from a path with endpoint \(x\) at a pivot \(y\ne a\) joins \(x\) to \(y\), deletes the edge from \(y\) toward \(x\) in the path, and reverses the terminal segment. If a reachable endpoint has a \(D\) edge to a vertex outside \(P\), one can stop and extend directly into that vertex's cycle. Otherwise
\[
 N_D(S_t)\subseteq \{a\}\cup S_t\cup N_P(S_{t+1}).
\tag{6}
\]
To prove this, fix \(x\in S_t\) and a witness rotation sequence with current terminal endpoint \(x\). A vertex \(y\) not in \(\{a\}\cup S_t\cup N_P(S_t)\) has kept exactly its original incident path edges throughout the sequence: the first rotation changing it would make it an old or new terminal endpoint, or make it the pivot that loses an original edge to the new terminal endpoint. Both are excluded by this choice of \(y\). If such \(y\) is joined to \(x\) by \(D\), it is in \(P\) in the no-extension case. Its path neighbor \(z\) toward \(x\) then is originally adjacent to \(y\), and belongs to \(S_{t+1}\) by rotating via \(xy\) (or is \(x\) itself if this edge is already the final path edge). All other cases of \(y\in N_D(S_t)\) are included on the right of (6) directly. Thus (6) holds.

Since \(|N_P(S_{t+1})|\le2|S_{t+1}|\), while \(|S_t|\le\alpha n\) we grow by a factor at least \(3\) each round unless an extension is found. Consequently in \(O(\log n)\) rotations one either can extend or can reach at least \(\alpha n\) endpoints \(v\) with \(a\) fixed. For every such \(v\), take its witness path and repeat with \(v\) fixed. Unless some repeat finds an extension, at least \(\alpha^2 n^2/2\) distinct unordered endpoint pairs are possible for a path spanning exactly \(P\)'s vertices using \(O(\log n)\) rotations; division by two forgets endpoint order. This conclusion is deterministic on (5), without making the current path, its size, or its complement independent of \(D\).

## 4. Adaptive closure and cost

At each stage, if the construction in §3 finds an extension, execute its \(O(\log n)\) rotations, take the reserve edge from the reachable endpoint to a vertex on an outside cycle, and open and absorb that cycle. Otherwise the deterministic pair set in §3 offers at least \(\alpha^2 n^2/2\) possible closing edges. Query previously unqueried pairs in this set from the independent closure array, testing whether the clock is at most \(1/n\). Use at most \(C_\varepsilon n\log n\) queries per stage. If a closing edge succeeds, execute its witness rotations and close the path. If there are no outside cycles this is the Hamiltonian tour. Otherwise connectivity of \(D\) gives a reserve bridge from the closed path's cycle to an outside cycle; discard one edge at each bridge endpoint to open both cycles, and use the bridge to form a larger single path. This again absorbs one cycle.

There are at most \(m_n+1\) stages. On the high-probability event (4), the total test budget is \(O(n^2\log\log n/(\log n)^\gamma)=o(n^2)\), so a large pair set never exhausts its unqueried pairs. The choice of the next edge to query may depend on earlier answers or the other arrays but does not depend on the unrevealed closure clocks. Given the past, each fresh query succeeds with probability \(1-e^{-\varepsilon/n}\ge\varepsilon/(2n)\) for large \(n\). Taking \(C_\varepsilon\) large makes each stage failure probability \(O(n^{-3})\); the union over stages is \(o(1)\). Each successful closure has normalized cost \(O_q(1)\), and there are \(O(m_n+1)=o(n)\) of them. No independence of the possible endpoint set from *past* closure queries is used.

All rotations, direct extensions and post-closure bridges together insert at most \(O((m_n+1)\log n)=o(n)\) edges from \(D\) in the final tour. Count distinct surviving insertions, charging each one to any directed proposal which made it available. Cauchy–Schwarz and the square-power sum in §3 give total normalized cost \(o_{\mathbb P}(n)\) for these edges. The greedy additions in §2 already cost \(o_{\mathbb P}(n)\), and all discards only reduce the total. Thus at any fixed \(\varepsilon\), then sufficiently large fixed \(\theta\), we have patched the base to a tour with vanishing normalized overhead per vertex. The tour's upper bound tends to \(\beta_{q,2}\) as \(\varepsilon\downarrow0\). For its lower bound use the exact finite 2-factor limit since every tour is such a factor. This proves (1).
