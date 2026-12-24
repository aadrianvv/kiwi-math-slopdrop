# Arbitrarily slow subsequences of range entropy on transient simple graphs

**Theorem.** For every deterministic \(g:\mathbb N\to(0,\infty)\) with \(g(n)\to\infty\), there exist a fixed connected, locally finite, simple transient graph, a fixed starting vertex, and deterministic integers \(n_j\uparrow\infty\) such that, for ordinary discrete-time simple random walk on that graph,
\[
 H(\{X_0,\ldots,X_{n_j}\})/g(n_j)\longrightarrow0.
\]
Thus there is no universal divergent lower rate that holds eventually on all locally finite simple transient graphs, even with graph-dependent positive constants. This is a subsequence theorem with unbounded degrees, not an all-times or bounded-degree estimate. The example is amenable.

**Question and priority.** Benjamini, Kozma, Yadin and Yehudayoff, [*Entropy of random walk range* (2010), p. 1091, §3.3](https://projecteuclid.org/journals/annales-de-linstitut-henri-poincare-probabilites-et-statistiques/volume-46/issue-4/Entropy-of-random-walk-range/10.1214/09-AIHP345.pdf#page=12) ([2009 preprint, p. 17](https://arxiv.org/pdf/0903.3179v1#page=17)), ask how small range entropy can be in transient graphs and whether it can be below the cited \(O((\log n)^2)\) examples. [Windisch, Theorem 1.3 and Remark 3.5](https://arxiv.org/pdf/1001.0355) answers their distinct vertex-transitive question and treats relative entropy-to-range size in a nonuniformly transient example. The [existing same-project all-times construction](benjamini-kozma-yadin-yehudayoff-low-range-entropy.md) already beats the logarithm-squared benchmark, with \(O_\eta(\log n(\log\log n)^{2+\eta})\); we use its local missing-vertex coding idea. The new assertion removes every divergent subsequential lower envelope. It does not replace the earlier all-times upper bound. Searches under the exact question, arbitrary slow range entropy, and subsequence entropy found no matching earlier result.

## 1. The graph and the transport cost

Set \(b_j=2^j\) for \(j\ge1\) and \(b_0=0\). Stage \(j\) contains two disjoint cliques \(A_j,B_j\) of size \(M_j\), followed by \(L_j=n_j+1\) disjoint independent layers \(D_{j,1},\ldots,D_{j,L_j}\), each with \(M_j\) vertices. Set
\[
 n_j=\big\lceil M_j(\log M_j)^2\big\rceil.
\]
An \(A_j\)-to-\(B_j\) matching, a \(B_j\)-to-\(D_{j,1}\) matching, and a \(D_{j,L_j}\)-to-\(A_{j+1}\) matching each have \(b_j\) edges. All consecutive \(D\) layers are joined by complete bipartite graphs. There are no other inter-block edges. Left and right port sets within each clique are disjoint, and the walk starts at a nonport of \(A_1\). Choose \(M_j\ge 4b_j+4\).

Write \(V_{<j}\) for the total number of vertices of all earlier stages. The sizes will be chosen successively. Let \(\tau_{A_j}\) denote the first hit of \(A_j\). After fixing previous stages and choosing the \(b_{j-1}\) outgoing ports in the last previous layer, the law of \(\tau_{A_j}\) does not depend on \(M_j\): collapse the first-hit target to a killing state. The remaining graph is finite and connected to the target, so the first-hit tail is bounded by \(C_j e^{-c_j t}\), with fixed \(c_j>0\). This follows by finding from every state a positive-probability path to the target and iterating the minimum success probability in blocks of a common maximum length. In the first stage \(\tau_{A_1}=0\). We may therefore choose \(M_j\) so large that
\[
\begin{gathered}
 M_j\ge V_{<j},\quad n_j>n_{j-1},\quad
 \Pr(\tau_{A_j}>n_j/2)\le M_j^{-3},\\
 L_j/M_j^2\le2^{-j},\qquad b_j^2(\log M_j)^7/M_j\le1,\qquad
 g(n_j)\ge j(V_{<j}+b_j+1).
\end{gathered}\tag{1}
\]
Enlarging \(M_j\) permits all requirements. The graph is fixed once these deterministic choices have been made.

Transience follows from a finite-energy unit flow. On each matching send equal current \(1/b_j\). Through a clique whose left and right port sets have sizes \(u,v\), send \(1/(uv)\) directly from each left port to each right port; the energy is \(1/(uv)\). At the initial root use equal flow to the first right ports. At \(D_{j,1}\) redistribute to uniform mass on \(D_{j,2}\) in one complete bipartite transfer, with energy \(1/(b_jM_j)\). At the final transfer use uniform mass on \(D_{j,L_j-1}\) and end uniformly on the \(b_j\) outgoing ports of the last layer, with the same energy; take \(L_j\ge3\). All intermediate transfers have energy \(1/M_j^2\). The three matchings of stage \(j\) contribute \(3/b_j\). The total is finite by (1) and the geometric growth of \(b_j\). Local finiteness is immediate; the sets consisting of the first \(j\) stages have boundary \(b_j\) and volume at least \(M_j\), with ratio tending to zero (already by \(L_j/M_j^2\le 2^{-j}\)). No uniform-degree or nonamenability input is used.

## 2. First-run coding with quantitative error

We recall the simple missing-set coding lemma, including an optional absent symbol. Suppose a set \(S\) of missed vertices in an \(M\)-vertex block is recorded on \(V\), otherwise it is absent. Let \(B\ge0\) be an integer bin. If for all \(b,v\)
\[
 \Pr(V,B=b)\le s,\qquad
 \Pr(V,B=b,v\in S)\le C s e^{-b},
 \tag{2}
\]
then the entropy of this message and its expected missing mass on \(V\) are \(O(1+Ms)\) and \(O(Ms)\), respectively. Indeed, emit absence/full/nonempty first. Write \(r_b=\Pr(V,B=b,S\ne\varnothing)\); then \(r_b\le C Ms e^{-b}\). The expected charge for the bin on nonempty outcomes is at most \(C'\sum_b(1+b)r_b\), by the geometric cross entropy. For given nonempty bin, encode each membership bit. With \(u=\Pr(V,B=b,v\in S)\le r_b\le s\), its unconditional charge is \(r_b h(u/r_b)\le u\log(es/u)\le C'(1+b)s e^{-b}\). Summing bounds both assertions. Constants throughout are absolute. If the eventual visited set contains the first-run visited set, the extra information needed is at most \((\log2)\) times the expected number of first-run holes, by listing the bits on those holes; on an absent outcome from no entrance there is no visited set to encode.

Now fix \(j\), with \(M=M_j\), \(n=n_j\), and \(b_*=b_j\). In either clique, a nonport has degree \(M-1\), and a port has degree \(M\) with precisely one external edge. In a first sojourn starting at any prescribed entrance (or root), let the final local index before its first exit be \(t\), when it exits by \(n\). A direct target \(v\) has at least \(1/M\) chance to be visited at every internal step from a different vertex. Thus, for \(t\ge1\), survival while missing \(v\) to index \(t-1\) costs at most \((1-1/M)^{t-1}\). The last internal step into any specified port costs at most \(1/(M-1)\), and its exit edge costs \(1/M\). Consequently the exited-run mass at a fixed \(t\ge1\) is at most \(C b_*/M^2\), and jointly missing \(v\) it is at most \(C b_* e^{-t/M}/M^2\). This holds uniformly in the available horizon, truncated if necessary; \(t=0\) costs at most \(1/M\). Each clique has at most \(2b_*\) ports. The bins \(\lfloor t/M\rfloor\) satisfy (2) with \(s=C b_*/M\) on the exited-by-\(n\) event, including integration over entrance time and vertex.

For \(A_j\), if the first run is ongoing at \(n\) and \(\tau_{A_j}\le n/2\), a union bound bounds the probability it misses any vertex by \(M\exp(-n/(2M))\), since the unconditional event of no exit and missing a specified vertex is bounded by the same internal hazard. Adding the first failure probability in (1), the rare ongoing/nonfull event has probability \(O(M^{-3}+M e^{-n/(2M)})\). Use one flag and \(M\) bits there, and no subset bits if full (nor if absent). Its entropy and expected missing mass are \(O(1)\). Combining with (2) and coding extra visits, the actual \(A_j\) range costs \(O(1+b_*)\).

For \(B_j\), denote its first entrance time by \(\tau_B\). For every integer \(u\),
\[
 \Pr(\tau_B=u)\le b_*/(M(M-1)).
 \tag{3}
\]
Indeed, a right port of \(A_j\) just before this first passage could only be entered by an internal last step: arrivals from the left use disjoint ports, and arrivals from \(B_j\) are impossible. Time zero is not such a port. A fixed port reached internally has last-step probability at most \(1/(M-1)\), followed by crossing probability \(1/M\). This reasoning applies uniformly after a prescribed entrance to \(A_j\), with the time shifted accordingly.

If the first \(B_j\) run is ongoing at \(n\) and is of age \(t\), its entrance occurred at \(n-t\). Conditional on that first entrance time and vertex, staying inside and missing a given vertex for \(t\) steps has probability at most \((1-1/M)^t\), by the strong Markov property. Multiplying by (3) and summing \(M\) ages per bin shows (2) for the ongoing event too, with \(s=C b_*/M\). Together with the exited-run bound and absent flag, the first-run code and expected holes cost \(O(1+b_*)\); adding the remaining visits gives the same entropy bound for the actual \(B_j\) range.

## 3. The rare fast transfer and the selected horizons

Uniformly from its allowed entrance, the probability of hitting \(B_j\) from \(A_j\) within \(n\) is at most \(C n b_*/M^2\), by summing (3); excursions backward do not change the last-step proof. The identical argument gives probability at most \(C n b_*/M^2\) of hitting \(D_{j,1}\) within \(n\) after first entrance to \(B_j\): its left ports are distinct from the right ones. Thus the strong Markov property gives
\[
 \Pr(\tau_{D_{j,1}}\le n)\le C(n b_*/M^2)^2.
 \tag{4}
\]
Regardless of the trajectory, the next stage is unreachable by time \(n\), since \(L_j=n+1\) and the layer index can change by at most one per step. The entire available vertex set has \(Q\le V_{<j}+M(L_j+2)=O(Mn)\) vertices. Conditional on the rare event in (4), the highway part of the range has at most \((Q+1)^{n+1}\) possibilities (a word of visited vertices with a blank symbol suffices). It costs at most a constant for the indicator plus
\[
 C(n b_*/M^2)^2(n+1)\log(Q+1)
 \le C' b_*^2(\log M)^7/M
 =O(1)
\]
for the conditional message. No probability conditioning on later stages is involved.

Finally encode the subset of previous vertices in \(V_{<j}\) bits and use the two clique messages and the highway message. Entropy subadditivity yields
\[
 H(R_{n_j})\le C\big(V_{<j}+b_j+1\big)\le C\,g(n_j)/j
\]
by (1), completing the proof.
