# Transient simple graphs with almost logarithmic random-walk range entropy

Research draft, 18 December 2026. For every \(\eta>0\) there is a fixed connected, locally finite, simple transient graph, with a specified root, such that its ordinary simple random walk has range \(R_n=\{X_0,\ldots,X_n\}\) satisfying
\[
 H(R_n)=O_\eta\!\left(\log(n+2)\,[\log\log(n+3)]^{2+\eta}\right).
 \tag{1}
\]
In particular \(H(R_n)=o((\log n)^2)\). The graph has unbounded degrees; the argument does not give a bounded-degree example or an optimal lower bound.

**Original question and priority.** Benjamini–Kozma–Yadin–Yehudayoff, [*Entropy of random walk range*, Ann. Inst. H. Poincaré Probab. Statist. 46 (2010), p. 1091, §3.3](https://projecteuclid.org/journals/annales-de-linstitut-henri-poincare-probabilites-et-statistiques/volume-46/issue-4/Entropy-of-random-walk-range/10.1214/09-AIHP345.pdf#page=12), state that transient spherically symmetric trees can have \(H(R_n)=O(\log^2 n)\) and ask whether the growth can be smaller for transient graphs. They do not require bounded degrees in that question. This also appeared in [their March 2009 preprint, §3.3](https://arxiv.org/pdf/0903.3179v1#page=17), beside a distinct question about vertex-transitive graphs. [Windisch (2010), Theorem 1.3 and Remark 3.5](https://arxiv.org/pdf/1001.0355) answers the vertex-transitive question and gives a nonuniformly transient example with entropy sublinear in expected range size, not the estimate (1). Targeted searches on the remaining exact question and a sub-log-squared bound found no matching earlier result.

## 1. The graph, and a coding bound for holes

Use disjoint complete graphs \(C_j\), \(j\ge0\), with \(M_j=A2^j\) vertices, and set
\[
 b_j=\left\lceil(j+2)[\log(j+2)]^{1+\eta}\right\rceil,\qquad b_{-1}=0 .
\]
Choose the integer \(A\) sufficiently large that each \(C_j\) contains disjoint left and right port sets of sizes \(b_{j-1},b_j\), leaving nonports. Join the right ports in \(C_j\) to the left ports in \(C_{j+1}\) by a matching of size \(b_j\). Only ports have an outside neighbor, and each has exactly one. Start at a nonport of \(C_0\). A unit flow crosses each matching uniformly and in each intermediate clique sends mass uniformly along all edges joining its two port sets. Those edge sets are disjoint, and the energies are \(1/b_j\) for a matching and \(1/(b_{j-1}b_j)\) for the corresponding internal flow. The initial redistribution has finite energy. Since \(\sum_j b_j^{-1}<\infty\), this proves transience.

We use the following elementary entropy bound. On an event \(V\) of probability \(p\), let \(S\) be a random missing subset of an \(M\)-element set, and \(B\in\mathbb N_0\) an auxiliary bin. Off \(V\), take the recorded outcome to be a special absent state. Suppose that, for every bin \(b\) and every element \(v\),
\[
 \Pr(V,B=b)\le s,\qquad
 \Pr(V,B=b,v\in S)\le s e^{-b}.
 \tag{2}
\]
Then the entropy of the recorded outcome is bounded by \(h(p)+C(p+Ms)\), and \(E[\mathbf1_V |S|]\le C Ms\). Here \(h\) is binary entropy, and logs are natural.

For the entropy, reveal whether \(V\) occurs, then reveal the bin only if \(S\ne\varnothing\), using a separate “full” indicator. If \(r_b=\Pr(V,B=b,S\ne\varnothing)\), then \(r_b\le Ms e^{-b}\) by the union bound, and the cost of this conditional message multiplied by \(p\) is at most \(C p+C\sum_b (1+b)r_b\): use the cross entropy against a fixed reference assigning mass \(1/2\) to “full” and distributing the rest geometrically. Given a nonempty bin, subadditivity bounds the entropy of the remaining subset by the sum of its membership-bit entropies. For \(u=\Pr(V,B=b,v\in S)\), use
\[
 r_b h(u/r_b)\le u\log(e r_b/u)\le s\,e^{-b}(1+b),
\]
because \(u\le r_b\le s\) and \(u\le s e^{-b}\). Sum over all elements and bins. The bound for expected missing count follows directly from (2). Constants in (2) may be absorbed into \(s\). Whenever a larger recorded set is known to contain the initially observed set on \(V\), it costs at most \((\log 2)E[\mathbf1_V|S|]\) more in conditional entropy to specify the added elements. We will also use this conditional bound restricted to a known event on which the containment holds.

## 2. Old cliques: trace until a farther clique is reached

Let \(\tau_j\) be the first entrance into \(C_j\). Fix \(K>j\), and record the \(C_j\) trace from time \(\tau_j\) up to \(\tau_K\), counting only steps in the trace on \(C_j\) and killing it at \(\tau_K\). These hitting times are almost surely finite; until \(\tau_K\), the walk stays in a finite region with access to \(C_K\). The entrance point in \(C_j\) is a left port, or the prescribed nonport for \(j=0\).

Let \(c_{j,K}\) be the conductance from \(C_j\) to \(C_K\) when each is shorted to one terminal (the graph outside these cliques can be stopped or removed on the unused side). The chance of killing the censored walk on its next step from \(x\in C_j\) is \(q_x\), zero except at right ports. There it equals \(1/M_j\) times the chance from the outside neighbor to hit \(C_K\) before returning to \(C_j\). Hence \(\sum_x q_x=c_{j,K}/M_j\), by the unit-voltage current formula. The disjoint matchings give
\[
 c_{j,K}\le\left(\sum_{i=j}^{K-1}1/b_i\right)^{-1}.
 \tag{3}
\]
Indeed every unit flow crosses each such matching with net current one and energy at least \(1/b_i\).

Write \(M=M_j\). The substochastic trace transition from \(x\) to any given \(y\in C_j\) is at most \(2/(M-1)\): the direct step contributes at most \(1/(M-1)\), and any return excursion uses the sole outside edge, also of probability at most \(1/(M-1)\). The transition from \(x\) to \(y\ne x\) is at least \(1/M\), from the direct clique edge. Let \(T=t\) if the trace is last alive at local index \(t\), so its next step is killing. Killing at \(t=0\) is impossible from the entrance port. For \(t\ge1\), use the upper bound on the last transition to the pre-killing vertex, then sum its killing probabilities. This gives \(\Pr(T=t)\le C c_{j,K}/M^2\). Moreover, successive direct chances to visit a given vertex \(v\), before killing and while not at \(v\), bound the probability of still being alive and having missed \(v\) at index \(t-1\) by \((1-1/M)^{t-1}\). Using again the last transition bound followed by killing yields
\[
 \Pr(T=t,\ v\text{ missed in this trace})\le C\,c_{j,K}M^{-2}e^{-t/M}.
\]
These estimates hold uniformly over entrance vertices (with the stated non-killing entrance property). For \(B=\lfloor T/M\rfloor\), condition (2) follows with \(p=1\) and \(s=C c_{j,K}/M\). Thus the trace set in \(C_j\) has entropy \(O(1+c_{j,K})\), and its expected number of holes is \(O(c_{j,K})\). Summing these bounds over the old cliques \(j<K\) costs at most
\[
 C K+C\sum_{j<K} c_{j,K}
 \ \le\ C K+C b_{K-1}\sum_{r=1}^K r^{-1}
 =O_\eta(K[\log(K+2)]^{2+\eta}).
 \tag{4}
\]

We will apply this with \(K=\lfloor\tfrac12\log_2 n-D\log_2\log(n+2)\rfloor\) for a fixed sufficiently large \(D\) and large \(n\). Uniformly over initial states before \(C_K\), \(E_x\tau_K\le C 4^K\). Indeed, in the finite graph stopped at the single terminal obtained by shorting \(C_K\), the number of edges is \(O(4^K)\). The effective resistance from any \(x\) to that terminal is bounded uniformly by injecting at \(x\) to its clique's right ports along direct edges and using the finite part of the above flow. The commute-time identity gives the bound for a one-way hit, and the walk before reaching the terminal is unchanged. Iterating Markov's inequality using the strong Markov property gives \(\Pr(\tau_K>n)\le 2^{-\lfloor n/(C'4^K)\rfloor}\), smaller than \(n^{-10}\) for large \(n\). On success, the old-clique trace sets up to \(\tau_K\) are contained in the actual range at \(n\), so (4) also pays for identifying added vertices. On failure all vertices are in the first \(K\) cliques, and their arbitrary subsets can be encoded in \(O(2^K)\) bits, multiplied by this tiny failure probability.

## 3. Young cliques: first-run trace, and an entrance atom bound

For \(j\ge K\) use only the first sojourn in \(C_j\), from its entrance until the first exit or time \(n\), whichever comes first. If no entrance occurs by \(n\), record absence. Put \(p_j=\Pr(\tau_j\le n)\) and \(B_j=b_{j-1}+b_j\). We show that (2) for the missed vertices of this first run holds with \(p=p_j\) and \(s=C p_{j-1}B_j/M_j\).

For every \(1\le j\) and every integer \(u\le n\),
\[
 \Pr(\tau_j=u)\le C p_{j-1}b_{j-1}/M_{j-1}^2 .
 \tag{5}
\]
To verify it, first start at an entrance to \(C_{j-1}\) (or at the root for \(j=1\)). At any positive step before the first hit of \(C_j\), each right port of \(C_{j-1}\) could only have been reached from inside \(C_{j-1}\) on the last step: a lower-clique arrival uses a disjoint left port, while an upper-clique arrival is ruled out. Its probability on that step is at most \(1/(M_{j-1}-1)\). Next the matching edge has probability \(1/M_{j-1}\). A first hit cannot occur at step one from the entrance left port or the root. Summing over right ports bounds every first-passage time atom uniformly in the entrance state. Apply the strong Markov property at \(\tau_{j-1}\) to obtain (5). The same argument, summing over steps from any entrance state, gives \(p_j\le p_{j-1}\min(1,C(n+1)b_{j-1}/M_{j-1}^2)\).

Set \(M=M_j\) and let \(t\) be the last local index of the first run, either the index before its exit or its index at observation time \(n\). Bin it by \(b=\lfloor t/M\rfloor\). Conditional on an entrance, exits at any \(t\ge1\) of this sojourn have probability at most \(C B_j/M^2\), by the last-step internal transition and the final port exit. Jointly with missing \(v\), the probability is at most that bound times \(C e^{-t/M}\), just as for the censored walk in §2. Immediate exit (\(t=0\)) has probability at most \(1/M\) and belongs only to bin zero. Thus the exited-run case of (2) follows, with \(s=C p_j B_j/M\le C p_{j-1}B_j/M\).

If the first run is still ongoing, its age \(t\) means entrance at \(n-t\). By (5) each such entrance time has probability at most \(C p_{j-1} b_{j-1}/M_{j-1}^2\); conditional on that entrance, the chance to miss \(v\) and stay inside through local index \(t\) is at most \(e^{-t/M}\). Multiply by the bin width \(M\), and use \(M/M_{j-1}=2\), to get the same \(s\). Combining the cases proves the claim.

The entropy to record the first-run sets (with possible absence) and then their added vertices up to time \(n\) is therefore at most
\[
 C\sum_{j\ge K}\big[h(p_j)+p_j+p_{j-1}B_j\big].
 \tag{6}
\]
Only finitely many indices can have been visited at time \(n\). For \(J=\lceil\tfrac12\log_2(n+2)+D\log_2\log(n+3)\rceil\), the terms \(K\le j\le J\) cost \(O_\eta((J-K+1)J[\log(J+2)]^{1+\eta})\). Beyond \(J\), each multiplicative bound on \(p_{j+1}/p_j\) following (5) is at most \(1/2\) for our choice of \(D\). Indeed \(b_j\le C_\eta(j+2)^2\) and \(M_j=A2^j\), so the factor is maximized in this tail at its first index using that elementary bound. Thus \(p_{J+\ell}\le2^{-\ell}\); the rest of (6) is \(O_\eta(1+J[\log(J+2)]^{1+\eta})\) by geometric summation. Since \(J-K=O(\log\log n)\), (6) has the order claimed in (1).

Formally one can encode the success flag of §2 with constant cost, the old recorded traces (allowed to use future walk randomness in this entropy upper bound), the young first-run traces, and the remaining subsets in each clique given those records. On success old and young additions have the stated expected hole bounds; on failure the old part has the finite-region bound of §2, and the young part is absent. Entropy subadditivity and the conditional support bound therefore give (1) from (4) and (6), with constants enlarged for bounded \(n\).
