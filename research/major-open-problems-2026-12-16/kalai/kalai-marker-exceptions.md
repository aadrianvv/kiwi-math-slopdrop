# Marker stars with exceptional nearby twins

This strengthens the [companion marker-star criterion](kalai-marker-stars.md) for graphs with large classes of nearly coincident neighborhoods. Use its notation \(q(j)=(1+j/2)(2/3)^j\), and assume \(G\) connected, maximum degree \(\Delta\ge2\) and minimum degree \(\delta\). Fix \(L\le\delta-1\) with \(q(L)\le1/(16\Delta^6)\). At a candidate center \(v\) define
\[
 B_v=\{u\in B(v,2)\setminus\{v\}:|N(u)\setminus N[v]|<L\},\qquad b_v=|B_v|.
\]
Let \(S\) be any set of pairwise distance at least seven with \(b_v\le\delta-L-1\) at each of its members. Set \(\eta_v=(2/3)^{b_v+1}\). The nonempty face count satisfies
\[
 \log\big(s(L_G)/3^n\big)
 \ \ge\ \tfrac12\sum_{v\in S}\eta_v-4nq(\delta).
\]
In particular \(\sum_{v\in S}\eta_v\ge8nq(\delta)\) ensures the strict Kalai bound, without a restriction on the order.

For example, let \(\Delta\ge10\), \(L=\lceil24\log\Delta\rceil\le\delta-1\). If at least a fraction
\[
 8(1+\Delta^6)(1+\delta/2)(2/3)^L
\]
of vertices satisfy \(b_v\le\delta-L-1\), greedy packing suffices: the selected centers each have \(\eta_v\ge(2/3)^{\delta-L}\), and \(|B(v,6)|\le1+\Delta^6\). The assumed fraction is at most \(16\Delta^{-2.7}\) and \(q(L)\le1/(16\Delta^6)\) since \(1+L/2\le\Delta\), \(1+\delta/2\le\Delta\), and \(24\log(3/2)>9.7\). In particular all \(d\)-regular graphs, \(d\) sufficiently large, satisfy the strict bound if every vertex has at most \(d-1-\lceil24\log d\rceil\) exceptional neighbors in this distance-two sense. This does not cover arbitrary regular graphs.

**Proof.** Use independent blocks on \(N[v]\cup B_v\) for the centers \(v\), and singletons on the remaining vertices. Retain all ordinary ternary words on each block. Also permit marked words with center special of sign \(\sigma\), with independent choices as follows:

* On \(N(v)\setminus B_v\) use ordinary \(\sigma\), ordinary zero, or marked zero.
* On \(N(v)\cap B_v\) use ordinary zero or marked zero.
* On \(B_v\setminus N[v]\) use ordinary \(-\sigma\) or ordinary zero.

The ratio of marked to ordinary word counts on this block is exactly \(\eta_v\). The sample space is uniform on \(3^n\prod_v(1+\eta_v)\) words. Use the same goodness tests as the [marker-star note](kalai-marker-stars.md): ordinary nonzeros need at least two ordinary opposite-sign neighbors; special centers need at least two marked-zero neighbors. The same potential and decoder apply verbatim, as the extra exceptional vertices outside \(N[v]\) are ordinary and do not touch \(v\).

A vertex test reads at most one center block, since the centers are at distance at least seven. If the affected block is in ordinary mode, the failure probability is at most \(q(\delta)\). If in marked mode at \(v\), condition on its sign \(\sigma\) and the tested vertex symbol. The center itself has independent neighbors marked with probabilities at least \(1/3\). Every ordinary \(\sigma\) has at least \(L\) neighbors outside \(N[v]\): if it lies within distance two this follows from its exclusion from \(B_v\), and at distance three it is automatic. Each of these neighbors independently has probability at least \(1/3\) of ordinary \(-\sigma\), allowing also the two-choice external exceptional vertices. An ordinary \(-\sigma\) has at least \(\delta-b_v-1\ge L\) neighbors outside \(B_v\cup\{v\}\), each independently ordinary \(\sigma\) with probability at least \(1/3\). Thus every marked-mode failure probability is at most \(q(L)\).

A failure bound at \(u\) is therefore
\[
 p_u=q(\delta)+\sum_{v\in S:u\in B(v,3)}\eta_v q(L).
\]
There is at most one summand. Events at distance greater than six read disjoint blocks, so dependency degree is at most \(\Delta^6\), and \(p_u\le 2q(L)\le1/(8\Delta^6)\). The same local lemma proof as in the companion note yields
\[
 \log\Pr(\text{good})\ge-4\sum_u p_u
 \ge-4nq(\delta)-4(1+\Delta^3)q(L)\sum_v\eta_v.
\]
Use \(\log(1+\eta_v)\ge(3/2)\log(5/3)\eta_v\ge(3/4)\eta_v\) by concavity for \(0\le\eta_v\le2/3\), and \(4(1+\Delta^3)q(L)\le1/4\). Multiplying by the size of the sample space proves the bound.