# Exact decompositions of complete multipartite graphs via fractional blow-up

We give an affirmative answer to [Edwards's BCC18.19 (July 2001), DM410, compiled p.56](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=56): for every graph \(H\) with at least one edge that is \(\lambda\)-partite, there is \(n\) such that the balanced complete \(\lambda\)-partite graph with parts of size \(n\) admits an edge-decomposition into copies of \(H\). The problem is about non-induced copies and does not prescribe one fixed assignment of \(H\)'s color classes to host parts in all copies. The same answer holds for every uniform multipartite hypergraph.

The main result is a constructive criterion for an arbitrary finite host, without minimum-degree or typicality hypotheses. In a balanced \(N\)-blow-up \(G[N]\) of a simple \(r\)-uniform hypergraph \(G\), each vertex is replaced by an independent \(N\)-set and each edge by the complete transversal \(r\)-partite \(r\)-graph on its fibers. Given a prescribed list of allowed nonempty subhypergraphs \(J\subseteq G\), a copy upstairs is *transversal over an allowed \(J\)* if its vertices lie one per fiber over \(V(J)\), and its edges are the corresponding copies of \(E(J)\).

**Theorem.** Let \(G\) be a finite simple \(r\)-uniform hypergraph, \(r\ge2\), with \(s>0\) edges. Let \(\mathcal J\) be a family of allowed subhypergraphs of \(G\), each with at least one edge. The following are equivalent:
1. There is a fractional decomposition of \(G\) by \(\mathcal J\): nonnegative weights \(w_J\) satisfy \(\sum_{J:e\in E(J)}w_J=1\) for every \(e\in E(G)\).
2. Some balanced blow-up \(G[N]\) admits an exact decomposition into copies transversal over the allowed \(J\)'s.

Given rational feasible weights and a common denominator \(D\ge2\), one can take
\[
t=\lceil\log_2(s+2)\rceil,\qquad N=D^{ts},
\]
with exactly \(w_JN^r\) of the copies projecting to each \(J\). If \(D=1\), take \(N=1\). Parameters are explicit, and the construction finds its finite linear charts by searching a finite set. No claim is made for all \(N\) meeting the elementary divisibility conditions.

## 1. A simultaneous chart for all base edges

Let \(F\) be a finite field of order \(q>s+1\). Put \(k=rs-1\) and let \(W=F^k\). For each base vertex \(v\) and base edge \(f\), choose a linear functional \(\ell_{v,f}\in W^*\), imposing the single packet constraint
\[
\sum_{v\in f}\ell_{v,f}=0 \qquad(f\in E(G)).
\tag{1}
\]
Choose the packets independently across \(f\). Within the \(f\)-packet use the uniform distribution on tuples satisfying (1) for the \(r\) entries in \(f\), and independently uniform entries for the vertices outside \(f\). In particular every proper subtuple of the \(r\) entries in \(f\) consists of independently uniform functionals: after prescribing fewer than \(r\), all prescriptions have the same number of completions to (1).

For each \(e\in E(G)\), consider the combined edge map
\[
U_e: W\longrightarrow (F^{E(G)})^e,\qquad
w\longmapsto \big((\ell_{v,f}(w))_{f\in E(G)}\big)_{v\in e}.
\]
The image lies in the codimension-one subspace with \(\sum_{v\in e}z_v(e)=0\). Delete from the coordinate rows of \(U_e\) one of the \(r\) rows indexed by \(f=e\). The remaining \(rs-1\) rows are jointly independently uniform: for \(f=e\) this follows by the deletion, and for any \(f\ne e\) the tested vertices in \(e\cap f\) form a proper subtuple of \(f\)'s constrained entries, since \(e,f\) are distinct simple edges of the same size. The others are unconstrained. Different \(f\)'s use independent packets. Thus the reduced map is a uniform square matrix. Its probability of singularity is at most
\(\sum_{j=0}^{k-1}q^{j-k}<1/(q-1)\), by revealing its rows successively. The union bound over \(s\) edges is less than one. So there is one choice such that simultaneously for all \(e\), \(U_e\) is a bijection onto its zero-sum subspace.

The same conclusion holds over a product \(Q=\prod_\nu F_\nu\) of finite fields each having order \(>s+1\), by taking a successful choice in each field and the direct product of the maps. Thus one has maps
\[
L_v:Q^{rs-1}\to Q^{E(G)},\qquad
w\mapsto(\ell_{v,f}(w))_{f\in E(G)}
\]
such that the joint map of the \(L_v\), \(v\in e\), parametrizes every tuple satisfying the zero-sum constraint once and only once.

## 2. Turning the fractional decomposition into an exact one

Feasible fractional weights may be chosen rational. For instance the feasible set is a bounded rational polytope, since every \(J\) has at least one edge, and any vertex is rational. Use \(D w_J\) copies of each base template \(J\) to obtain a list of occurrences covering each edge exactly \(D\) times. For \(D=1\) this is already an exact decomposition. Otherwise repeat this list \(D^{t-1}\) times; now every edge has exactly \(M=D^t\) occurrences. Set
\[
Q=\prod_{p\mid D}\mathbb F_{p^{t\,v_p(D)}},
\]
where \(p\) runs through the prime divisors of \(D\). Each factor has size at least \(2^t\ge s+2\), and \(|Q|=M\).

Use \(Q^{E(G)}\) as the fiber over each vertex, so \(N=M^s\). For each coarse edge \(e\), assign its \(M\) occurrences the \(M\) distinct elements \(a_{e,J}\in Q\), here indexing each repeated occurrence separately. An occurrence will use exactly the slice of the fine \(e\)-edges defined by
\[
\sum_{v\in e}z_v(e)=a_{e,J}.
\tag{2}
\]
Over the same \(e\) these slices partition all fine edges.

For one occurrence \(J\), choose constants \(b_v\in Q^{E(G)}\) for \(v\in V(J)\) such that \(\sum_{v\in e}b_v(e)=a_{e,J}\) for each \(e\in E(J)\). This is possible independently for each \(e\), since it has its own coordinate: store that value at one specified vertex of \(e\) and zero at the others. For every \(w\in Q^{rs-1}\), put the vertex \(v\) of \(J\) at the fine vertex \((v,L_v(w)+b_v)\), and keep the edges prescribed by \(J\). Distinct vertices use distinct fibers, so this is a simple copy, even if some vertices of \(J\) are isolated. For each edge \(e\) of \(J\), as \(w\) runs through its entire space its lifted edge runs bijectively through (2), by Section 1 and translation by \(b\). Thus these copies are pairwise edge-disjoint inside this occurrence and cover every allocated slice. Over different occurrences, edges are disjoint because their slices are disjoint on every shared coarse edge. Together they cover all of \(G[N]\).

Each \(J\) occurs \(M w_J\) times in the repeated list, and gives \(|Q|^{rs-1}\) copies per occurrence, yielding exactly \(w_JN^r\) copies of that projection. Conversely any transversal decomposition of a balanced \(N\)-blow-up gives weights by counting copies of each projection and dividing by \(N^r\): there are exactly \(N^r\) fine edges over each coarse edge, and each template using that edge contributes exactly one. For the unrestricted blow-up problem the converse need not hold, because a non-transversal copy can project with vertex identifications.

## 3. The complete multipartite consequence and antecedents

Let \(H\) be an \(r\)-uniform \(\lambda\)-partite hypergraph with at least one edge and with every edge using at most one vertex from each class. Let \(G\) be the complete \(\lambda\)-partite \(r\)-graph with each class of size \(n_0\) at least the largest part size of \(H\). The family of copies of \(H\) in \(G\) is nonempty. The coordinate permutations of the classes and the independent within-class permutations act transitively on the edges of \(G\). Consequently the number \(D\) of copies through an edge is a positive integer independent of the edge: apply an automorphism mapping any prescribed edge to any other. Give all copies weight \(1/D\). The theorem applies, and \(G[N]\) is the complete \(\lambda\)-partite \(r\)-graph with parts of size \(n_0N\). In particular \(r=2\) gives all nontrivial instances of BCC18.19. Edgeless \(H\) cannot decompose a host with edges, so that empty case is excluded, as is usual for edge-decomposition questions.

The original problem already records the positive cases \(\lambda=2,3\). The [primary tripartite paper of Edwards, Discrete Math. 272 (2003), 269–275](https://doi.org/10.1016/S0012-365X(03)00195-X) attributes the bipartite case to Häggkvist (Surveys in Combinatorics 1989). Wilson's complete-graph theorem is a different host statement. The direct finite-field lift here should also be distinguished from using modern existence theorems for dense quasirandom hosts: e.g. [Keevash, *The existence of designs II*, §§1, 3, 7](https://arxiv.org/abs/1802.05900) gives a broad labelled-complex decomposition theorem with regularity, extendability and lattice assumptions; its stated partite blow-up theorems 1.7 and 7.8 use a fixed template and prescribed matching of its parts to host parts. The criterion and explicit blow-up size here need none of those inputs and preserve a prescribed family of allowed base copies and a prescribed feasible rational frequency vector. No direct earlier all-\(\lambda\) statement or this lift was found in targeted searches; this does not claim that a suitable application of a more general designs theorem could not imply an existence assertion.
