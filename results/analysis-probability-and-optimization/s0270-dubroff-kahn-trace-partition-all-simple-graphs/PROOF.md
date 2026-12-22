# Nearly all vertices of every simple graph admit a diffuse-trace partition

This gives a positive answer to [Dubroff–Kahn, Question 1.5 and Corollary 1.4](https://arxiv.org/pdf/2109.01237v2#page=2) (2021 preprint; [Ann. Probab. 53 (2025), 1–22](https://doi.org/10.1214/24-AOP1699)). Their theorem that linear cover time is exponentially unlikely is already known; their separate question was whether the trace-partition route to it works on every simple graph. The present conclusion is stronger than the required fixed positive fractions; it does not determine the sharp cover-tail exponent in their Question 1.8.

**Theorem.** For any \(0<\delta<1\) and \(0<\varepsilon<1/4\) there is \(\vartheta>0\), independent of the graph and its size, with the following property. For every finite connected simple graph on \(n\) vertices there is a partition \(V=V_0\sqcup V_1\sqcup\cdots\sqcup V_k\) such that
\[
 |V_0|<\varepsilon n,\qquad |V_i|>\vartheta n,\qquad
 |U_i|>(1-\varepsilon)|V_i|,\quad U_i\subseteq V_i,
\]
and, writing \(\phi_W(v,w)=\Pr_v(X_{T_W^+}=w)\) for the trace of ordinary simple random walk on \(W\),
\[
                \phi_{V_i}(v,w)<\delta
   \quad\text{for all }w\in U_i,\ v\in V_i\setminus\{w\}.
\tag{1}
\]
In particular choose any one \(\varepsilon<1/4\) and use the threshold \(\delta(C/\gamma^2,\gamma)\) from their Theorem 1.2 for their fixed \(\gamma=1/10\). The retained mass and the target fractions then more than meet Corollary 1.4. The published Corollary 1.4 already allows separate mass and target fractions; the new strength is taking both arbitrarily close to one on all simple graphs.

## 1. Refinement when the stationary weights have bounded ratio

The trace of a finite irreducible reversible chain on \(W\) has the original stationary weights restricted to \(W\) (normalization is immaterial); this follows by reversing each positive first-return path. Tracing again on \(W'\subseteq W\) gives the original trace on \(W'\) by successively observing visits, including consecutive visits to the same state.

Consider a set \(L\) on which the ratio of the largest to smallest original stationary weight is at most \(K\). For any current block \(W\subseteq L\), mark \(w\in W\) bad if some \(v\ne w\) in \(W\) has \(\phi_W(v,w)\ge\delta\). Color the undirected graph on \(W\) in which \(v,w\) are adjacent if either directed entry is at least \(\delta\). Every induced subgraph has at most \(|S|/\delta\) edges on its vertex set \(S\): count an edge by one directed entry \(\ge\delta\), and each original row has sum one. Thus \(\lfloor2/\delta\rfloor+1=:D\) colors suffice by the minimum-degree deletion argument. Refine \(W\) into the nonempty color classes.

If a bad \(w\) remains in the child block \(W'\), its witness \(v\) has gone to another child. Under the trace on \(W\), the two-step event \(w\to v\to w\) is a new way to return in one step of the trace on \(W'\), disjoint from the old one-step return event. Detailed balance gives the deterministic gain
\[
 \phi_{W'}(w,w)-\phi_W(w,w)
   \ \ge\ \phi_W(w,v)\phi_W(v,w)
   \ \ge\ \delta^2/K .
\tag{2}
\]
Diagonals never decrease under refinement, also at good vertices. Starting with \(L\), after \(M\) refinements, any fixed vertex has been bad at at most \(K/\delta^2\) of the \(M\) pre-refinement stages. Hence one of these stages has at most \(K|L|/(M\delta^2)\) bad vertices in total and at most \(D^M\) blocks. For
\[
                         M=\left\lceil\frac{16K}{\delta^2\varepsilon^2}\right\rceil
\]
this is at most \(\varepsilon^2|L|/16\) bad vertices. Discarding blocks in which the bad fraction is at least \(\varepsilon\) loses at most \(\varepsilon|L|/16\) vertices. Every remaining block already satisfies (1) with its actual set of good vertices; there is no further trace onto the good vertices alone. If \(L\) is empty this construction is unnecessary.

## 2. A degree gap deals with all other vertices of a simple graph

Assume \(n\ge2\). Choose integers \(R,J\ge64/(\delta\varepsilon^2)\) and \(d_0\ge4/\delta\). Set \(d_j=d_0R^j\) for \(0\le j\le J\). Some \(j\in\{1,\ldots,J\}\) has at most \(n/J\) vertices of degrees in \([d_{j-1},d_j)\). Put \(H=\{v:d(v)\ge d_j\}\), \(L=V\setminus H\), and use \(K=d_J\) in §1 (degrees in \(L\) are positive and less than \(d_J\)). The number of crossing edges is small on the scale \(d_jn\):
\[
     \sum_{w\in H}d_L(w)=|E(H,L)|
       \le \sum_{a\in L}d(a)
       \le (d_{j-1}+d_j/J)n
       \le \frac{\delta\varepsilon^2}{32}\, d_j n.
\tag{3}
\]

If \(H\ne\varnothing\), for \(v,w\in H\) write
\[
 d(v)\phi_H(v,w)=1_{\{v\sim w\}}+E_H(v,w).
\]
Here \(E_H(v,w)\) is the weight of all excursions from \(v\) into \(L\) and back to \(H\) at \(w\), with the initial transition multiplied by \(d(v)\). Reversing each entrance-to-entrance path makes \(E_H\) symmetric, including the diagonal as a possible excursion outcome. Its row sum at \(v\) is \(d_L(v)\) by finite irreducibility (each neighbor in \(L\) eventually hits \(H\)), so its column sum at \(w\) is also \(d_L(w)\). Simplicity gives the direct edge term at most one. For every distinct \(v,w\in H\),
\[
  \phi_H(v,w)\le \frac{1+d_L(w)}{d_j}.
\tag{4}
\]
Thus all but at most \(\varepsilon^2 n/16\) vertices \(w\) of \(H\) have incoming off-diagonal entries strictly below \(\delta\), since \(d_L(w)\le\delta d_j/2\) suffices and (3) bounds the number that fail this test.

If \(|H|\le\varepsilon n/4\), discard it into \(V_0\); otherwise keep \(H\) as one block, with good fraction at least \(1-\varepsilon/4>1-\varepsilon\). From \(L\) keep the blocks found in §1 except those of size at most \(\vartheta n\), with \(\vartheta=\varepsilon/(8D^M)\). Dropping these small blocks loses at most \(\varepsilon n/8\) vertices, in addition to the \(\varepsilon n/16\) lost from \(L\) earlier. Total discarded mass is less than \(\varepsilon n\). If retained, \(H\) is larger than \(\vartheta n\) as well. A singleton graph satisfies the claim vacuously. This proves the theorem; the constants are effective but are not optimized.

The restriction to simple graphs, or a separately controlled weight profile, is substantive. On the weighted path \(1,\ldots,n\) whose edge conductances increase geometrically to the right, let its interior right-step probability be \(p>1/2\). For any subset \(W\) and any \(w\in W\) other than its least element, let \(v\) be its predecessor in \(W\). Starting at \(v\), first step right, then hit \(w\) before returning to \(v\); the gambler's ruin formula gives \(\phi_W(v,w)\ge p(1-(1-p)/p)=2p-1\), with the same bound at the reflecting left end. Thus if \(\delta<2p-1\), any block has at most one good target. This does not contradict the bounded-ratio argument: here the original stationary ratios are unbounded with \(n\).