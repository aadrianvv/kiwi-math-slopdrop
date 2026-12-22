# Away-first non-backtracking coalescence on a binary tree with finite occupation

Proposed proof, 19 December 2026 UTC. Not externally refereed.

This is a strengthening of [the line counterexample to Benjamini–Foxall–Gurel-Gurevich–Junge–Kesten Conjecture 10](benjamini-foxall-kesten-nonbacktracking-priority-counterexample.md), not a second conjecture answer. The [2015 author preprint, §3 and Conjecture 10, p.8](https://arxiv.org/pdf/1510.04721#page=8) and [Junge's 2016 dissertation, p.74](https://digital.lib.washington.edu/bitstreams/6de2e409-edff-4cd5-beb4-8484d16d51e4/download#page=74) specify the general initialization by a uniformly chosen incident forbidden edge and ask for recurrence under any priority. We use exactly that general independent uniform initialization, not the child-edge initialization introduced for the particular opposite-priority theorem in §3.1. The proof uses the source's rate-one directed edge clocks.

**Theorem.** There is a deterministic tree of minimum degree two, maximum degree three and uncountably many ends such that, with priority for particles moving away from a fixed root, each fixed site is eventually empty almost surely. For the root \(o\) one has, for constants \(C,c>0\),
\[
 P(\text{the root is occupied at some time }s\ge t)\le C e^{-c\sqrt t}.
\]
In particular its expected entire occupation time is finite. No translation-invariance or regular-degree-three claim is made.

## 1. Pipes and one-way barriers

Take a rooted binary tree and replace each edge from generation \(j-1\) to \(j\) by a path of \(L_j\) edges. Call the two branching endpoints of such a pipe \(x_0,\dots,x_{L_j}\), with \(x_0\) nearer the root, and its intermediate vertices degree two. Set
\[
 k_j=10(j+1),\qquad T_j=4(k_{j+1}+1),\qquad L_j=4T_j+k_j+1.
\]
At a nonroot vertex call a state outward if its forbidden neighbor is the parent. Once outward, a walk on a tree can only make further outward moves. Give any outward state priority over any other state; ties and root collisions keep the arriving particle. This is purely a function of the two collision states and the vertex. Particles may be identified with the labels of their starting sites: at collision exactly one label and its actual state survive, and a label that turns away can never again enter an ancestor.

Suppose a pipe has an initially outward particle at \(x_i\) for \(1\le i\le k_j\). Track the outward survivor through collisions along the pipe. A collision with an inward particle preserves it by priority; a collision with another outward particle preserves an outward state at the same vertex. The resulting position follows exactly the next arrow in the outward direction at each degree-two site, and lasts in the pipe until it jumps to \(x_{L_j}\). Call this the blocker. Its time until that last jump has the \(\Gamma(L_j-i,1)\) law, since its prescribed path uses distinct independent directed-edge clocks. The choice of \(i\) uses only initial forbidden neighbors, not clocks.

An inward label initially beyond that blocker in the same pipe cannot exit the pipe on its rootward side. It would have to overtake the blocker in opposite direction, which is impossible without a collision; if the blocker instead reaches the far endpoint first, it would also have had to pass the inward label while the latter remains in the pipe. The same argument applies to any inward label entering \(x_{L_j-1}\) from the outer endpoint while the blocker remains in the pipe. Equality of positions results in its immediate killing. An inward label that turns away cannot be a root visitor. These arguments use actual nearest-neighbor asynchronous paths, not comparisons of expected fluxes.

## 2. Simultaneous protection of deep levels

Let \(G_j\) be the following event for all \(2^j\) generation-\(j\) pipes at once.

1. At least one of the first \(k_j\) interior vertices of each pipe has an initially outward state, and the blocker chosen as the first such vertex stays in the pipe past time \(T_j\).
2. For each of its two child pipes, from every one of its first \(k_{j+1}\) interior vertices, the hypothetical path following only the next root-directed arrows, starting at time zero, reaches the parent pipe's outermost interior vertex \(x_{L_j-1}\) before \(T_j\). Impose this also for the path from the branching vertex \(x_{L_j}\).

The first condition fails on any particular pipe with probability at most \(2^{-k_j}+\exp(T_j)2^{-4T_j}\). The initial states are independent fair directions at the degree-two vertices, and the blocker has at least \(4T_j\) independent exponential holding times until leaving, for which the displayed bound is a Chernoff estimate. For any hypothetical path in the second condition the time is a sum of at most \(k_{j+1}+1\) independent rate-one exponentials, as its prescribed route has distinct directed edges; by the exponential moment at \(1/2\), the failure probability is at most \(\exp(-(2-\log 2)(k_{j+1}+1))\). These are bounds on graphical paths defined without regard to collision survivors, so do not impose an unwarranted conditional law. For any actual label that reaches the specified arrival vertex while still inward, its history must use exactly this sequence of first arrows: otherwise it was killed or first took an outward step, neither compatible with that arrival. Summing over the \(2^j(2k_{j+1}+1)\) tests yields
\[
 P(G_j^c)\le C e^{-cj}.
 \tag{1}
\]
No independence among the tests is needed.

On \(G_j\cap G_{j+1}\), consider an initial label at an interior vertex of a generation-\((j+1)\) pipe that might reach the root. If it starts beyond its own pipe's blocker, the path comparison of §1 already excludes it. Otherwise its starting index is at most \(k_{j+1}\), so if it survives moving inward as far as the parent pipe, \(G_j\) ensures it enters the parent pipe before \(T_j\). The blocker on that pipe is still present, now excluding it from crossing the parent pipe rootwards. A label born at the outer branching endpoint of a generation-\(j\) pipe is blocked by that pipe for the same reason, using the single-arrow test in \(G_j\). Thus whenever all \(G_j\) for \(j\ge J\) hold, all sufficiently remote labels are prevented from reaching the finite region at or above the generation-\((J-1)\) branching level. By (1) and Borel–Cantelli, for each fixed site only finitely many starting labels can reach it. Each label visits it at most once, because a non-backtracking path on a tree has no repeated vertex. The degree lower bound gives at least one allowed arrow with finite waiting time whenever a site is occupied; after the last arrival it therefore becomes empty almost surely.

## 3. Root tail

For a fixed \(J\), the event \(\bigcap_{j\ge J}G_j\) fails with probability \(O(e^{-cJ})\). On that event any possible root visitor was born in the finite set of vertices through generation \(J\), of size \(O((1+J)2^J)\) and within distance \(C_0(1+J)^2\) of the root. If such a label ever enters the root, it has followed exactly its hypothetical all-inward arrow path to the root, whose duration has the gamma law with its deterministic starting distance as shape. (The label born at the root needs no such path.) For each such path,
\[
 P(\text{duration}>t/2)\le e^{-t/4}\,2^{C_0(1+J)^2}.
\]
Take \(J=\lfloor c_0\sqrt t\rfloor\) with \(c_0>0\) small. The union of these late-arrival events has exponentially small probability in \(t\), and the remote bad-level probability is \(O(e^{-c'\sqrt t})\). If there are no arrivals after \(t/2\) and each of the root's two outgoing edges rings by \(t\) after \(t/2\), any remaining resident leaves before \(t\). The latter condition fails with probability at most \(2e^{-t/2}\). These union bounds establish the stated tail.
