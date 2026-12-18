# Linear stability of finite-group symmetries of regular graphs

## 1. Statement and exact older question

Fix a finite group \(A=\langle S\mid R\rangle\) and an integer \(d\ge0\). Let \(G=(V,E)\) be a finite simple \(d\)-regular graph, and let \((\sigma_s)_{s\in S}\) be permutations of \(V\). Define the **unnormalized** defect
\[
D=\sum_{w\in R}|\{v:w(\sigma)v\ne v\}|+
  \sum_{s\in S}|\{\{x,y\}\in E:\{\sigma_s x,\sigma_s y\}\notin E\}|.
\tag{1}
\]
There exist a simple \(d\)-regular graph \(G_*=(V,E_*)\) on the same vertex set and an action \(\rho:A\curvearrowright G_*\) by graph automorphisms such that
\[
|E\mathbin\triangle E_*|+\sum_{s\in S}|\{v:\rho(s)v\ne \sigma_s v\}|
\le C_{A,S,R,d}D.
\tag{2}
\]
No vertex is added or removed. The graph need not remain connected.

Taking \(A=\mathbb Z/n\mathbb Z\) answers [Lazarovich–Levit, *Virtually free groups are stable in permutations*, Question 8.5](https://ems.press/content/serial-article-files/30267?nt=1#page=18) (2021 preprint, 2023 journal): their Corollary 8.4 gives this conclusion for labelled Schreier graphs, and asks whether it holds for general regular graphs. A weak almost automorphism as in their §8 bounds the second defect in (1) by its number of failed edge-incidence tests; we need only the vertex permutation. Our repaired automorphism satisfies \(\alpha_*^n=1\), consistent with their Definition 8.2 and their proof via actions of \(\mathbb Z/n\mathbb Z\). If the words “of order \(n\)” are read as demanding exact order \(n>1\) rather than order dividing \(n\), the literal assertion is false even at zero defect from the identity automorphism. The new argument works for every fixed finite group and is not an assertion for unrestricted-order approximate automorphisms. Focused searches found no previous unlabelled regular-graph repair theorem of this scope.

We import only [Becker–Mosheiff, Proposition A.4 and its proof](https://arxiv.org/pdf/1811.00578#page=48) for linear same-size permutation repair of finite groups, without graph constraints. The regular-graph completion is below.

## 2. First obtain an invariant subgraph

For \(D=0\) the original data are exact and can be left unchanged. For \(d=0\) use finite-group permutation repair, so assume \(d\ge1\) and \(D\ge1\). Repair the generators to a genuine \(A\)-action \(\rho_0\) on \(V\) with \(O_A(D)\) total vertex edits, where constants can also depend on the fixed presentation. A generator change on \(b\) vertices can increase its number of failed forward edge tests by at most \(db\), by counting originally adjacent edges incident to changed vertices.

The action \(\rho_0\) permutes all unordered pairs of distinct vertices. Delete all original edges in incomplete pair-orbits, retaining an invariant simple graph \(H\subseteq G\) of maximum degree at most \(d\). Each incomplete orbit meeting \(E\) contains a forward edge failure for some generator: a word of positive generators can take an edge in the orbit to a nonedge, since \(A\) is finite and positive generators generate it. Orbits are disjoint and each contains at most \(|A|\) pairs, so \(O_{A,d}(D)\) edges are deleted. Subsequent operations before the final completion modify only \(O_{A,d}(1)\) more edges or generator images, absorbable because \(D\ge1\).

## 3. Orbit types and deficit parity

For the current exact action, a **vertex orbit** is a transitive \(A\)-set. Its *type* is its \(A\)-set isomorphism class. Let \(q\) be the number of all possible types for \(A\), finite; let \(N_\tau\) count vertex orbits of type \(\tau\), and \(\ell_\tau\) be their common size. The fixed type is denoted \(\mathbf 1\). An **edge bundle** is an \(A\)-orbit of retained unordered edges. Each touches one or two vertex orbits. If it joins distinct orbits of sizes \(\ell,k\) and has \(b\) edges, it contributes \(b/\ell\) and \(b/k\) to the degree of each vertex in its respective orbit. If it is internal to a size-\(\ell\) orbit, it contributes \(2b/\ell\). All are integers by transitivity.

At each vertex orbit \(O\) the per-vertex deficit \(s(O)=d-\deg_H(v)\) is constant. Set \(s_\tau=\sum_{O\ {\rm of\ type}\ \tau}s(O)\). Think of \(s_\tau\) as a number of unit ports, each to be paired with a port from a different orbit of the same type. We first make all the \(s_\tau\) even.

The parity contribution of an edge bundle is its vector of contributions to per-orbit degrees summed by type, modulo 2. Each vector has zero, one or two nonzero entries. Call a bundle with one nonzero entry an *anchor* at that type. Join two types by a link when a bundle has those two nonzero entries. Two facts follow immediately from the preceding formulas:

- The two types of a link have the same \(2\)-adic valuation of orbit size, because \(b/\ell\) and \(b/k\) are both odd.
- An anchor cannot occur at a type of odd orbit size. For an internal bundle at an odd-size orbit, \(2b/\ell\) is even. For a bundle between different orbits, an odd contribution at an odd-size orbit implies \(b\) is odd, hence the other orbit size and contribution are odd too. If the two types happen to be equal, the two contributions cancel modulo 2.

We may freely **retype** an entire vertex orbit into singleton fixed vertices at bounded cost: delete all incident retained edges, at most \(d|A|\), and make the group action trivial there. Its complement is still an \(A\)-set with an invariant induced graph, and the new singletons are isolated in \(H\).

Use a large constant \(M=M_{A,d}\), specified by the bounds below, with \(M>2q+2\). If \(|V|\) is bounded in terms of \(M,A,d\), keep \(G\) and use the trivial action, costing only \(O_{A,d}(1)\) here. Otherwise retype enough nonfixed orbits to have at least \(M+1\) fixed vertices, and retype all orbits in any remaining type with fewer than \(M+1\) orbits. This takes only a bounded number of retypings: gathering \(M+1\) fixed vertices uses at most \(M+1\) orbits, each of size at most \(|A|\); eliminating a small type uses at most \(M\) orbits, with at most \(q\) types. All present types now have at least \(M+1\) orbits.

In each component of the type-link graph reserve representative bundles for a spanning tree, and if the component has any anchor reserve one. These use at most \(q\) bundles and touch at most \(2q\) vertex orbits. In each unanchored component not containing \(\mathbf 1\) with odd \(d\sum_\tau N_\tau\), retype one nonreserved orbit from that component to fixed vertices. The count condition and \(M>2q+2\) guarantee a choice. This removes no reserved bundles, creates no new links or anchors, leaves all components and their anchored/unanchored statuses unchanged, and adjusts \(d\sum N_\tau\) to even in each treated component. It decreases the number of orbits in any one retained type by at most one. The component containing \(\mathbf 1\) is unanchored and consists of odd-size types. All other odd-size components are also unanchored, now with even \(d\sum N_\tau\). Since \(d|V|=2|E|\) is even and the even-size orbits do not contribute to the parity of \(d|V|\), the fixed component has even \(d\sum N_\tau\) as well.

The sum of deficit parities over any unanchored component is precisely \(d\sum N_\tau\bmod2\): two-entry vectors cancel within a component and there are no one-entry vectors there. In each anchored component with odd sum of deficit parities delete its reserved anchor, toggling just one bit. Now every component has even total parity. Delete a subset of its reserved spanning-tree bundles to make all parities zero: process leaves up toward the root, deleting the parent bundle if a leaf has current odd parity, which toggles the leaf and parent. At the root the parity is then even. All operations keep the graph invariant and do not increase degrees. At this point \(s_\tau\) is even for all types and \(N_\tau\ge M\) for every present type.

## 4. Bounded reserve boosts and simple port matching

Choose a large even \(J=J_d\), with
\[
J\ge 2d(d+1)+2,\qquad J/2>d(4d+2).
\tag{3}
\]
We can arrange for every positive \(s_\tau\) to be at least \(J\) while keeping all parities even. If \(0<s_\tau<J\), at most \(J\) orbits of that type are isolated (each isolated orbit contributes \(d\ge1\) ports). Therefore there are at least \((M-J)/2\) distinct retained bundles incident to the type. A vertex orbit is incident to at most \(d\) bundles, since each contributes at least one per-vertex degree. Each bundle has one or two incident orbits, and hence meets at most \(2(d-1)\) others in an orbit.

For this step use the **integer**, not just parity, vectors of degree contributions by type. Each entry is at most \(2d\), so there are at most \((2d+1)^q\) possible vectors. By taking \(M\) large in terms of \(J,d,q\), we can choose \(J\) bundles incident to \(\tau\) with the same integer vector and no shared vertex orbit: pigeonhole by vector and greedily avoid at most \(2(d-1)\) conflicts per choice. Delete these \(J\) bundles. This adds at least \(J\) ports to \(s_\tau\), and adds an even number to each \(s_{\tau'}\) because \(J\) is even and the vectors coincide. Repeat while there is any \(0<s_\tau<J\), including a class previously at zero that now acquired ports. Each step makes one more type permanently at least \(J\), since all deficits only increase, so there are at most \(q\) steps. The cost is bounded in \(A,d\), as each bundle has size at most \(|A|\).

For each type with \(s_\tau\ge J\), make a graph on its \(s_\tau\) unit ports, placing an allowed edge between two ports if their underlying vertex orbits are distinct and not joined by any retained \(H\)-edge. Each orbit has at most \(d\) ports and at most \(d\) neighboring vertex orbits, so each port has at most \(d(d+1)\) forbidden partners including itself. By (3) the allowed graph has minimum degree at least \(s_\tau/2\), hence a perfect matching. For completeness, a maximum matching with unmatched ports \(a,b\) would have all their neighbors covered. Unless one matched edge can be replaced by two edges from \(a,b\) to opposite ends, their neighbor counts sum to at most two per matched edge, hence at most \(s_\tau-2\), contradicting the minimum degree.

We may fix the matching so it uses any unordered pair of underlying vertex orbits at most once. If two ports of orbits \(P,Q\) are paired and the pair of orbit names occurs more than once, pick one such matched port edge. There exists another matched edge between orbits \(U,W\) both outside \(\{P,Q\}\) and outside all neighbors of \(P,Q\) either in \(H\) or in the current matched orbit pairs: this forbids at most \(4d+2\) orbits, touching at most \(d(4d+2)<s_\tau/2\) matched edges. Switch the two matched edges to \(P,U\) and \(Q,W\), using the same four individual ports. The new pairs were absent both in \(H\) and in the current matching; no duplicate is created, and the total number of excess multiplicities decreases. Iterating ends.

For each resulting pair of distinct vertex orbits of the same type, add the edges of an \(A\)-equivariant bijection between them. Such a bijection exists by equality of types. This gives one extra edge per vertex in each orbit, closes all ports, introduces no loops or multiple edges (there was no prior adjacency and each orbit pair is used at most once), and is invariant under the exact action. Thus the completed graph is simple \(d\)-regular on exactly \(V\).

Before this final completion, the number of missing edges compared with a regular graph on \(V\) is \(d|V|/2-|E(H)|\), at most the initial \(O_{A,d}(D)\) deletions plus a bounded number of subsequent deletions. The completion adds exactly this many edges. All interim action edits and edge deletions together with the final additions satisfy (2).