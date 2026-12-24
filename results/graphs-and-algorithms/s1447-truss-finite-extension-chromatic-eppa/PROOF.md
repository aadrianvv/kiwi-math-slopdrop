# Truss’s simultaneous finite extension problem for partial endomorphisms

Research proof, 19 December 2026.

[John Truss’s problem in §12, printed pp.135–136, *Homogeneous Structures – A List of Open Problems*](https://cdm.ucalgary.ca/article/download/71723/55020/218407#page=8) asks for one finite simple graph containing a given finite simple graph \(A\) as an induced subgraph, such that **every** partial endomorphism of \(A\) extends to an endomorphism of the same host. The maps preserve edges, but may send a nonedge to an edge or collapse its two vertices. The answer is affirmative.

In fact there is one such finite host \(B\) for which **every partial homomorphism from an induced subgraph of \(A\) into \(B\)** extends to an endomorphism of \(B\). For nonempty \(A\), the least possible clique number and the least possible chromatic number of a host for **the original question** both equal \(1+\Delta(A)\), where \(\Delta(A)\) denotes maximum degree. The same optima hold for the stronger property.

## 1. Color-coordinate construction

If \(A\) has no edges, take a finite independent host with enough vertices. All maps extend and the nonempty host has clique and chromatic numbers one. Otherwise put \(m=1+\Delta(A)\ge2\). Every proper partial coloring of \(A\) with the color set \([m]=\{1,\ldots,m\}\) extends to a proper coloring of \(A\), by greedily coloring the remaining vertices: at most \(m-1\) colors occur on the already colored neighbors of any new vertex.

Let \(I\) be the finite set of all proper \([m]\)-colorings of \(A\). Let \(B=K_m^I\) be the categorical graph power: its vertices are tuples \(z=(z_c)_{c\in I}\in[m]^I\), and two tuples are adjacent exactly when they differ in every coordinate. Define
\[
e(x)=(c(x))_{c\in I}.
\]
For distinct vertices, prescribing different colors to the two is always a proper partial coloring, so \(e\) is injective. For a nonadjacent pair, prescribing the same color is also proper, so some coordinate agrees and its images are nonadjacent. Adjacent pairs differ in every coordinate by definition of \(I\). Thus \(e\) is an induced embedding.

Given any partial homomorphism \(p:A[S]\to B\), for each \(c\in I\) the coordinate \(x\mapsto p(x)_c\) is a proper partial \([m]\)-coloring on \(S\). Extend it to some \(d_c\in I\). The coordinate selector
\[
T_p(z)_c=z_{d_c}\qquad(c\in I)
\]
is an endomorphism of \(B\): tuples that differ in all coordinates still differ in every selected coordinate, regardless of repetitions in the selection. For \(x\in S\), \(T_p(e(x))_c=d_c(x)=p(x)_c\) for every \(c\). Thus one common finite host works for all \(p\); the requested case takes \(p\) valued in \(e(A)\). If a strict supergraph is wanted, duplicate a coordinate, using a distinct index but the same coloring in \(e\); the proof for arbitrary target tuples continues to select among the original indices. Repeating this gives as many additional vertices as desired when \(m\ge2\).

## 2. Optimal clique and chromatic numbers for the original question

The constructed host has a clique of size \(m\), consisting of the constant tuples, and projecting to one coordinate gives a proper coloring with \(m\) colors. Conversely suppose \(B\) is any host satisfying just the original extension property. Fix a maximum-degree vertex \(x\) of \(A\), put \(d=\Delta(A)\), and let \(N=N_A(x)\). Choose an endomorphism \(T\) of \(B\) such that the largest clique in \(T(N)\) has size \(r\) as large as possible. (The identity is available, and \(r\le d\).) Pick distinct representatives \(y_1,\ldots,y_r\in N\) whose images form such a clique.

If \(r<d\), take \(y\in N\setminus\{y_1,\ldots,y_r\}\). The partial map fixing all \(y_i\) and sending \(y\) to \(x\) is a partial endomorphism **into \(A\)**: each edge between the fixed vertices is unchanged, and an edge \(yy_i\) is sent to the edge \(xy_i\). Take an endomorphism \(U\) of \(B\) extending that partial map. Then \((T\circ U)(N)\) contains the clique \(\{T(y_1),\ldots,T(y_r),T(x)\}\), of size \(r+1\), since \(T\) preserves all \(xy_i\) and there are no loops. This contradicts maximality. Hence \(r=d\), and adding \(T(x)\) to the clique gives a clique of size \(d+1\) in \(B\). For \(d=0\) the bound of one is automatic. This proves both optimal values for the original range restriction, and therefore also for the stronger host property.

## 3. Product mechanism and priority

The same coordinate argument works for an arbitrary finite relational structure \(A\) if no additional axioms are required of the finite host. Adjoin a fresh point \(*\) to a finite template \(D\) containing \(A\) as an induced substructure, and declare each positive-arity relation true on every tuple involving \(*\) (keep nullary predicates unchanged). Set \(I=\operatorname{Hom}(A,D)\), take the coordinatewise relational power \(D^I\), and use the evaluation embedding; the inclusion coordinate makes it induced and injective. For a partial homomorphism from \(A\) into the power, its coordinate maps into \(D\) extend across \(A\) by sending all unassigned points to \(*\), so coordinate selection gives the extension. This unrestricted relational variant need not respect additional axioms such as irreflexivity. The proper-coloring template in Section 1 is what preserves simplicity for Truss’s graphs.

The original §12 explicitly credits Lockett–Truss (2012) for finding a finite host for **one** partial endomorphism at a time. [Muntag’s 2012 thesis, Theorem 3.5, §3.2](https://www.academia.edu/75403091/Extending_partial_homomorphisms_of_relational_structures) gives a common host under its “allowed” restriction, which excludes collapsing vertices with distinct neighborhoods in the original graph. Neither restriction occurs here. The result is not Hrushovski’s EPPA: the extensions are endomorphisms, and may be noninjective. Focused searches did not locate an intervening unrestricted joint-extension proof.
