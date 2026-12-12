# Speyer positivity for laminar short-circuit blocks

**Theorem.** For a loopless matroid, if the closures of all circuits of size less than its rank form a laminar family, every Speyer coefficient is nonnegative.

More generally, our induction permits pairwise disjoint blocks of rank at most $`r-2`$, each with laminar restriction, such that every short circuit is inside one of the blocks. The stated hypothesis provides these blocks by taking the maximal short-circuit closures. We use closure of laminar matroids under minors and the characterization of their loopless restrictions by circuit closures from [Fife–Oxley](https://arxiv.org/abs/1606.08354).

## Induction and the tree of nodes

Induct on size. Normalize each block by replacing it with the maximal closures of its short circuits in the restriction, discarding points outside those closures. Each retained block and each Hamiltonian node (a closure of a short circuit in that block) is a flat of $`M`$: no outside point can be spanned by a prescribed block of rank at most $`r-2`$, since a basis and that point would give a crossing short circuit. All nodes are connected restrictions: the spanning circuit is connected and every nonloop in its closure can join it by a circuit in the restriction. Use this description after handling loops, coloops, series, parallel and components. If no blocks remain the matroid is paving, and the known split-matroid positivity applies ([Gao–Xie, arXiv:2609.35550, Theorem 1.1](https://arxiv.org/abs/2609.35550); for paving matroids also [Wang, arXiv:2609.30597](https://arxiv.org/abs/2609.30597)). In passing to a component, trim a block to the disjoint maximal closures of the circuits that are short relative to that component. Every such closure has rank at most the new ambient rank minus two; restriction preserves the local laminar structure and discarded points support no retained short circuit.

The hypotheses pass to rank-preserving deletion by restriction and minor closure, and likewise to connected components. In contraction of a nonloop point every new short circuit lifts to an old short circuit, with or without the mark. An unmarked block is unchanged as a restriction, since the mark is not spanned by it. The marked block becomes its laminar contraction. If an unmarked block has rank equal to the new ambient rank minus one, trim it to the disjoint maximal closures of its short circuits: these closures have rank at most the new ambient rank minus two and induce laminar restrictions. Thus no new crossing short circuit appears, and nonretained points support none of the new short circuits. Hence assume $`M`$ connected, simple and cosimple and that the induction hypothesis applies to both minors for any mark.

## The exceptional Hamiltonian nodes form one chain

Call a Hamiltonian node $`P`$ *exceptional* if a hyperplane $`H_P`$ of $`M`$ has nonempty complement $`A_P`$ contained in $`P`$, and $`r(P-A_P)=r(P)-1`$. Suppose two exceptional nodes $`P,Q`$ are disjoint. Choose their smallest common ancestor $`R`$, or $`E`$ if they have no Hamiltonian common ancestor. If $`R`$ is a node, let $`P',Q'`$ be its distinct maximal proper children containing $`P,Q`$; if $`R=E`$, let $`P',Q'`$ be the distinct maximal roots containing them. By submodularity, removing $`A_P`$ from a superset of $`P`$ drops its rank by at most one. It drops rank by at least one within that superset because $`H_P`$ is a flat missing $`A_P`$. Thus $`H_P\cap R,H_Q\cap R`$ are distinct hyperplanes of $`M|R`$, and the cuts remove one rank from $`P',Q'`$ respectively.

Write $`T=R-(P'\cup Q')`$. The intersection of the two hyperplanes has rank at most $`r(R)-2`$, and contains $`P'-A_P,Q'-A_Q,T`$. There are no circuits crossing these three sets inside the intersection: if $`R`$ is a node, such a circuit is short and its closure would have to be $`R`$, by laminarity and maximality of the children it crosses, impossible at rank at most $`r(R)-2`$. If $`R=E`$, such a circuit would be short and violate separation of the roots. Hence the union of bases in the three sets is independent, giving

```math
(r(P')-1)+(r(Q')-1)+r(T)\le r(R)-2.
```

Subadditivity then gives equality $`r(R)=r(P')+r(Q')+r(T)`$, contradicting connectedness of $`M|R`$. This proves the chain assertion. Choose $`e`$ in the smallest exceptional node, or in any node if none is exceptional. In particular $`e`$ lies in every exceptional node. Induction establishes positivity in $`N=M\setminus e`$ and $`K=M/e`$. If one minor disconnects the other has polynomial $`g_M`$, by [the marked equality](../proofs/quadratic.md#2-disconnected-minors-and-induction); hence assume both connected and apply the [signed mixed formula](mixed-terminals.md).

## At defect zero there are no adverse flags

Rank two is favorable; let $`q=r(N/F)\ge3`$ and call a component small if it has rank at most $`q-2`$. Each circuit of a small component lifts to a short circuit with the same outside projection, using a basis of $`F`$. Each small component lies in a single root, because its circuits lift within roots and its restriction is connected and coloopless.

**One large component.** The complement is a rank-one small component $`A`$. An adverse sign implies the mark stays in the large component, and $`H=E-A`$ is a hyperplane of $`M`$. Choose one lift for each pair of $`A`$ within its root, and choose a lift with maximal closure $`P`$. The closure $`P`$ contains all of $`A`$: for any point of $`A-P`$, its pair with a point of the maximizing pair would have lift closure strictly containing $`P`$. The maximizing circuit has length $`r(P)+1`$ and exactly two points outside $`F`$, so $`r(F\cap P)\ge r(P)-1`$. Since $`F\cap P\subseteq H\cap P`$ and $`H`$ misses $`A`$, equality holds and $`P`$ is exceptional. Choice of mark gives $`e\in P`$, and the adverse sign gives $`e\in H`$, so $`e`$ is spanned by $`F\cap P`$, contradicting defect zero.

**All components small.** Partition the old ground set by roots and the exterior. All circuits of $`N|F`$ are short and contained in individual parts since $`r_N(F)\le r-3`$. Every circuit of $`N/F`$ lifts into one part as well. If $`P`$ is a part, every circuit of the restriction of $`N/F`$ to $`P-F`$ is already dependent in $`(N|P)/(F\cap P)`$ by this lift, while the opposite rank comparison follows by contracting more elements. The two matroids therefore agree. Ranks of the parts add both in $`F`$ and in its quotient, so $`r(N)=\sum_P r_N(P)`$. A root has rank at most $`r-2`$, and there are at least two nonempty parts since the marked root retains a point after deletion. This contradicts connectedness of $`N`$.

## Defect one: a single hierarchical displacement

List the Hamiltonian nodes containing $`e`$ in increasing order $`P_1\subsetneq\cdots\subsetneq P_m`$. For any potentially negative defect-one terminal $`F`$, $`F+e`$ is an $`M`$-flat of rank at most $`r-2`$. It contains a short circuit through $`e`$, so contains a largest node $`P_j`$ of that chain. Define layers $`L_1=P_1-e`$, $`L_\ell=P_\ell-P_{\ell-1}`$ for $`2\le\ell\le m`$, and $`L_{m+1}=E-P_m`$, all on the old ground. Put $`S_j=P_j-e`$. Every circuit of $`M|(F+e)`$ is short and is contained in one part of the partition

```math
S_j+e,\quad L_{j+1},\quad \ldots,\quad L_{m+1}.
```

Indeed, if a circuit meets $`P_\ell`$ and leaves $`P_\ell`$ for any $`\ell\ge j`$, then it is in the marked root (otherwise it is a crossing short circuit) and its closure strictly contains $`P_\ell`$ by laminarity. This larger $`e`$-node would be contained in the flat $`F+e`$, contradiction. Therefore the lower restrictions $`N|F,K|F`$ share this direct-sum partition and the [aligned-interval lemma](aligned-intervals.md) implies every live lower braid block lies entirely within one part of it. The final block $`E(N)-F`$ lies entirely outside $`S_j`$ and below its points in every such inner cone.

Choose a single generic displacement $`v`$, with $`v_a\in (B^\ell,B^\ell+\varepsilon)`$ for $`a\in L_\ell`$, where $`B>|E|+3`$ and $`0<\varepsilon<1/2`$. At a putative transverse intersection write $`u=w+v`$, with $`u`$ on the inner cone and $`w`$ on the outer cone. From any $`s\in S_j`$ to any $`t`$ in the final block, one has

```math
w_s-w_t\ge v_t-v_s > B^{j+1}-B^j-\varepsilon.
```

Every other inner block has variation in $`v`$ at most $`B^j+\varepsilon`$ (inside $`S_j`$), or less than $`\varepsilon`$ (in one higher layer); in such a block this bounds the variation in $`w`$ because $`u`$ ties. In an outer block $`w`$ ties. The bipartite graph of the two block partitions must be connected at a transverse intersection. A simple path from an $`S_j`$-edge to the first final-block edge never uses the final inner vertex before reaching that edge, so its total variation is at most $`|E|(B^j+\varepsilon)`$, smaller than the displayed gap. Contradiction. This argument works for every $`j`$ with the same $`v`$; no per-terminal translation is made.

The outer Chern cycle is effective on the braid fan. With negative defect-one cones disjoint from all transverse intersections and no negative defect-zero cones, the mixed correction is nonnegative in every degree. This completes induction. The unrestricted conjecture remains open.
