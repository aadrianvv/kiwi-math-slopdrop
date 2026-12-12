# Positivity when the short-circuit intersection graph is a forest

**Theorem.** For a matroid $`M`$, form a graph whose vertices are its short circuits (circuits with size smaller than $`r(M)`$), and join two vertices when the circuits share an element. If this graph is a forest, then every coefficient of $`g_M`$ is nonnegative. There is no bound on rank, size, number of short circuits, or their lengths. Pairwise disjoint short circuits correspond to the edgeless case, and the theorem also allows the short circuits to overlap along arbitrary trees.

## 1. Heredity and choice of mark

Induct on the number of elements. Loops and coloops give zero. In a disconnected matroid the short-circuit intersection graph of each component is a subgraph of the original graph; use induction and multiply. A parallel deletion preserves both the polynomial and rank, so its graph is a subgraph. A series contraction preserves the polynomial and its short-circuit graph is isomorphic to a subgraph: for each new short circuit choose an old circuit that lifts it (equal to it or with the contracted point added). The lift is short, distinct new circuits have distinct lifts, and intersecting new circuits have intersecting lifts. Thus these reductions preserve the forest property. We may assume $`M`$ simple and cosimple. With no short circuits $`M`$ is paving; use the known positivity of paving matroids ([Wang, arXiv:2609.30597](https://arxiv.org/abs/2609.30597); also [Gao–Xie, arXiv:2609.35550, Theorem 1.1](https://arxiv.org/abs/2609.35550), split matroids).

Choose a leaf or isolated vertex $`C`$ of the forest, and mark $`e\in C`$ not in its sole possible neighbor $`D`$. Such a point exists since one circuit is not contained in another. The marked circuit $`C`$ is therefore the unique short circuit through $`e`$. Induction gives positivity for $`N=M\setminus e`$ and $`K=M/e`$ by the same graph-heredity arguments. If either minor disconnects, use the [marked connectivity equality](../proofs/quadratic.md#2-disconnected-minors-and-induction) of $`g_M`$ and the other minor given by the marked decomposition. Otherwise both minors are connected and the [signed mixed terminal identity](mixed-terminals.md) applies. It is enough to prove the mixed correction in all degrees is nonnegative (the linear degree is ordinary beta deletion–contraction).

## 2. Two consequences of having no short-circuit triangle

First, every restriction $`M|P`$ of rank at most $`r(M)-2`$ is a direct sum of disjoint circuits and a free part. All its circuits are globally short. If two intersect, eliminate a shared point; the resulting circuit, contained in the union minus that point, must meet the relative complement of each of the first two circuits, since otherwise it is a proper subset of one. This produces three pairwise intersecting short circuits, a graph triangle. Thus the original circuits inside $`P`$ are disjoint, giving the product description.

Second, in a disconnected terminal $`N/F`$ of rank $`q\ge3`$, a rank-one component of size at least three would also produce a graph triangle: for any three of its points, the three pairs are quotient circuits, and each lifts relative to a basis of $`F`$ to a short circuit of $`N`$ with that pair as its exact outside projection. These three lifts are distinct and pairwise intersect in the corresponding outside elements. Here and below a circuit of a component of rank at most $`q-2`$ always lifts to an old short circuit: it has size at most $`q-1`$, and adding a basis of $`F`$ gives a dependent set of size at most $`r-1`$; any circuit within it must use the whole quotient circuit outside $`F`$, since deleting any member of that circuit makes the union with the basis independent.

## 3. Negative terminals at the chosen mark have defect one

The only negative signed terminals of the mixed formula have disconnected $`N/F`$. At quotient rank two, defect zero is favorable. Let $`q\ge3`$ and suppose the defect is zero. If any component has rank $`q-1`$, the complement is rank one and by the preceding argument must be a parallel pair (coloop-freeness excludes a singleton). A negative sign would require the mark to stay in the large component, since joining both is favorable and staying in the pair creates a loop in $`K/F`$. Its complement would then be a hyperplane of $`M`$, making the pair a forbidden series pair.

Otherwise every component has rank at most $`q-2`$. Each outside element $`x`$ belongs to a circuit of its quotient component (contraction preserves coloop-freeness), which lifts to an old short circuit with $`x`$ in its outside projection. If $`x`$ also belongs to $`C-e`$, that lifted circuit must be $`D`$, the unique possible short neighbor of $`C`$, since $`e`$ is deleted and $`C`$ itself cannot occur. Thus if $`C-e`$ is not contained in $`F`$, $`D`$ exists and $`C-e\subseteq F\cup D`$. Also $`D-F`$ lies in a single quotient component of rank at most $`q-2`$, by the lift from one such $`x`$. It follows that

```math
r_M(F\cup D\cup\{e\})=r_N(F\cup D)\le r-2,
```

because $`C-e\subseteq F\cup D`$ spans $`e`$. This set contains the two intersecting circuits $`C,D`$, impossible by the first consequence in §2. Therefore $`C-e\subseteq F`$ after all, but that gives defect one, a contradiction. So every negatively weighted terminal has defect one, at any quotient rank.

## 4. The banded displacement eliminates those terminals

For a defect-one terminal $`F`$, the rank of $`F+e`$ is at most $`r-2`$, since any disconnected terminal has quotient rank at least two. The unique short circuit through the mark, $`C`$, lies in $`F+e`$, by forming a circuit with the mark and a basis of $`F`$. By §2 the restriction to $`F+e`$ is the product of disjoint circuit factors and a free factor. The corresponding restriction $`K|F`$ replaces $`C`$ by its circuit factor $`C-e`$, while $`N|F`$ replaces it by a free factor. The other circuit factors coincide.

The [aligned-interval lemma](aligned-intervals.md) applies to these common factors. Every live lower block lies wholly within or outside the fixed set $`S=C-\{e\}`$, and the final block is outside $`S`$, below it. The [single banded displacement](aligned-intervals.md#common-aligned-intervals-and-one-displacement-for-all-negative-flags) therefore excludes all negative inner flags simultaneously. The outer Chern cycle is effective on the braid fan by [Fink–Shaw–Speyer, Theorem 3.6](https://arxiv.org/html/2411.19521v2). Every contributing transverse intersection therefore has nonnegative weight, proving the mixed inequality and the theorem.
