# A minimal prime graph whose age is not minimal prime

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## Statement

Oudrar, Pouzet and Zaguia [OPZ, Definition 4.20 and Problem 4.21] ask whether the age of a minimal prime binary structure must be minimal prime. The cardinality condition in their definition concerns induced substructures **of the same cardinality**. No countability hypothesis is imposed there. This is also Problem 3 of the 2022 preprint.

**Theorem.** For every singular infinite cardinal $\kappa$ there is a minimal prime graph of size $\kappa$ whose age is not minimal prime. In particular the answer in the stated generality is no, already for graphs and with $\kappa=\aleph_\omega$.

A module of a graph is a set seen uniformly by each outside vertex. Primeness here means absence of a proper module of size at least two; all graphs tested for primeness have at least four vertices. A graph is minimal prime if it is prime and embeds as an induced subgraph in every prime induced subgraph of its own cardinality. Its age is its class of finite induced subgraphs up to isomorphism. A minimal prime hereditary class must contain infinitely many nonisomorphic primes but no proper hereditary subclass with that property.

## Construction and proof

Put $\lambda=\operatorname{cf}(\kappa)<\kappa$ and take an increasing cofinal family of infinite cardinals $\mu_i<\kappa$ indexed by $i<\lambda$. For the concrete case take $\mu_n=\aleph_n$, $n<\omega$.

Start with disjoint blocks $B_i$, without edges between blocks. Each is a thin spider: a clique $X_i$ of size $\mu_i$, an independent set $Y_i$ of the same size, and a perfect matching as the cross edges. Add one vertex $z$ adjacent to all the $Y_i$ and to none of the $X_i$. Denote this graph of cardinality $\kappa$ by $G$.

A thin spider with at least three matched pairs is prime. Indeed, two clique vertices in a module force their matched leaves by distinction, and two leaves force their matched clique vertices. A mixed pair in a module forces all clique vertices except possibly the support of its leaf. There are then at least two clique vertices in the module, so at least two leaves; using both leaves forces all clique vertices and hence all leaves.

Now $G$ is prime. A module confined to a block and containing at least two vertices must include the whole block, which is split by $z$. If a module meets two blocks, it contains both blocks: from any one included vertex of either block all its neighbours in that block are forced by comparison with an included vertex of the other block, and each block is connected. Thus $z$ is forced, then every leaf of every other block by comparison with an included clique vertex, and finally the remaining blocks. A module containing $z$ and a vertex of just one block already forces a leaf of a different block. This exhausts the possibilities.

Let $G[U]$ be prime of size $\kappa$. It meets more than one block and must contain $z$, since otherwise it is disconnected. For each $i$ there is at most one surviving clique vertex whose matched leaf is absent, and at most one surviving leaf whose matched clique vertex is absent: two of either kind would be twins. Hence the numbers of intact pairs in the blocks are unbounded in $\kappa$. Indeed, if they were bounded by an infinite $\nu<\kappa$, the total size would be at most $\max(\lambda,\nu)<\kappa$.

For each $i<\lambda$ choose a fresh target block having at least $\mu_i$ intact pairs. This recursion is possible because fewer than $\operatorname{cf}(\kappa)$ previously used blocks have pair counts bounded below $\kappa$, while the whole family is unbounded. Map $B_i$ onto the corresponding number of pairs there, and fix $z$. This gives an induced copy of $G$ in $G[U]$, proving minimal primeness.

Finally the age of a single block is a hereditary subclass of the age of $G$ and contains arbitrarily large prime finite thin spiders. It is proper: the endpoints of two matching edges from distinct blocks induce $2K_2$, which cannot occur inside one block since every edge meets its clique. Thus the age of $G$ is not minimal prime. $\square$

The argument uses singularity essentially at the step bounding the size of the union. It does not give a countable counterexample, or one at any regular cardinal.

## Reference

* [OPZ] D. Oudrar, M. Pouzet and I. Zaguia, [Minimal prime ages, words and permutation graphs](https://cdm.ucalgary.ca/article/download/78111/58836#page=18), *Contributions to Discrete Mathematics* **21**(1), 149–205, Definition 4.20 and Problem 4.21 on p. 166. See also [the 2022 preprint, Definition 4 and Problem 3](https://arxiv.org/pdf/2206.01557#page=14).
