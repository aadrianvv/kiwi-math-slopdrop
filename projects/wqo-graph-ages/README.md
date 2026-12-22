# P21. Well-quasi-ordered graph ages

[Overview](../../README.md) | [Ranking](../../RANKING.md) | [Projects](../../projects/README.md) | [Fields](../../README.md#results-by-field)

**Project rank 27** — 3 chapters.

One well-quasi-ordered graph age can have a superexponential profile and nearly linear clique-width. Another contains Rado’s order and fails better-quasi-ordering. Independent finite-type orders always work, but the high-growth example prevents a coherent WQO order.

[Supporting notes, data and checks](../../integration/FILES.md#p21)

A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. [Status key](../../README.md#reading-the-tables)

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 3. Distinguished results** (3) | | | |
| **646.** | [Well-quasi-ordered graph ages with superexponential profiles and nearly linear clique-width](../../projects/wqo-graph-ages/profiles/PROOF.md) | P21a | ⬜ | [✓](../../review/reports/r245.md#5-prior-work) |
| **649.** | [Pouzet’s independent WQO orders exist, coherent WQO orders can fail](../../results/posets-and-topology/s0306-pouzet-independent-coherent-wqo-orders/PROOF.md) | P21c | ⬜ | [✓](../../review/reports/s0306.md#5-prior-work) |
| **764.** | [A well-quasi-ordered graph age containing Rado’s order](../../projects/wqo-graph-ages/rado/PROOF.md) | P21b | ⬜ | [✓](../../review/reports/r246.md#5-prior-work) |

---

<!-- original project guide -->

The age of a countable graph consists of its finite induced subgraphs, up to isomorphism. It is well-quasi-ordered if every infinite sequence of these graphs contains an earlier member that embeds as an induced subgraph of a later one. How much does that restrict the class?

[Pouzet and Zaguia](https://arxiv.org/pdf/2112.02633v2#page=2) ask two different questions. Each chapter gives a counterexample using only one adjacency relation.

- **[Growth and clique-width](profiles/PROOF.md), Problem 5.** An age can have more than exponentially many unlabelled graphs. For any proposed common sublinear bound on clique-width there is such an age exceeding that bound by an unbounded factor. The maximum width in each constructed age is still sublinear.
- **[Rado’s order](rado/PROOF.md), Problem 2.** Another age is well-quasi-ordered but not better-quasi-ordered. It contains a copy of Rado’s order and infinitely many pairwise incomparable subages, not an antichain of finite members.

Both constructions start with a path and add cliques at periodically selected positions. This adapts the [power graphs of Lozin, Razgon and Zamaraev](https://doi.org/10.1016/j.jctb.2017.09.012). The first allows many letters at each level to encode matchings. The second uses two letters per level to force incompatible embeddings. The letters and the path order are not part of the graph signature. Neither proof depends on the other.

- **[Independent and coherent orders](../../results/posets-and-topology/s0306-pouzet-independent-coherent-wqo-orders/PROOF.md), Pouzet ALGOS 2020, slides 28–29.** Independent finite-type order choices always preserve ordinary WQO, while no coherent order works on the P21a high-growth example, by [S0177](../../results/graphs-and-algorithms/s0177-wqo-ordered-dense-oriented-twin-width/PROOF.md). The positive finite-fibre selection theorem is independent; the negative application does not double-count the earlier profile theorem.
