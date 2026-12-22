# P18. Input-queued switches: scheduling and heavy traffic

[Overview](../../README.md) | [Ranking](../../RANKING.md) | [Projects](../../projects/README.md) | [Fields](../../README.md#results-by-field)

**Project rank 7** — 2 chapters.

The optimal policy bound lets size and load vary together. The stationary law instead fixes the switch size and the MaxWeight policy, and takes the load to one.

[Supporting notes, data and checks](../../integration/FILES.md#p18)

A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. [Status key](../../README.md#reading-the-tables)

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 2. Landmark results** (1) | | | |
| **130.** | [Optimal queue-size scaling for input-queued switches with arbitrary traffic](../../results/analysis-probability-and-optimization/r223-input-switch-optimal-scaling/PROOF.md) | R223 | ⬜ | [✓](../../review/reports/r223.md#5-prior-work) |
| | **Tier 4. Flagships** (1) | | | |
| **1222.** | [The stationary heavy-traffic law of a fully saturated input-queued switch](../../projects/input-queued-switches/stationary-heavy-traffic/PROOF.md) | P18b | ⬜ | [✓](../../review/reports/r230.md#5-prior-work) |

---

<!-- original project guide -->

An input-queued switch has one packet queue for each input–output pair.
In each slot the scheduler can serve at most one packet per input and
one per output, so its decision is a matching. Two different questions
arise: how small can the queues be under a well-chosen policy, and what
joint law do they have under a given policy as the switch saturates?

| Question | Contribution | What the result does not say |
| --- | --- | --- |
| How does the best achievable total queue length scale with switch size and load? | [R223: optimal queue-size scaling](../../results/analysis-probability-and-optimization/r223-input-switch-optimal-scaling/PROOF.md). For each admissible Bernoulli traffic matrix, a stationary policy gives exponent one in the switch size, up to logarithms, uniformly in the load. | It does not remove the logarithms for arbitrary traffic, or attain the same bound for MaxWeight. |
| At fixed switch size, what is the stationary joint heavy-traffic law under MaxWeight? | [Stationary heavy-traffic law](stationary-heavy-traffic/PROOF.md). The contribution is convergence to the previously proposed joint law in the symmetric case, via uniqueness for genuine stationary and boundary measures; unequal variances have a measure characterization. | It does not prove a uniform-in-size approximation, an unequal-variance product formula, or uniqueness for unconstrained analytic solutions. |

The theorems share matching constraints but have different quantifiers
and within-slot update conventions. R223 optimizes over policies and
allows switch size and load to vary together. The stationary-law result
keeps switch size fixed, uses pre-arrival backlog for the MaxWeight
decision, and allows the arriving packets to use that slot's service.
Neither theorem is used in the other proof.

[Maguluri–Srikant](https://arxiv.org/pdf/1503.05872#page=17) already
identified heavy-traffic mean scaling for MaxWeight in the iterated
limit. [Jhunjhunwala–Maguluri](https://arxiv.org/pdf/2206.06504v2#page=16)
proposed the equal-variance joint law; the new assertion here is its
unconditional convergence under the stated model, not the formula
itself.
