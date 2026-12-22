# P22. Route quality and total length in geometric networks

[Overview](../../README.md) | [Ranking](../../RANKING.md) | [Projects](../../projects/README.md) | [Fields](../../README.md#results-by-field)

**Project rank 24** — 3 chapters.

Two sharp length bounds control every pair of terminals, for arbitrary configurations and for grids. A third theorem determines the cost of small mean route excess at each distance in stationary Poisson networks.

[Supporting notes, data and checks](../../integration/FILES.md#p22)

A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. [Status key](../../README.md#reading-the-tables)

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 3. Distinguished results** (1) | | | |
| **744.** | [The stretch–length exponent for Steiner networks is 3/4](../../projects/geometric-network-efficiency/stretch-length/PROOF.md) | P22a | ⬜ | [✓](../../review/reports/r247.md#5-prior-work) |
| | **Tier 4. Flagships** (2) | | | |
| **1215.** | [The route-efficiency frontier and Poisson β-skeletons](../../projects/geometric-network-efficiency/route-efficiency/PROOF.md) | P22c | ⬜ | [✓](../../review/reports/r249.md#5-prior-work) |
| **1243.** | [Sharp weight of Euclidean grid spanners](../../projects/geometric-network-efficiency/grid-spanners/PROOF.md) | P22b | ⬜ | [✓](../../review/reports/r248.md#5-prior-work) |

---

<!-- original project guide -->

A network connects a set of terminals by Euclidean segments. How much total length is needed for travel to be nearly as short as a straight line? The first two chapters impose a stretch limit on **every** pair. The third averages relative excess at each distance before taking the worst distance.

- [Stretch versus length](stretch-length/PROOF.md) addresses the [Aldous–Lando](https://www.stat.berkeley.edu/~aldous/Research/OP/stretch.html) problem. In the large-system limit at unit terminal density the optimal planar cost per terminal is of order $\epsilon^{-3/4}$ for stretch $1+\epsilon$ as $\epsilon\downarrow0$, both for worst-case configurations allowing auxiliary junctions and in expectation for uniform random terminals. Random terminals admit this order even with no extra vertices. The finite theorem includes higher dimensions and the complete-graph scale.
- [Grid spanners](grid-spanners/PROOF.md), including the [square grid](grid-spanners/GRID.md), address [Tóth's question](https://arxiv.org/pdf/2206.14911#page=3). A regular lattice attains the same order in every fixed dimension with or without auxiliary vertices. The upper bound uses integer steps, not the arbitrary-terminal junction construction.
- [Route efficiency](route-efficiency/PROOF.md) addresses [Aldous–Shun](https://www.stat.berkeley.edu/~aldous/Papers/STS335.pdf#page=10) in the stationary planar Poisson model. At large length budget $L$ per unit area, the optimum distance-wise mean excess is of order $L^{-4/3}$. The frontier is continuous and strictly decreasing above the Steiner threshold. Poisson $\beta$-skeletons attain the order; a [strict factor gap](route-efficiency/GAP.md) compared with the Steiner optimum is proved only when their routes may switch edges at cities, not at other crossings.

Near-straight routes must spend substantial length nearly parallel to their chords. All three lower bounds control how often that length can be shared. The common planar power does not identify the optimal constants, or turn a mean guarantee into a bound on every pair.
