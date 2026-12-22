# P23. Agreement subtrees of random binary trees

[Overview](../../README.md) | [Ranking](../../RANKING.md) | [Projects](../../projects/README.md) | [Fields](../../README.md#results-by-field)

**Project rank 16** — 2 chapters.

The uniform and Yule–Harding models have computable agreement exponents up to logarithmic factors. The proofs use different splitting laws and do not compare the two exponents.

[Supporting notes, data and checks](../../integration/FILES.md#p23)

A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. [Status key](../../README.md#reading-the-tables)

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 2. Landmark results** (1) | | | |
| **122.** | [A computable growth exponent for agreement subtrees of independent uniform binary trees](../../results/analysis-probability-and-optimization/r212-uniform-binary-agreement-subtrees/PROOF.md) | R212 | 🖥️ | [✓](../../review/reports/r212.md#5-prior-work) |
| | **Tier 3. Distinguished results** (1) | | | |
| **604.** | [The computable growth exponent of Yule–Harding agreement subtrees](../../results/analysis-probability-and-optimization/r290-yule-harding-agreement-subtrees/PROOF.md) | R290 | 🖥️ | [✓](../../review/reports/r290.md#5-prior-work) |

---

<!-- original project guide -->

Two independent trees carry the same $n$ leaf labels. How many labels can we keep so that the induced trees agree, with **each retained label matched to itself**? The order of sibling branches does not matter. The two results below show that the size of this maximum agreement subtree has a computable growth exponent in two different sampling models.

| Result | Input law | Scope of the exponent |
| --- | --- | --- |
| [R212: Uniform binary trees](../../results/analysis-probability-and-optimization/r212-uniform-binary-agreement-subtrees/PROOF.md) · [Review](../../review/reports/r212.md) | Uniform over leaf-labelled binary trees, in the rooted and unrooted models | One exponent $\alpha_{\rm U}$ for both models, with $2/5<\beta\le\alpha_{\rm U}<1/2$, where $\beta$ is [Khezeli's lower exponent](https://arxiv.org/pdf/2208.05148#page=6). |
| [R290: Yule–Harding trees](../../results/analysis-probability-and-optimization/r290-yule-harding-agreement-subtrees/PROOF.md) · [Review](../../review/reports/r290.md) | At each step, a uniformly selected leaf splits; labels are assigned uniformly. | $0.477<\alpha_{\rm Y}<0.494$ for rooted agreement and also when forgetting the roots of these same inputs. |

In each case, the mean lies between $n^\alpha$ divided and multiplied by fixed powers of $\log n$. The same form of bound holds almost surely in the corresponding nested sampling construction. Neither result gives a constant-factor asymptotic. The intervals do not establish a comparison between the two exponents.

## Why the two models need separate proofs

Both arguments assign masses to clades and optimize a pairing before sampling the labels. Cutting a pairing where the product of the two masses first falls below $1/n$ links this optimization to the finite trees. A pairing selected after seeing the sample need not have independent descendants. The proofs control all candidate crossings before using the selected ones.

The Yule–Harding law admits independent uniform splits at ordinary binary vertices. A recursion over root choices yields the moment estimates and explicit numerical bounds. The uniform law instead needs a continuous hierarchy with infinitely many small splits. Its proof controls paired heavy spines and separately transfers the exponent between the two rooting conventions.

[Budzinski and Sénizergues](https://www.numdam.org/item/10.5802/jep.256.pdf#page=33) had already broken the square-root upper bound for uniform trees. Their §5.2 suggests a similar strict improvement for Yule–Harding. The two papers here address the existence and effective approximation of each growth exponent, with a separate proof of the strict Yule–Harding improvement.
