# P24. Named points and countable completions

[Overview](../../README.md) | [Ranking](../../RANKING.md) | [Projects](../../projects/README.md) | [Fields](../../README.md#results-by-field)

**Project rank 18** — 2 chapters.

A test with two named elements yields arbitrary WQO labels in finite binary signatures. A separate argument transfers the guarded decomposition to countable structures with BQO labels.

A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. [Status key](../../README.md#reading-the-tables)

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 4. Flagships** (2) | | | |
| **159.** | [Better-quasi-ordering of countable completions](../../projects/named-points-countable-completions/pouzet-countable-completion/PROOF.md) | P24b | ⬜ | [✓](../../review/reports/r284.md#5-prior-work) |
| **170.** | [Two named elements suffice for finite binary signatures](../../projects/named-points-countable-completions/pouzet-two-named-vertices/BINARY.md) | P24a | ⬜ | [✓](../../review/reports/r295.md#5-prior-work) |

---

<!-- original project guide -->

How much can be deduced by marking just two vertices before comparing finite structures? Fix a finite relational signature of arity at most two. A comparison is an isomorphism onto an induced substructure. The two points are ordered names, **not** two arbitrary colour classes. The input class is hereditary: taking an induced substructure stays within the class.

| Question | Conclusion |
| --- | --- |
| [Finite structures: Problem 3](pouzet-two-named-vertices/BINARY.md) | If the class is well-quasi-ordered (WQO) with two named elements, it remains WQO under all labellings by any WQO. |
| [Countable structures: Problem 4](pouzet-countable-completion/PROOF.md) | Under the same finite assumption, the countable structures all of whose finite restrictions belong to the class are better-quasi-ordered (BQO) with labels from any BQO. In fact, any bad array must already have a witness among the vertex labels. |

[Pouzet and Zaguia](https://arxiv.org/pdf/2112.02633v2#page=3) ask both questions in greater generality. Their second question starts with the stronger finite BQO-labelling hypothesis. The two chapters cover directed or undirected relations, including multiple relations, but not arbitrary higher arity. The countable argument needs the actual guarded decomposition in the first chapter, not merely its WQO conclusion.

The [graph argument](pouzet-two-named-vertices/PROOF.md) is a shared dependency, not a third ranked result. For hereditary simple graphs, WQO under arbitrary two-colourings already implies WQO under all WQO labels by [Duron, Mählmann and Toruńczyk](https://arxiv.org/abs/2607.10939v2) and [Dumas and Lopez](https://doi.org/10.4230/LIPIcs.LICS.2026.38). The named-point test here allows far fewer marked inputs.

Contrast [well-quasi-ordered graph ages](../wqo-graph-ages/README.md), which addresses Problems 2 and 5 from the same list. Plain WQO of finite, **unlabelled** structures is not the hypothesis in either chapter here.

Two unranked applications of the finite method treat [one-point extensions](pouzet-two-named-vertices/ONE-POINT.md) and [substitution closures](pouzet-two-named-vertices/SUBSTITUTION.md). See the [application review](../../review/notes/r295-applications.md), [finite review](../../review/reports/r295.md) and [countable review](../../review/reports/r284.md).
