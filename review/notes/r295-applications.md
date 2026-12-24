# R295: the two Brignall–Vatter applications

**Review, 14 December 2026.** Full read, no mathematical gap identified in the scope below. These are applications of the same [finite binary theorem](../../projects/named-points-countable-completions/pouzet-two-named-vertices/BINARY.md), not separate ranked entries. See the [main review](../reports/r295.md) for the foundational results. This is internal review, not formal verification or external peer review.

## 1. Statements reviewed

* [One-point extensions](../../projects/named-points-countable-completions/pouzet-two-named-vertices/ONE-POINT.md): if the ordinary, unmarked one-point extensions of a permutation class are wqo, then both the class and its one-point extensions are labelled wqo. This is [Brignall–Vatter, Conjecture 4.6](https://escholarship.org/content/qt8579b1dq/qt8579b1dq.pdf?t=rjo23z#page=24).
* [Substitution](../../projects/named-points-countable-completions/pouzet-two-named-vertices/SUBSTITUTION.md): a hereditary substitution-closed class in a fixed finite unary/binary signature is wqo if and only if it is labelled wqo. Applied to two linear orders this answers [Brignall–Vatter, Conjecture 7.12](https://escholarship.org/content/qt8579b1dq/qt8579b1dq.pdf?t=rjo23z#page=35), for both the original permutation class and its substitution closure.

Here labelled means arbitrary labels in any wqo, matched weakly upwards. The hypotheses do not include a colouring or a specified occurrence.

## 2. Correctness

**Separated cuts.** The first prefix of an excluded pattern whose insertion leaves the class gives a marker of bounded length. Deleting its last entry recovers a member. On an infinite chain of unmarked embeddings, every composite from the first extension must reach the target marker. Two such hits by a fixed initial point give an intervening map carrying a marker point to a marker point. An original point entering that same marker would be within both cut neighborhoods, which are disjoint. This proves the needed comparison without assuming embeddings respected a distinguished point.

**Directed distances.** On a shortest path, every nonconsecutive forward pair has the prescribed type. Recurrence gives the full table on the long runs of any low-rank cut. Repeated switches of the same kind give a triangular matrix after subtracting one constant matrix. The first and second additional pivots use respectively the exit from the earlier run and a return after the later run. Thus balanced prefix preimages have one consistent time orientation and no gap between images of deep points. Transitivity in each of the two orders makes the colour groups linear, with a time direction inside each. Bracketing a deep point on both sides by recurrent occurrences proves preservation of its group inductively, even for an embedding reversing time. The two separated cuts then force a target separation larger than the entire source.

**Patterns.** Coincidence of the two strict-comparison types between consecutive layers would force a four-point order cycle in a coordinate where the equality entry differs. Hence strict interpolation gives mixedness. The marked half of an extreme layer is forced by the ranks on a bounded extreme side. This aligns all subsequent layers: the unused points of the first layer are uniform towards the second. Doubly anchored strips cannot be arbitrarily long; singly anchored strips admit only finitely many distinct infinite skeleton rays, by the first-difference argument. Alternating the anchoring coordinate gives a repeated ray. Its simultaneous translation period yields a monotone sequence in each phase and each coordinate. Comparison to a fixed earlier point therefore stabilizes, which suffices to preclude long forward jumps and contradict bounded directed distances.

**Substitution.** The prime quotient reduction labels each prime by its strictly smaller blocks. A bad sequence of proper restrictions can be spliced into a minimal bad sequence of parents, so these block labels really form a wqo. For a proper subclass, two inflated markers cannot disperse: each of the at least three slots must hit a target marker. The inverse image of a marker meeting two slots is a module, necessarily the whole source marker. Successive composites remove the possible transposition of the names. The two-constants theorem now applies to the proper subclass.

Chains in (1) are partitionable by type and parity into boundedly many uniform sets. The subclass so partitionable is proper by taking powers of a nonuniform prime. Its labelled wqo bounds the chain length by fixing the first and last flags. Under prime cofinality, vertex Ramsey selection in nested powers produces a smaller prime homogeneous to the preceding external witness. The mixed-layer construction reconnects to it. Every later segment lies inside the new prime, so the constant comparisons past the immediate successor still hold across joins. Arbitrarily long chains would result. Thus primes lie in a proper subclass, and the prime quotient reduction finishes the proof.

## 3. Hypotheses and edge cases

For one-point extensions the empty class is trivial and the universal class fails the hypothesis. Finite palettes can use entries outside the genuine types; on recurring colours all nonconsecutive entries are realized. A spare separated cut in the singly anchored construction needs only sufficiently many layers. For substitution, the bounded-size-prime case uses the prime reduction directly. Vertex data in a block are those of the replacement; the two names have fixed data after thinning. Only the off-diagonal reduct is used for the Ramsey powers, so arbitrary representatives do not require inherited unary labels. A one-edge connecting segment is allowed.

## 4. Dependencies

The one-point proof uses the implication from directed-distance bounds and excluded binary patterns in [Sections 3–5](../../projects/named-points-countable-completions/pouzet-two-named-vertices/BINARY.md), including the [underlying graph arguments](../../projects/named-points-countable-completions/pouzet-two-named-vertices/PROOF.md). It does not invoke the two-name hypothesis there. The substitution proof uses the two-name theorem itself on proper hereditary subclasses, not on the whole class. The applications do not depend on each other. The labelled-to-labelled one-point implication is Brignall–Vatter Theorem 4.5 and is recalled directly. Outside the structural theorem, the additional compactness, finite and infinite Ramsey, and minimal-bad-sequence steps are ordinary mathematical arguments.

## 5. Prior work

The questions already occur in the March 2021 preprint, [Conjecture 4.6](https://arxiv.org/pdf/2103.08243v1#page=21) and [Conjecture 7.12](https://arxiv.org/pdf/2103.08243v1#page=31). Brignall–Vatter Theorems 4.5 and 7.4 give the forward preservation results from labelled wqo. Their [Theorem 7.17](https://arxiv.org/pdf/2103.08243#page=34) equates labelled wqo of permutations and of their inversion graphs. It does not identify arbitrary graph extensions with extensions of permutations. [Atminas, Theorem 3.1.2](https://wrap.warwick.ac.uk/id/eprint/67023/1/WRAP_THESIS_Atminas_2015.pdf#page=43) gives the graph prime reduction; [Chudnovsky–Kim–Oum–Seymour, Proposition 2.1](https://arxiv.org/pdf/1504.05322#page=5) relates modules to chains in graphs. The extra substitution argument is the forcing of named markers and unbounded chain lengths from prime cofinality, not the prime reduction alone.

[Dumas–Lopez, Theorem 6](https://arxiv.org/pdf/2601.18571v3#page=4) concerns hereditary graphs of bounded clique-width. [Duron–Mählmann–Toruńczyk, Theorems 1.3–1.4](https://arxiv.org/pdf/2607.10939v2#page=2) start from arbitrary two-colourings of graphs. Neither directly extracts the needed structure from ordinary wqo of the two closures. The [unlabelled graph result](../../results/graphs-and-algorithms/r208-unlabelled-wqo-monadic-dependence/PROOF.md) concerns monadic dependence, not labelled wqo. Searches for the two precise conjectures, one-point and inflation variants, graph substitution closure and binary-signature formulations did not locate an earlier matching result in the papers, preprints or comparison collections checked.

## 6. Reproducibility

**NONE-NEEDED.** Neither application uses computation.

## 7. Changes made

Inserted supporting links, clarified the two bracket points and the inflation convention, and retained only the more general substitution proof.

## 8. Limits

The one-point conclusion here concerns permutations, not arbitrary induced graph extensions. The substitution theorem does not assert that every unlabelled wqo class is labelled wqo. Neither result concerns unrestricted higher-arity relations.
