# Critical hook: both signs in every ordinary staircase square for m ≥ 8

Let ρₘ=(m,m−1,…,1), N=m(m+1)/2. For every m≥8 the actual Specht module labelled by (m,1^{N−m}) occurs both in Sym²[ρₘ] and in ∧²[ρₘ]. The Lean theorem is `KiwiLean.S0047.CriticalHook.critical_hook_both`, in `CriticalHookLRFinish.lean`. Its statement takes no branching, character, finite-certificate, or representation-theoretic hypotheses. The two positive quantities are the dimensions of the actual intertwiner spaces into the two flip eigenspaces, not numerical character proxies.

* `lr_critical_floor` bounds m! by twice the sum of those two ranks. The argument uses the one-box recurrence for the literal LR tableau coefficients and the differential-poset commutator on the Young lattice. The one-box identity is an equality of generating functions followed by coefficient extraction.
* `lr_critical_trace` bounds the absolute difference of those two ranks by the strict envelope already proved for the staircase. Actual character restriction and signed adjacent-hook Pieri identify the trace being bounded. Combining 2·envelope < m! with the floor forces each natural-number rank to be positive.
* Formal provenance: [exact manifest](critical-hook-both-actual-exact.tsv), 333/333 source-matching, dependency-bound receipts at pinned Lean 4.35/mathlib, SHA-256 `2499fd0e7a8a365cc1c21da51d4570846504569013b67ea5ac176de4a9fa4475`. The isolated strict replay exited 0; `#print axioms` lists only propext, Classical.choice, and Quot.sound. Earlier optional OAI and TauCeti dependencies retain their original attribution.

This is the previously exceptional hook for all ordinary staircase indices m≥8. It does not by itself prove the other constituents, nontriangular degrees, or the whole ranked S0047 statement.
