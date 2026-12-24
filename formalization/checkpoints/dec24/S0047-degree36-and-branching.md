# Degree-36 cover and critical-hook branching

**Partial, not a row closure.** This checkpoint adds three distinct strict checks on top of `f77aed39c1fa0ef9b592d1888994b9b69bfe14cb`.

1. The complete **degree-36 interval test** now passes (Lean 4.35, strict, 24 modules). The 1,613-node tree describes 17,956 regular targets of the m=8 base. Its left and right intervals exhaust all compatible integer row profiles. The frozen generator and input reconstruct the source exactly; `native-geometry-8.json` records every module's source, dependency and object hashes. This is the numerical half, not yet the signed finite representation certificate; the separate m=9 check is also required.
2. `CriticalHookGrowth` (strict 3.04s) double-counts the actual relation that erases one retained outer corner between two finite levels of the staircase. The number of outgoing edges is at least m−r, the incoming count is at most the number of isolated child boxes, and the per-child division proves the rank-sum inequality. It does not assume that inequality.
3. `CriticalHookDifferential` (strict 4.43s) derives the local growth of the sign-twisted pairing from adjunction and DU=I+UD. Combining it with the actual Young-diagram counts and factorial induction gives `hook_floor_from_skew_tower`, with no local multiplicity inequality or rank-sum growth hypothesis. Its remaining **genuine** inputs are the skew-character branching/Pieri identities, positivity and isolated singleton factorization; these are not claimed to have been instantiated. Its axiom set is exactly `[propext, Classical.choice, Quot.sound]`.

We do not claim signed multiplicity of the critical hook without the actual representation-theoretic inputs, nor an enlarged-staircase or whole-rank theorem.
