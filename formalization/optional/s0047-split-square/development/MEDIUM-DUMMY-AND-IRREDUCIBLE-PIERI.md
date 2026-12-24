# Exact horizontal Pieri and enlarged-witness allocation

Three separate proof obligations for S0047 are discharged here:

1. `CriticalHook.finite_block_pieri` evaluates the **actual integral character sum** on `S_k × S_r`, for every input irreducible of degree (k) and output irreducible of degree (k+r): it is (k!r!) precisely for horizontal Pieri interlacing and zero otherwise. The proof uses the finite-alphabet Frobenius identity and Tau Ceti's horizontal Pieri theorem. This is the ordinary irreducible calculation needed in the adjacent-hook restriction, not a claim that the critical hook has been finished.
2. `ShortTail.low_target` constructs the integral low-row-sum allocation from the actual partition when (m≥22) under the stated geometric and parity hypotheses. It chooses the short-column loads and filling together and keeps all four marked colours out of the selected column. For (m≥101), `Greedy.dense_or_band` branches on the original diagram itself: either the reserved pair quota is attained, or the dense packing certified in the preceding checkpoint applies.
3. `Medium.finite_dummy_actual` proves **every dummy-containing Hall cut** in the medium range (22≤m≤100), for the same selected columns. The breakpoint comparisons in `Medium.every_parameter` use `decide +kernel`; the all-cut conclusion follows by an affine interpolation argument, not enumeration of Young diagrams. This does not claim that every real-colour cut or the final signed occurrence for enlarged staircases has been proved.

The joint source/dependency-bound strict Lean audit covers 231/231 local modules. Exact TSV SHA-256: `0c42316b7d078238e95a528f838bd53fb07075c1e5f06d4696a53ff0771fcc66`. No whole-entry badge.
