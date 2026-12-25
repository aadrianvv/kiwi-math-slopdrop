# R033 deterministic positive-drift near-edge control

If 0 < H <= n and the actual centered coefficient prefix satisfies |S_k| <= mu(H+k)/8 for all k<=n, then every point x in [exp(-1/H),1] belongs to the positive region of the actual polynomial with coefficients mu+u_j, including x=1. The proof uses Abel summation and the uniform geometric mass at least H/3. Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Terminal strict native exit 0; physical_drift_prefix prints only propext, Classical.choice, Quot.sound. The stochastic conditioned bound and full ranked theorem remain separate.
804b25b5be58495a68f0d893df72bbdc0bba99c3a36a069cb8bd780c78364634  formalization/KiwiLean/R033/PhysicalDriftPrefix.lean
27f22fc10101102fcb73e64acba6fa63ca415bd0da770a5970b27bb0729366b4  formalization/.lake/build/lib/lean/KiwiLean/R033/PhysicalDriftPrefix.olean
