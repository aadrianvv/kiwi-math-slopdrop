# R404 · joint state and finite raw bits

This verifies an intermediate probability theorem used to read a finite set of signed percolation connections. It is not a proof of the ranked near-critical cluster-size profile.

**What is new.** Previously the calibrated closed-tail comparison gave the probability of every Boolean combination of observations. That alone does not identify their joint law with the macroscopic state. [The stronger theorem](../../KiwiLean/R404/Dec24StateFiniteBits.lean) keeps the entire state: if its laws converge weakly and each raw bit obeys the existing lower and upper calibration, then the state and the *whole finite bit vector* converge jointly to the graph of the continuum observations. There is no independence, continuity of each bit, or Skorokhod-coupling hypothesis. The proof tests arbitrary closed subsets of the product. Outside a union of small exceptional events the bits agree simultaneously along each convergent sequence; the state coordinate is retained in the closed-set test.

**Scope remaining.** This is an abstract finite-observation lemma. Applying it to the literal signed disks requires the ordinary state limit, good radii, local-chart geometry, and the percolation probability inputs; controlling occupation also requires the critical area comparison. No full-row badge follows from this checkpoint.

**Reproducibility.** Strict Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; each local dependency and the endpoint passed with `-DwarningAsError=true --error=hasSorry`. The endpoint printed exactly `[propext, Classical.choice, Quot.sound]`.

| Module | SHA-256 of source | SHA-256 of replayed .olean |
|---|---|---|
| ShortcutClosedStateTails | `3eddf662e087f27ef817d9ce9d38f837d0e1b964686ad505ff9a53f3620f04d8` | `5ca027e2587cc43a031c6e21a535ba8d819abb9b6d2510499d0516b1f0e692ec` |
| ShortcutWeakBooleanLaw | `4e8101148619453be5d1290499f1e3c0e358edd5eb6a56ff0ff8f2acab42c63e` | `8a2cfe2d86cc7b79e0bbaf7856daaf449cc73090458648aeb81b08083d8fa4e7` |
| Dec24StateFiniteBits | `e7b8d896296a9dd23fe47602c6a20fa22f816f25a887c77b5e2592af43c1c9ba` | `87cabddb1021cba50fb9e9e56f267b97c0df5b745c16267035daeaf9996380a6` |
