# R404: the GPS area normalization from the actual R398 theorem

The spatial near-critical volume needs the normalization of the *unconditioned one-site* arm from the origin to the square rim used by Garban, Pete and Schramm ([§2.1, p.15](https://arxiv.org/pdf/1008.1378#page=15)). A circular arm or merely the value of its exponent would not suffice.

* **Exact convention:** `SquareFromRank16.true_polygon_event` and `square_bounds` compare the GPS event for the union of closed hexagonal tiles pathwise to the existing R398 four-direction event at radii (R) and (R-2). The directions are exactly ±x and ±y, without any rotational symmetry assumption on the lattice.
* **Result:** `square_amplitude_from_uniform` proves that the true square probability is positive at *every* positive real inverse mesh, and that (R^{5/48}) times this probability converges over *all real* (R) to the positive four-direction coefficient of R398. No other arm estimate, GPS–Camia comparison, or equality of circular and square amplitudes is used. `disk_to_original_area_eventually_bounded` is the useful fixed-aperture corollary: the chance of a disk arm spanning a fixed fraction of the mesh scale is at most a constant times the GPS normalizer.
* **Strict analytic bridge:** `UnmarkedArea.null_area_from_microscopic_first_moments` converts small microscopic continuous-test first moments near a Borel set into almost-sure zero limiting area there. Truncation permits arbitrary finite random masses without assuming uniform integrability.
* **Exact provider and replay boundary:** [R398 `sharpOneArm` on main](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/62732ccf846812fa637b80550c010d0c8b4b5e1b/formalization/optional/r398/KiwiLean/R398/SharpOneArm.lean) is unconditional. `gps_area_of_exact_rank16_endpoint` is the checked projection of its uniform-prefactor clause, independent of its unused graph and diameter conclusions. [Optional source link](optional/r404/KiwiLean/R404/Dec24AbsoluteGPSArea.lean) applies that projection to the published theorem by name. This link is **not** claimed as a fresh rerun of R398's 528 Kiwi / 146 external-module cone. Use the existing [pinned R398 replay](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/62732ccf846812fa637b80550c010d0c8b4b5e1b/formalization/optional/r398/README.md) (TauCeti `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`); compile the optional link with that output on `LEAN_PATH`.

Strict native Lean 4.35.0; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; standard `propext`, `Classical.choice`, and `Quot.sound` only. Receipts (`module | source SHA-256 | artifact SHA-256 | seconds`):

```text
KiwiLean.R404.Dec24GPSFromRank16Square	5b48b54c0647f85cebd1808709329f1a58f86aa59e7f8d54dfa0c56c3241ba69	65ffa8de2347b8cc9c47bfb1b55adde1b6a23a2fa0c24da2cb6d88e760ee9a6c	4.589
KiwiLean.R404.Dec24GPSRank16Provider	67d0c55426e617d064e615fd67bcf317e1c501036ba5ee328e7ee2142006b887	032fae5a7fd9878fca3900178b942939e05de1885ecc43244c0721dfe594be9b	2.785
KiwiLean.R404.Dec24GPSAreaRatio	48e1a5eee8f67b6970938df2c0d2fbcd02aa48e6e2dac4d9f087f08f0fb6b665	a6eb9a531e1cf4333a0246ba29ff1bf4fc54876ff67c49303fffa789975db215	3.668
KiwiLean.R404.Dec24GPSFirstMomentContinuity	53d3386cfccda771ad6d7b1a9bcb9e591d6ddf00fa99fb22a9e139c96fddc59f	43bd96e4d0bf3cde2536a008612478d9ca240fd95619f64de3b0311d76f32d36	2.921
KiwiLean.R404.Dec24GPSExactRank16	8de19c2ae95f1a0d4a449f72c22a08e9e4266ddbb5ca0e6e26ad1857a836aa1c	2037307af97804410a6ac9cbb54246eecd6ae59603a9210c752c94f27363c476	3.154
```

This checks a normalization prerequisite and an analytic bridge, not the full R404 ranked result. The ordinary critical per-annulus *joint state/area* weak law is a separate input, not a consequence of the normalization.
