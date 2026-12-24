# S0004: coordinate boxes and polarization continuation

Work is local only. Do not mark the ranked inequality closed. Prior strict modules and external credit are catalogued in `S0004-CLUSTER-HANDOFF.md`.

## New route (deterministic finite differences, no mixed-volume multilinearity imported)

For real product-coordinate convex bodies `K,L` write `a(S),b(S)` for actual Lebesgue volumes of their projections to coordinate set `S`. Consider the genuine doubled body `Y=K×L` and squares `Q_i=[0,e_i]×[0,e_i]`. With Riemannian Euclidean and product-coordinate measures transported by measure-preserving reindexings, for an integer stretch `j≥0` and a set of activated unit squares `B`, iterated coordinate extrusion gives

    vol(jY + Σ_{i∈B}Q_i) = Σ_{S,T: Sᶜ ∪ Tᶜ ⊆ B} a(S)b(T) j^(|S|+|T|).

Apply the polarized forward difference corresponding to every coordinate square once. A Boolean occupancy indicator `1_{D⊆B}` at `B=∅` has full difference `1` for `D=I` and zero otherwise. The result is the ordinary polynomial

    p(j)=Σ_{S,T disjoint} a(S)b(T) j^(|S|+|T|).

Its degree is at most `m`. Equality of degrees occurs exactly when `T=Sᶜ`. Hence the `m` successive differences in `Y` give exactly `m! Σ_S a(S)b(Sᶜ)`. By definition, the same actual sequence of differences, divided by `(2m)!`, is the XTT polarized mixed volume of `m` copies of `Y` and the `m` squares. This proves the manuscript normalization without an assumption about the coefficient of a multivariate volume polynomial, and covers collapsed bodies and `j=0` (including `0^0=1`). Only four XTT source files are needed up to this point; only the later inequality requires the larger ordinary-AF dependency.

## Sources and intended order

* Project core `KiwiLean/S0004/SquareCoefficient.lean`: extract squarefree coefficient in genuine `MvPolynomial`, proof by complementary squarefree exponent vectors; numeric evaluation formula.
* Project core `KiwiLean/S0004/OrderedSubset.lean`: canonical intrinsic sorted abscissae for every subset; the caller need not supply a coarse parametrization.
* Project core `KiwiLean/S0004/SubsetVolume.lean`: `projectionMass` is intrinsic Lebesgue volume on subset coordinates, independent of enumerations; identifies it with actual polygonal chain volume.
* Existing core `ConvexChainBody.lean`, `AFInterpolation.lean` were present but without cached successful oleans when this continuation began. Do not count as strict just from existence of source.
* Isolated, upstream-pinned `S0004-af-port/AFEquality/Extrusion.lean`: strict replay required after `Support`, `Geometry`, `MixedVolume` (already strict). Keep original credit and Apache 2.0 license. Do not start a coarsely locked full 44-module replay.
* `S0004-PositiveChains-draft.lean`: an arbitrarily small genuine Green-coordinate cube yields positive actual section volume under strictly positive ceilings; `S0004-QuasiconcaveLimit-draft.lean` weakens the power requirement to convexity of superlevels and gets eventual strictness directly from pointwise clustered limits. These are supplementary untested drafts, separate from the main bridge.
* `S0004-af-port/S0004ExtrusionBridge.lean`: single concrete chain, projection, ordinary and polarized segment coefficient. `S0004-af-port/S0004BoxAxis.lean`: actual segment on full Pi coordinates; concrete recurrence for all coordinate projection volumes indexed by original finite subsets.
* `S0004-af-port/S0004BoxPolynomial.lean`: power-set induction for general box side lengths, product-body box-volume polynomial. `S0004-af-port/S0004DoubleBody.lean`: measure-preserving doubling into Euclidean `Fin (m+m)`, real product volumes, Minkowski addition and sums of squares.
* Outside core `S0004-SquarePolarization-draft.lean`: Boolean and scalar finite differences, with only disjoint and then complementary families surviving. Needs strict check. `S0004-af-port/S0004PolarizedProduct.lean` drafts that connection explicitly: integer dilation and normalized difference lemmas, `mixedVolume_product_squares`, and `mixedVolume_polygonal_product` specialize to the actual ranked chain factors. The last theorem `chain_assignments_as_actual_mixedVolume` states the complete (3) array using both selected chains’ directly measured compact sets. None of these additional statements is green until replayed.

## Certification

All statements in this file are mathematical route descriptions unless explicitly marked strict in the previous handoff or a new strict-check log. No full box-polynomial or mixed-volume theorem is claimed as compiler-verified here by its draft source alone. Once the main compiler lane is free, run one module at a time; the project must pass `-j1 -DwarningAsError=true --error=hasSorry`. For modules in the isolated external tree, additionally prepend `S0004-af-port-build` to the Lean path; never use the external project's 4.32 cached proofs as 4.35 evidence.

For the later conditional-hull module, the clean planar proof avoids any library theorem classifying upper/lower polygon hulls. With the extremes on the baseline, a positive interior height that lies at or below the chord through its adjacent positive sample heights (or endpoints) is a convex combination of that chord point and the point on the baseline at the same abscissa. Both comparison points are convex combinations of other samples, so this one is not an extreme point. Conversely at a strictly bending positive point, select a slope strictly between the two adjacent slopes. Monotonicity of the preceding and following successive secant slopes makes this a strict supporting line at every other positive site; the supporting line lies above the entire piecewise linear chain and hence is nonnegative on the whole endpoint interval, so it strictly separates all negative sites too. Reflect for the lower chain. Only zero determinants of triples and zero interior heights are excluded; their probability vanishes under the product Lebesgue law at distinct abscissae. This handles the equivalence in the paper’s Section 1 without building a polygon-triangulation API.

In the eventual Prékopa step, use the *open* endpoint rectangle and set the profile to zero outside it. This modification does not alter its Lebesgue integral. With interpolation weights strictly between 0 and 1, all pairs of interior endpoint draws give strictly positive upper and lower ceilings, by strict clearance at the two extreme heights and concavity of the hull bounds. Positive comparability is therefore valid on the only pairs where the geometric-mean right side of the Prékopa inequality is nonzero. Convex interpolation of two interior draws stays inside the open rectangle. This removes any need to regularize boundary inputs with a thickening whose uniformity might otherwise require proof.

### Strict release evidence, 23 December 2026 00:33:08 UTC

`KiwiLean/S0004/SquareCoefficient.lean` passed the 4.35.0 checker with both strict flags. The module checks `complementary_exponents`, `squarefree_coefficient_complementary`, and `eval_projectedVolumePolynomial`; the leader's axiom trace lists exactly `propext`, `Classical.choice`, and `Quot.sound`. Reproducible log: `s4strict-SquareCoefficient.log`; check `.lake/build/lib/lean/KiwiLean/S0004/SquareCoefficient.olean`. This certifies the discrete coefficient extraction, not the box-polynomial representation of genuine Lebesgue volume, its identification with the normalized mixed volume, and not the ranked probability endpoint. The latter source drafts remain pending strict replay. No new badge and no GitHub write.
