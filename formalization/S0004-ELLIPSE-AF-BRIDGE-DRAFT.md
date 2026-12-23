# S0004 #22: conditional two-chain mixed-volume and clustered-limit bridge

**Status: unchecked source continuation, not a Lean verification badge.** The accompanying [source snapshot](optional/s0004-ellipse-bridge/SOURCE-DRAFT.md) is a Markdown archive of the Kiwi bridge code. It does not vendor the external AF repository, import anything into the main build, certify the ordinary inequality on this toolchain, or assert the ellipse theorem. All mathematical formulas below describe the intended proof. A successful strict compilation of only `SquareCoefficient` is not a successful check of this whole bridge.

## Exact target and verified boundary

For each choice of sorted interior sample positions, let `L(U)` be the actual compact set of nonnegative concave polygonal chains below the ceiling, with zero boundary heights. Put `C_S(U)` equal to Lebesgue volume of the chain on the intrinsically ordered subset `S`. The target of this bridge is

\[
F(U,V)=\sum_S C_S(U)C_{S^c}(V)
       =\frac{(2m)!}{m!}V(Y[m],Q_1,\ldots,Q_m),\quad
Y=L(U)\times L(V),\quad Q_i=[0,e_i]\times[0,e_i],
\]

and thence concavity of \(F^{1/m}\), not merely stationarity at a disk. Already strictly checked in the project: `MinkowskiChains`, `ChainGeometry`, `ProjectChain`, `Projection` (including exact polygonal coordinate-projection equality), `ClusterVolume`, `GreenDeterminant`, `GreenChains`, `PolygonalCluster`, `ClusterAveraging` (two nonempty selected chains, same endpoint sample), `Strictness`, `ShiftedAverage`, `ClusterPolynomial`, and `SquareCoefficient`. The last proves the complementary-exponents coefficient identity and numeric evaluation, with only `propext`, `Classical.choice`, `Quot.sound` under Lean 4.35.0 using `-j1 -DwarningAsError=true --error=hasSorry`. No other code in this new snapshot is claimed green.

## Why the coordinate box calculation is sufficient for the identity

Let `p(S)` and `q(T)` be the true projection volumes of two compact convex bodies `K,L` in real product coordinates. Set `Y=K×L` by an exhibited volume-preserving isomorphism to Euclidean space indexed by `Fin (m+m)`. For any integer `j≥0` and family `B` of activated unit coordinate squares, repeated extrusion gives

    vol(jY + Σ_{i∈B}Q_i) = Σ_{S,T: Sᶜ ∪ Tᶜ ⊆ B} p(S)q(T) j^(|S|+|T|).

Taking one forward difference in each `Q_i` kills precisely the families where `S,T` are not disjoint. The remaining monomials have degree at most `m`, and degree `m` occurs precisely for `T=Sᶜ`. Taking `m` differences in `Y` therefore yields `m! Σ_S p(S)q(Sᶜ)`. By the *definition* of normalized, polarized Euclidean volume, the left hand side equals `(2m)! V(Y[m],Q₁,…,Qₘ)`. This includes dimension-zero projections and the `j=0` evaluation; no assumption about mixed-volume multilinearity appears here. The exact projected-chain theorem identifies `p(S)` with `C_S(U)` for concave ceilings. `chain_assignments_as_actual_mixedVolume` in the snapshot is the intended leader.

This avoids a full AF import **for this identity only**. It is not valid to infer concavity of that coefficient from ordinary Brunn–Minkowski on large boxes: each square variable has powers `0,1,2`; the squarefree term is not an exposed leading monomial. In even the one-variable template `(a+s)(b+s)` both ends are exposed and the `s` term is not. No alternative by positive scaling of side lengths alone isolates it in general.

## Where ordinary Alexandrov–Fenchel enters

`S0004MixedBrunn` represents polarized volume by an unordered bag of direction bodies, directly linked to `mixedVolume` by its permutation theorem. Ordinary AF in the first two slots gives adjacent log-concavity of the row with `j` copies of `Y′` and `m−j` copies of `Y`, the squares fixed. For positive ceilings a genuine common scale `δY⊆Y′` exists; monotonicity and homogeneity in one slot propagate positivity. Thus no invalid inference of "gap-free" from merely nonnegative log-concavity is needed. The earlier finite-sequence lemma bounds the row by geometric interpolation between the endpoint roots. Positive linearity in one slot, proved from the actual mixed-area representation, gives `(c A+e B)^m ≤ MV((cY+eY′)[m],Q…)` by elementary induction on the slots. The draft's `mixed_brunn_power` takes no AF, multinomial, root-concavity, or positivity-sequence premise; its free hypotheses are actual one-body containment, positive endpoint lower bounds, nonnegative coefficients and cardinality. The regularity extension to the boundary is unnecessary to a Prékopa argument if one uses the open endpoint rectangle and then its null-boundary equivalence to the closed rectangle.

## Analytic strictness and remaining work

`SelectedCluster` uses *one* genuine family of distinct abscissae, with offsets `0,1,…,m−1`. For each subset it constructs the intrinsic selected offsets and identifies the actual restricted knot sequence. The already-checked individual-chain and common-endpoint DCTs are then applied on that same sample space. Both pure (empty/full) assignments vanish at scale `ε^{2-m}`, the extra hourglass factor being exactly `ε`. Every nontrivial subset contributes the product of its two positive Green coefficients and powers `u^{|S|}(W-u)^{|Sᶜ|}`. The drafted leader `tendsto_averagedCluster` explicitly sums these actual per-subset integrals; a limit for the full assignment sum is not assumed. `S0004QuasiconcaveLimit` passes the even superlevel inequalities to the nonconstant polynomial limit, giving eventual *strict* comparison at the physical clustered positions without a uniform-in-parameter convergence premise.

Still outstanding: strict replay of each novel optional module; actual joint ceiling parametrization in physical coordinates, endpoint marginalization/Prékopa (the vendored Ho theorem takes **unweighted sums** and an explicit prefactor, requiring a variable rescaling if used directly), null collinearities and conditional-hull identification, strict positive-probability neighborhood, and affine-invariant global equality characterization. No statement here verifies the ranked theorem or merits a badge change.

## External source and reproducibility

Original geometric input: **Julius Chandler (XTT)**, *All equality cases of the Alexandrov–Fenchel inequality for arbitrary compact convex bodies: Lean formalisation*, exact source [`35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5`](https://github.com/xttglobal/alexandrov-fenchel-equality/tree/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5), [Apache-2.0 license at that revision](https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/LICENSE), [paper DOI](https://doi.org/10.5281/zenodo.24700033). The Markdown archive contains **only Kiwi bridge code**, not upstream source. If vendoring becomes necessary, retain the original copyright notices, full license, commit and patch notice. No upstream equality-case formalization is needed. The extrusion identity has the four-file closure `Support → Geometry → MixedVolume → Extrusion`; the separate ordinary-AF dependency has a 44-module closure in the pinned source. Only `Support`, `Geometry`, `MixedVolume`, `Statements`, `MeasureUniqueness`, and `Continuity` have been strictly replayed on the current toolchain so far. The upstream 4.32 proof/build is not a 4.35 check.

Verify one module at a time in the actual Kiwi **Lean 4.35.0** environment, with the isolated upstream `.olean` output path before the project's `LEAN_PATH`. Each supporting file must strictly compile before its dependents. For the box identity: `ConvexChainBody`, `OrderedSubset`, `SubsetVolume`; XTT `Extrusion`; then `S0004BoxAxis`, `S0004BoxPolynomial`, `S0004DoubleBody`, `S0004SquarePolarization`, `S0004PolarizedProduct`. `S0004ExtrusionBridge` is an optional smaller smoke theorem. For root concavity: `AFInterpolation`, the pinned ordinary-AF closure, then `S0004MixedBrunn`. For clustered limits: `OrderedSubset`, `SelectedCluster`, `S0004QuasiconcaveLimit`. The optional sources are not dependencies of the approved project entry point.
