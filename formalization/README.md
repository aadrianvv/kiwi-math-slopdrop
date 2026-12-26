# Lean formalization

This project tracks formal statements and proofs for selected results in the
parent repository. It uses Lean 4.35.0 and pins mathlib and its dependencies in
`lake-manifest.json`.

## Build

Install Lean via [elan](https://lean-lang.org/install/) or put the matching
Lean and Lake release binaries on PATH, then run the following from this directory:

```bash
export MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Ring
lake env lean -DwarningAsError=true Smoke.lean
lake build
```

The cache command above suffices for the smoke test. For a proof with further
imports, fetch the cache for those modules, or use `lake exe cache get` on a
machine with ample disk. Do not regenerate the manifest for normal builds.
When intentionally updating dependencies on a machine with limited disk,
use `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update`, then fetch only needed modules.

Every formalization should name the corresponding result and distinguish an
exact match from a separately checked lemma or a restricted version. Use no
`sorry`, `admit`, or custom axioms for verified claims. Report any native
computation explicitly. Run `lake build` and inspect the theorem's
`#print axioms` output before marking it verified.

## P5a sharp logarithmic orders for increasing subsequences in walks

[The Lean entry point](KiwiLean/P5a.lean) covers the original weak-order
statement on the first $n$ positions, including time zero:

- [Universal upper bound](KiwiLean/P5a/FineSharp.lean): mean order at most
  $\sqrt n (\log n)^{3/2}$ for any centered iid real increments of finite
  positive variance.
- [Lattice-through-zero law](KiwiLean/P5a/LatticeSelector.lean): sharp mean
  order $\sqrt n (\log n)^{3/2}$ for arbitrary real lattice spacing,
  including a possible atom at zero.
- [Spread-out law](KiwiLean/P5a/SpreadOrder.lean): sharp mean order
  $\sqrt n (\log n)^{3/4}$ when some convolution power has a nonzero
  absolutely continuous component. No density regularity is assumed.
- Both sharp orders include tightness in both directions and the
  almost-sure and mean logarithmic exponents. The [ABP probability
  threshold](KiwiLean/P5a/ABPQuestion.lean) includes all exponents above
  $3/2$ and the simple-walk obstruction below $3/2$.

[The finite fair-word selector](KiwiLean/P5a/RecordSelector.lean) discharges
the shared assumption of the lower-bound transfers. No critical unit
constant, leading constant, or almost-sure constant-factor estimate is
claimed.

```bash
lake exe cache get $(awk '/^(public )?import Mathlib\./ {print $NF}' KiwiLean/P5a/*.lean | sort -u)
bash replays/check-p5a.sh
```

## P5b strict subsequences of continuous walks

[The ranked Lean theorems](KiwiLean/P5b/Ranked.lean) cover centered Gaussian,
symmetric uniform and centered Laplace increments at every positive
parameter. For the strict LIS through positions $S_0,\ldots,S_{n-1}$, the
mean order is exactly $\sqrt n (\log n)^{3/4}$. The normalized score for
Mendonça's two-term prediction tends to zero in expectation, in probability
and almost surely. [The canonical iid models](KiwiLean/P5b/Models.lean)
instantiate all three laws without supplied walk hypotheses.

[The no-ties theorem](KiwiLean/P5b/Strict.lean) identifies strict and weak
lengths at all horizons almost surely. [The general density comparison](KiwiLean/P5b/Comparison.lean)
reuses P5a and requires no regularity or bound on the density.

```bash
bash replays/check-p5b.sh
```

## P5d fixed-covariance walk exponents

[The cell count](KiwiLean/P5d/CellCount.lean) is the maximum number of
time cells with a single compatible monotone selection on a continuous path.
Its superlevel sets are closed. [The second-moment bound](KiwiLean/P5d/CellMoment.lean)
transfers the upper bound along weakly convergent path laws, and the
[discrete block estimate](KiwiLean/P5d/DiscreteBlocks.lean) relates these
counts to increasing subsequences on a walk grid. The [first-crossing
estimate](KiwiLean/P5d/ResidualTail.lean) pays a single factor two over all
mesh blocks. The [finite-word estimates](KiwiLean/P5d/DisjointBlocks.lean)
give geometric decay for failure across disjoint iid blocks, and the
[geometric tail bounds](KiwiLean/P5d/TailMoment.lean) bound second moments
and maxima. [The dyadic invariance theorem](KiwiLean/P5d/DyadicLaw.lean)
checks weak convergence of the actual polygonal walk laws and a
fixed-scale second-moment upper bound.
[Existence and uniqueness](KiwiLean/P5d/BrownianExistence.lean) now construct
the covariance-matched continuous Gaussian comparison law on path space
directly from the walk assumptions. [The exponent upper bound](KiwiLean/P5d/IIDUpper.lean)
starts only from the walk assumptions and checks that the Brownian
expected cell counts have a limiting exponent. That exponent bounds
both weak and strict walk subsequence counts from above, in expectation
and almost surely. [The matching lower transfer](KiwiLean/P5d/GainAssembly.lean)
now constructs the sharp Gaussian gap certificates from the walk
assumptions. [The fixed-covariance theorem](KiwiLean/P5d/CanonicalExponent.lean)
proves equality of the strict and weak walk exponents with the Brownian
cell-count exponent, in expectation and almost surely, for every centered
iid walk with finite second moments and positive-definite covariance.
[Compact attainment](KiwiLean/P5d/AttainedExponent.lean) checks that the
same exponent is the greatest Hausdorff dimension for strict and weak
Brownian restrictions, attained by one compact set with each coordinate
strictly increasing. [The high-dimensional theorem](KiwiLean/P5d/HighDimension.lean)
checks $d\gamma(I_d)\to1$, including a realization of the signed-axis walk
and the corresponding almost-sure and mean exponent bounds.
[Finite Gaussian approximation](KiwiLean/P5d/CanonicalApproximation.lean)
checks the stated $O(\log m/m)$ error for the continuous cells and the strict
and weak integer Gaussian samples. [The Gaussian walk theorem](KiwiLean/P5d/GaussianLogLog.lean)
checks the $O(\log\log n)$ error for both orders in expectation and almost
surely for Gaussian increments. [The exponential-moment theorem](KiwiLean/P5d/ExponentialRate.lean)
now proves the same log-log rate under the general local exponential-moment
hypothesis, with a [signed-axis specialization](KiwiLean/P5d/SimpleLogLog.lean).
The proof uses [finite Gaussian replacement](../projects/monotone-subsequences-of-walks/supporting/walks/finite-replacement.md),
not a strong-coupling hypothesis. [The full ranked statement](KiwiLean/P5d/FullFixedCovariance.lean)
combines these conclusions and establishes attainment for both Hausdorff
and upper Minkowski dimension. Companion results about other cone orders,
continuity moduli and projections are outside this badge.
[Covariance invariance](KiwiLean/P5d/CanonicalBrownian.lean) checks that
the comparison law depends only on the increment covariance matrix.
[Finite Gaussian expectations](KiwiLean/P5d/FiniteGaussian.lean) identify
the sampled integer Gaussian walk with finite-dimensional Gaussian
integrals. [Covariance continuity of the path law](KiwiLean/P5d/CovarianceLaw.lean)
and [the finite-gap semicontinuity lemmas](KiwiLean/P5d/GapContinuity.lean)
are checked separately. [Coupling comparison](KiwiLean/P5d/StrongCompare.lean)
does not establish the existence of a strong coupling.
[The two-sided transfer](KiwiLean/P5d/TwoSided.lean) proves both
walk exponent limits from the sharp Gaussian gap certificates,
which the matching lower transfer now supplies.
[The clustering estimate](KiwiLean/P5d/ClusterTail.lean) and
[the coupled-mean bound](KiwiLean/P5d/CoupledMean.lean) control intermediate
terms for that estimate. [The oscillation estimate](KiwiLean/P5d/GaussianExcursion.lean)
bounds between-grid deviations under the continuous comparison law.

```bash
lake build KiwiLean.P5d.CellMoment KiwiLean.P5d.DiscreteBlocks
lake build KiwiLean.P5d.ResidualTail KiwiLean.P5d.DisjointBlocks KiwiLean.P5d.TailMoment
lake build KiwiLean.P5d.IIDUpper KiwiLean.P5d.FiniteGaussian KiwiLean.P5d.TwoSided
lake env lean -DwarningAsError=true KiwiLean/P5d/IIDUpper.lean
bash replays/check-p5d.sh
```

## P5e strict planar and cone bounds

[Ordered hits](KiwiLean/P5e/OrderedLimit.lean) satisfy a uniform bound that
passes from Gaussian walk meshes to continuous paths. The
[planar Gaussian law](KiwiLean/P5e/WienerMesh.lean) therefore rules out
order-preserving tracking of any straight segment with positive horizontal
length, almost surely. The [adaptive extension](KiwiLean/P5e/AdaptiveTail.lean)
also rules out arbitrarily fine approximate tracking with varying meshes,
origins and directions when the geometric parameters stay bounded and the
horizontal length stays bounded away from zero.
[The segment probability bound](KiwiLean/P5e/SegmentTest.lean) removes the
fixed box and makes the probability arbitrarily small as tolerance shrinks.
[The square-visit bound](KiwiLean/P5e/VisitTail.lean) controls occupied time
cells simultaneously over all spatial squares, with a squared logarithm
and arbitrarily high polynomial tail decay. These are the two path
estimates in Section 1. [The regular-lineage theorem](KiwiLean/P5e/RegularLineage.lean)
checks the simultaneous Section 2 bound: almost surely, all sufficiently
deep lineages have at most one exceptional level per ten levels.
[The small-branching count](KiwiLean/P5e/SmallBranching.lean) checks the
sparse side of Section 4, including that the remaining paths have many
large regular levels. [The spatial count](KiwiLean/P5e/TileTail.lean)
checks a strict exponential saving for dyadic cells with many bend-or-gap
ancestors. [Witness separation](KiwiLean/P5e/SideSpan.lean) and
[segment forcing](KiwiLean/P5e/TileRealization.lean) check local pieces of
the geometric transfer. [The two-grid spatial cover](KiwiLean/P5e/TileCover.lean)
checks a strict exponent saving for charged points, and
[the metric-covering conclusion](KiwiLean/P5e/TimeCover.lean) transfers a
sparse-time-or-spatial-charge decomposition to the all-small-radius covering
bound of exponent below one half.
[The standard planar upper theorem](KiwiLean/P5e/StandardUpper.lean)
now discharges the geometric decomposition and proves the strict upper
bound simultaneously for all monotone restrictions, as well as
$\gamma_2<1/2$. [The walk upper bound](KiwiLean/P5e/PlanarWalkUpper.lean)
gives the corresponding eventual power bound for every centered iid
walk of covariance $c I_2$, $c>0$.

```bash
lake build KiwiLean.P5e.SegmentTest KiwiLean.P5e.VisitTail KiwiLean.P5e.RegularLineage KiwiLean.P5e.CombineCounts
lake build KiwiLean.P5e.StandardUpper KiwiLean.P5e.PlanarWalkUpper
lake env lean -DwarningAsError=true KiwiLean/P5e/SegmentTest.lean
lake env lean -DwarningAsError=true KiwiLean/P5e/VisitTail.lean
```

### Planar lower bound and walk lower powers

[The finite insertion bound](KiwiLean/P5e/BonusGroups.lean) gives probability
at least `(1/16)^32` for 32 successful blocks under the stated iid, reward,
and cap assumptions. [The clipped duration estimate](KiwiLean/P5e/HorizonThreshold.lean)
controls the time budget under a cubic-scale duration tail.
[The continuation bound](KiwiLean/P5e/RestartComposition.lean) combines
a stopped prefix with an exit condition that depends on the stopping
position, assuming the stated product law. [Uniform tube support](KiwiLean/P5e/TubeSupport.lean)
gives a positive probability, uniform over planar target paths starting at zero
with a fixed Lipschitz bound, that the actual standard Wiener path stays inside
a prescribed tube. [The finite-horizon transfer](KiwiLean/P5e/HorizonRate.lean)
converts the stopped reward estimates into an exponent inequality.
[The stopped-path assembly](KiwiLean/P5e/PlanarLower.lean) supplies the
required estimates, including the planar cone exit tail and the compact
entrance estimate. [The planar endpoints](KiwiLean/P5e/PlanarBounds.lean)
verify $1/3<\gamma_2<1/2$ for the Brownian expected cell-count exponent.
They also verify a power above $1/3$ for strict and weak subsequences in
centered iid isotropic walks, in expectation and almost surely, including
an explicit signed-axis specialization. The power bound does not require
the sharp P5d comparison. With that comparison, [the exact walk transfer](KiwiLean/P5e/PlanarWalkExponent.lean)
now identifies the strict and weak walk exponents, in expectation and
almost surely, with this same exponent, including signed-axis walks.
[Planar dimension maxima](KiwiLean/P5e/PlanarDimensionMaxima.lean) checks
that a single compact strictly ordered set attains this exponent as both
Hausdorff and upper Minkowski dimension, and maximizes both dimensions
among all weakly monotone sets.

### General cones and the explicit wedge formula

[The cone interval](KiwiLean/P5e/ConeRanked.lean) applies to every closed
convex pointed cone with nonempty interior in dimension at least two and
positive definite Brownian covariance. Lean checks the attained first
Dirichlet eigenvalue of the whitened exterior and the two-sided exit powers.
For the original cone order, the limiting expected dyadic cell-count
exponent lies strictly above the greedy exit exponent and below one half.
[The wedge specialization](KiwiLean/P5e/WedgeRanked.lean) evaluates the
greedy exponent in terms of the whitened aperture. The separate
[cone walk transfer](KiwiLean/P5e/ConeWalkUpper.lean) is conditional on a sharp
strict lower rate, and is not asserted unconditionally here.

```bash
bash replays/check-p5e.sh --full       # whole ranked entry and explicit wedge formula
bash replays/check-p5e.sh --exact      # exact planar walks and attained dimensions
bash replays/check-p5e.sh --direct     # Brownian bounds and direct walk lower powers
bash replays/check-p5e.sh --brownian   # Brownian lower-bound closure only
```

## P6a linear extension rates

[The two limits](KiwiLean/P6a.lean) hold at every fixed interior density.
[Mesh counts](KiwiLean/P6a/GridVolume.lean) give the clique-polytope volume.
[Discrete pyramids](KiwiLean/P6a/Pyramid.lean) give a volume product bound
for a clique polytope and the complementary [stable-set polytope](KiwiLean/P6a/StableVolume.lean).
The [graph](KiwiLean/P6a/PolytopeStability.lean) and
[poset](KiwiLean/P6a/PosetStability.lean) stability theorems use finite
tolerances for edit distance and part proportions at every interior density.

```bash
lake exe cache get $(awk '/^(public )?import Mathlib\./ {print $NF}' KiwiLean/P6a/*.lean | sort -u)
bash replays/check-p6a.sh
```

## P6b relative linear-extension asymptotics

[The rounded poset constructions](KiwiLean/P6b/FloorParts.lean) satisfy the
finite density thresholds for both extrema, and Lean checks their
[relative Stirling estimate](KiwiLean/P6b/FloorEntropy.lean) and the
[first-order rounding-phase exponent](KiwiLean/P6b/RoundingPhase.lean).
The [finite near-multipartite upper bound](KiwiLean/P6b/ChamberCover.lean)
uses integer mesh counting and an explicit permutation-tail bound.
[The asymptotic near-multipartite bound](KiwiLean/P6b/MultipartiteAsymptotic.lean)
and the [one- and two-vertex deletion estimates](KiwiLean/P6b/DeletionProfile.lean)
are checked. The [mesh fiber bounds](KiwiLean/P6b/ReinsertionFiber.lean) bound
the contribution outside the exceptional projected set.
[The sharp graph theorem](KiwiLean/P6b/SharpGraph.lean) checks the global
upper bound on each open density branch. It uses both deletion inequalities
to rule out internal edges in the selected records. [The leading poset
scales](KiwiLean/P6b/Leading.lean) then give both polynomial factors and the
one-sided limit bounds. The [sharp graph witnesses](KiwiLean/P6b/SharpWitness.lean)
attain the graph upper constant. For irrational small-part mass, there is a
[common subsequence](KiwiLean/P6b/IrrationalExtrema.lean) on which both
normalized poset extrema tend to one. In particular, the upper extremum has
limit superior one and the lower extremum has limit inferior one. Lean
also [rules out convergence](KiwiLean/P6b/IrrationalNonconvergence.lean):
at half-integer phase, the sharp graph bound is uniformly unattainable
because saturation would force the small part too close to an integer.
At [reciprocal densities](KiwiLean/P6b/Reciprocal.lean) $p=1/k$, $k\ge 2$,
both extremal ratios and the normalized graph maximum converge to one with
the stated sharp normalizer. For two parts, [the finite candidate
constructions](KiwiLean/P6b/TwoPartCandidates.lean) and the [loss bound for
selected edges](KiwiLean/P6b/TwoPartEdgeCost.lean) are checked. The latter uses
the [pair-polytope volume bound](KiwiLean/P6b/PairSweepTheorem.lean), which is
[strict for disjoint edges](KiwiLean/P6b/PairSweepStrict.lean).
[Phase constructions](KiwiLean/P6b/TwoPartMaxima.lean) for two parts and
[profile constructions](KiwiLean/P6b/ProfileLower.lean) for three or more
parts now give the candidate bounds for both actual poset extrema.
The [factorial upper estimate](KiwiLean/P6b/SpreadUpper.lean) checks the
large-class correction under its explicit mass and collision hypotheses.
For the two-part converse, the [localized mixed-edge estimate](KiwiLean/P6b/TwoPartLocalized.lean)
accounts for all tested edges after restoring the factorial normalization.
[The midpoint shuffle estimate](KiwiLean/P6b/ShuffleRealization.lean) checks that
almost all masks respect all sparse cross-comparisons simultaneously, with
an explicit bound on the mass lost after forcing fixed slots.
[The forcing bound](KiwiLean/P6b/ShuffleUniform.lean) is uniform for any
fixed number of prescribed slots, for either chain. For exact optimizer
classification, Lean checks the [incomparability equality case](KiwiLean/P6b/IncomparabilityStar.lean):
at least one incomparable pair and exactly one more extension than
incomparable pairs force a star, with the distinguished point incomparable
to a consecutive segment of the remaining chain. The same file checks
the comparison-star equality in the corresponding upper bound.
[Uniform directions between almost completely joined layers](KiwiLean/P6b/MissingDirection.lean)
and the [finite strict comparison with the missing-star candidate](KiwiLean/P6b/ExactStarEnvelope.lean)
are also checked. The latter takes the per-size word counts and the
nonstar remainder bound as hypotheses.
For three or more parts, [the full phase limits](KiwiLean/P6b/ProfileLimits.lean)
now check the matching upper bounds over arbitrary configurations. With the
explicit phase factor, both poset extrema and the attained graph maximum
have the stated asymptotic equivalents. For $0<p\le1/2$,
[exact optimizer localization](KiwiLean/P6b/ExactLocalization.lean)
now checks the near-saturation reduction for both objectives: there are
boundedly many internal edges, sublinearly many missing cross-edges, and
at least one of these two counts is zero. The [inversion recovery
and single-boundary star argument](KiwiLean/P6b/ExactWordInversion.lean)
and [prescribed assignment count](KiwiLean/P6b/ExactWordAssignment.lean)
are checked steps towards the exact local comparison. For $1/2<p<1$,
[the full two-part phase theorem](KiwiLean/P6b/TwoPartLimits.lean)
checks both poset extrema and the attained graph maximum, with the
distinct phase factors. The [resonance example](KiwiLean/P6b/TwoPartResonance.lean)
checks the ratio $27/25$ at $p=17/25$ along $n\equiv3\pmod5$.
The [missing-edge minimum and equality case](KiwiLean/P6b/ExactOrderEquality.lean)
now check, as do [attainment and the complete minimum value formula at
reciprocal densities](KiwiLean/P6b/ExactMinimumValues.lean).
[The exact sorted lists](KiwiLean/P6b/ExactLists.lean) check both optimal
values, all winning ties, and the structural recipes for every fixed
$0<p\le1/2$ and all sufficiently large $n$. The
[exact-count version](KiwiLean/P6b/ExactLevels.lean) compares directly at
the two rounded comparison levels. [The nonstar remainder](KiwiLean/P6b/ExactNonstarRemainder.lean)
and [the full fan counts](KiwiLean/P6b/ExactFanEquality.lean) discharge
the counting estimates used in the upper optimizer theorem. The
result gives the original eventual classification, not an effective
onset in $n$.

```bash
bash replays/check-p6b.sh
```

## P6c Fishburn–Trotter extremizers

[The affine classification](KiwiLean/P6c.lean) checks attainment, the
two-sided order $n^{-r}$ of the maximum divided by $n!$, and all maximizing
orders at exact comparison counts $m=an+b$. Lean handles the complete join
(with its exact maximum), the fixed shortfall, and the noninteger slope.
The separate uniform companion for varying comparison counts is not covered.

```bash
./replays/check-p6c.sh
```

## P16a prime supports

[The exponent theorem](KiwiLean/P16a.lean) covers the full polynomial range of the
excess, with a prescribed witness size uniform in the input family. The
[collection lemma](KiwiLean/P16a/Collection.lean) lets later thinning retain
a surplus even when the bicycles overlap. The [uniform estimate](KiwiLean/P16a/Uniform.lean)
also allows the exponent to vary with n. It implies the moderate-deviation
equivalent above the transition scale. The [full logarithmic equivalent](KiwiLean/P16a/LogEquivalent.lean)
also covers the transition and all smaller values of log(n/t). The theorem
`prime_support_log` needs only π(n) < k eventually and k/n → 0.
The [quantile theorem](KiwiLean/P16a/Quantile.lean) bounds f directly using the
t-th largest number of distinct prime factors. The [explicit equivalent](KiwiLean/P16a/QuantileEquivalent.lean)
includes the endpoint where log(n/t) is little-o of log log n.

The [dense equivalent](KiwiLean/P16a/DenseEquivalent.lean) handles
log log n ≪ log(n/t) ≪ √(log n log log n), where both comparisons here
mean little-o. Its two lower bounds come from a single prime-factor level
and from paired products sharing a prime.

The [transition theorem](KiwiLean/P16a/Transition.lean) proves both
branches of the leading constant for each fixed 0 < c < √2.
The upper bound groups full prime powers into two blocks. The lower
bound uses deletion of overloaded sets in a random sample.

The [global lower bound](KiwiLean/P16a/GlobalLower.lean) is uniform
for 1 ≤ t ≤ n/2. It uses the shifted exponent evaluated at log(t log n)/log n,
capped at 1, and both dense contributions.
The [subcritical upper bound](KiwiLean/P16a/GlobalSubcritical.lean) reaches
log(n/t) ≤ √(log n log log n). The [tilted bound](KiwiLean/P16a/TiltedUpper.lean)
covers log t ≥ 0.505 log n and uses the same witness size for singles and pairs.

The [global theorem](KiwiLean/P16a/GlobalUpper.lean) combines these estimates
with the crossover bound. For every positive excess t = o(n) it gives
Q ≪ f ≪ Q min{log Q, log(2 + t/π(∛n))}. The [corollary](KiwiLean/P16a/LogFactor.lean)
states the error directly as a factor O(log f). The key [graph lemma](KiwiLean/P16a/Forest.lean)
finds s units of excess in a graph with v vertices and v + u edges using
at most 1000s(1 + v/u) log(2 + u/s) edges when 1 ≤ s ≤ u/4.

The [small-excess result](KiwiLean/P16a/SharpEquivalent.lean) uses
[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/127b50e33f6033e2147921167a117af96d9ba4ea)
at its Lean 4.35.0 release. Only the pairing of the large primes requires
`MediumPNT`. That import brings in additional Mathlib modules, so the
following build uses the full Mathlib cache.

```bash
lake exe cache get
bash replays/check-p16a.sh
```

## P15c digital discrepancy

[The four statements](KiwiLean/P15c.lean) cover nets of least quality t, nets
with arbitrary generators and both corresponding sequence bounds. The star
discrepancy is in count units. Fixed permutations of the digits include
digital shifts. The [Fourier argument](KiwiLean/P15c/FourierKernel.lean)
uses a finite sum over roots of unity and a second-moment bound.

```bash
lake exe cache get $(awk '/^(public )?import Mathlib\./ {print $NF}' KiwiLean/P15c/*.lean | sort -u)
bash replays/check-p15c.sh
```

## P7a extremal booksize

[The Lean statements](KiwiLean/P7a.lean) give the sharp fixed-deficit formula and the
growing-deficit asymptotic. The [finite argument](../projects/extremal-booksize/supporting/deficit/lean.md)
uses a single cutoff and a membership count to avoid a subsequence extraction.
The [two-sided bound](KiwiLean/P7a/Fixed.lean) also covers the weak edge threshold.

```bash
lake exe cache get $(awk '/^(public )?import Mathlib\./ {print $NF}' KiwiLean/P7a/*.lean | sort -u)
bash replays/check-p7a.sh
```

## R011 constant unions and intersections

[`acz_union` and `acz_intersection`](KiwiLean/R011Union.lean) give the sharp
maximum for every admissible size. [`acz_equality`, `acz_small_equality` and
`zero_equality`](KiwiLean/R011Equality.lean) classify the extremizers in the
intersection formulation. [`R011.lean`](KiwiLean/R011.lean) gives the equivalent
maximum over the free-coordinate count and the equality criterion in both
formulations. [The proof](../results/posets-and-topology/r011-ahlswede-cai-zhang-constant-union-conjecture/lean-proof.md) replaces the
original entropy argument and numerical search with counting and exact
binomial comparisons.

```bash
export MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"
lake exe cache get $(awk '/^(public )?import Mathlib\./ {print $NF}' KiwiLean/R011*.lean | sort -u)
bash replays/check-r011.sh
```

## R052 large holes

The [four statements](KiwiLean/R052.lean) cover the entire ranked entry.

- `valtr_even` gives the conjectured even dimensions. The [deletion proof](../results/discrete-geometry-and-tilings/r052-large-holes-in-even-dimensions/lean-proof.md) proves `large_holes` in general position for every dimension at least three.
- `valtr_nongeneric` gives the closed-hull result without general position, including the plane. The [ordered proof](../results/discrete-geometry-and-tilings/r052-large-holes-in-even-dimensions/lean-extension.md) uses a second induction on the slope of a linear bound.
- `valtr_bounded_unions` allows a fixed number of overlapping classes. Each bound counts points of one class, and the hole is empty in the whole union.

```bash
export MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"
lake exe cache get $(awk '/^(public )?import Mathlib\./ {print $NF}' KiwiLean/R052/*.lean | sort -u)
bash replays/check-r052.sh
```

## P3a positive weights

The positive-weight existence classification checks in both directions, with the singleton boundary case. The [separate replay](p3a-existence/README.md) pins the external Lean library used for the S-unit theorem. Run it with `--supplement` to check the full ranked claim, including the prescribed-constant criterion, the general least-onset procedure with every minimizing set, and the three exact dyadic examples with uniqueness.

## Full integration replay

Run from this directory. The scope register covers both Lean tracks, including
the modules that are checked directly rather than imported by the Lake root.

```bash
export MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"
mapfile -t imports < <(find KiwiLean -name '*.lean' -print0 | xargs -0 awk '/^(public )?import Mathlib\./ {print $NF}' | sort -u)
lake exe cache get "${imports[@]}"
bash replays/check-lean.sh
bash replays/check-hybrids.sh
```

The Lean script builds the core and then checks each proof file with warnings
as errors and audits the printed axiom dependencies. The hybrid script runs the
six exact external premises and the larger medial-magma companion replay;
it requires Python 3 and a GNU C++17 compiler. The original source-question
tally and the whole-entry badges have different scopes. Use the
[ranked-entry scope register](SCOPES.md) rather than inferring that all
companion claims in a proof packet are formalized.

## Results from the Dot branch

**Counting word-trees (Wave 53.1).**
[`Wave53_1`](KiwiLean/Wave53_1.lean) checks the exact cycle-type formula for arbitrary two-letter words
and the full companion joint cycle-count formula. Replay with `bash replays/check-wave53-1.sh`.

**Fewest bases of coloopless paving matroids (Wave 49.1).**
[`Wave49_1`](KiwiLean/Wave49_1.lean) checks the exact extremal packing formula and its equality cases,
the rank-three formula and uniqueness up to relabeling, the fixed-line refinement,
and the rank-four packing value. Replay with `bash replays/check-wave49-1.sh`.

**The Feigenbaum spectral limit and radius (Wave 11.F).**
[`Wave11F`](KiwiLean/Wave11F.lean) checks uniform convergence of the
empirical adjacency CDFs to a continuous limit with explicit error,
the finite multiplicity bound, and the companion spectral-radius
upper bound and two-term asymptotic. Replay with
`bash replays/check-wave11-f.sh`.

**The one-column binary code comparison (Wave 41.8).**
[`Wave41_8`](KiwiLean/Wave41_8.lean) checks the explicit CNF reduction
into two binary generator matrices, including their exact polynomial
and evaluation-at-two equivalences, plus finite witness counting.
The complexity-class interpretation is not yet a Lean theorem.
Replay with `bash replays/check-wave41-8.sh`.

**Sharp clumsy-packing density for connected palettes (Audit A4).**
[`AuditA4`](KiwiLean/AuditA4.lean) checks the finite synchronized-forest
and blocker-charge argument on a torus, the boundary transfer to
arbitrary lattice packings, and the exact density limit of the
attaining singleton L. Replay with `bash replays/check-audit-a4.sh`.

**The sharp norm of a compressed random permutation (Wave 42.6).**
[`Wave42_6`](KiwiLean/Wave42_6.lean) checks both absolute-constant bounds
on the worst expected operator norm, the failure of the proposed smaller
bound, the large-dimension limit, and the deterministic norm-one regime.
It identifies the actual matrix product and its Mathlib L2 operator norm.
The sparse lower bound uses the first two exact overlap moments rather
than a binomial-product logarithmic estimate. Replay with
`bash replays/check-wave42-6.sh` from this directory.

**The West stack-sorting descent diagonal (Wave 56.7).**
[`west_diagonal_verified`](KiwiLean/Wave56_7Full.lean) proves that for every
n≥5 the actual descent polynomial for (n−4)-stack-sortable permutations
has n−1 distinct negative roots, with the separate base value at n=4.
The coefficient identity is proved in Lean from the recursive West map,
not assumed. The finite tally checks the classifier on the 8! marker
orders in 1,680 smaller groups and uses a carry-free integer encoding
to compare all 134 profile weights at once. The exhaustive calculation
uses kernel reduction; no external executable or native axiom is needed.
Run `bash replays/check-wave56-7.sh` from this directory. The old Python
certificate replay is independent corroboration, not a premise.

**Sharp distortion and rigidity of the permutohedron graph (Wave 36.5).**
[`wave36_5_ranked_closure`](KiwiLean/Wave36_5Closure.lean) proves the literal
product-of-maxima distortion minimum for every `N ≥ 2`, attainment by the
normalized standard orbit, the universal lower bound for every injective map
into any real inner-product space, and the if-and-only-if classification of
all optimal maps up to translation, positive scale, and a linear isometry of
the sum-zero hyperplane. The exact ranked constant is
`sqrt (3N(N-1)/(2(N+1)))`; Lean's `P n` has `N = n+1` labels. The inversion
inequality, weighted interchange Poincaré inequality, and both equality cases
are proved locally, not assumed from the cited literature. From this
directory, run `./replays/check-wave36-5.sh`; the strict thirteen-module cold
replay has 66 allowed-axiom reports. See [the full scope](WAVE36-5-SCOPE.md).

**Full counterexample family for Cushing et al. (Wave 2.5).**
[`wave2_5_ranked_closure`](KiwiLean/Wave2_5Closure.lean) proves that every
clique blow-up of a binary cube with `k ≥ 5` and `m ≥ 2` is connected, has
degree `(k+1)m-1` and diameter `k`, and has minimum normalized Bakry–Émery
curvature strictly above the conjectured bound. The graph is an actual finite
`SimpleGraph`, and `curvature` is the supremum of all valid normalized
curvature bounds for every real test function. Lean checks the exact
two-step neighborhoods, distance-two elimination, and uniform positive
margin without an external oracle. Run `./replays/check-wave2-5.sh`; the
strict five-module cold replay has 33 allowed-axiom reports. The separate
64-vertex radical value is outside the ranked claim. See
[the full scope](WAVE2-5-SCOPE.md).

| Result | Scope | Lean entry point |
|---|---|---|
| Wave 32.3 | ✅ Full ranked closure: actual Johnson-triple graph metric dimension has both sharp finite bounds for every `n≥6`, exact value `8q` at every positive `13q`, and ratio limit `8/13`, with all large block certificates independently kernel-checked. | [`wave32_3_ranked_closure`](KiwiLean/Wave32_3Closure.lean); [scope and strict 20-module replay](WAVE32-3-SCOPE.md), 24 allowed-axiom reports |
| Wave 41.4 | ✅ Full ranked closure: every Young-diagram transversal has a unique terminal form under actual 213→123 moves, with disjoint forks proved by commutation and all 126 remaining size-five floor rows independently kernel-checked. | [`wave41_4_ranked_closure`](KiwiLean/Wave41_4Closure.lean); [scope and strict three-module replay](WAVE41-4-SCOPE.md), 9 allowed-axiom reports |
| R001 | ✅ Full ranked closure: actual Ehrhart fluctuations are characterized up to one positive common scale with exact face indices and optional origin symmetry, together with the full fixed-index least-period spectrum and minimal suffix-LCM realizations. | [`r001_ranked_closure`](KiwiLean/R001Closure.lean); [scope and strict 100-module replay](R001-SCOPE.md), 264 allowed-axiom reports |
| Wave 3.7 | ✅ Full ranked closure: every positive tuple of lower Ehrhart coefficient periods, with leading period one, is realized with exact minimal periods by a full-dimensional convex rational polytope in every positive dimension. | [`wave3_7_ranked_closure`](KiwiLean/Wave3_7Closure.lean); [scope and strict 37-module replay](WAVE3-7-SCOPE.md), 97 allowed-axiom reports |
| Wave 50.8 | ✅ Full ranked closure: actual exact-descent-set permutation and cycle counts have uniformly vanishing worst-case relative error, sharp `1/n + O(1/n²)` bounds, and exact `1/(n−1)` maxima at all sufficiently large odd `n`. | [`wave50_8_ranked_closure`](KiwiLean/Wave50_8Closure.lean); [scope and strict 31-module replay](WAVE50-8-SCOPE.md), 88 allowed-axiom reports |
| Wave 10.3 | ✅ Full ranked closure: actual permanents are asymptotically uniform over every fixed odd prime field, uniformly over independent atom-capped entry laws, with the literal uniform-bit modulo-three model proved as a direct instance. | [`wave10_3_ranked_closure`](KiwiLean/Wave10_3Closure.lean); [scope and strict 22-module replay](WAVE10-3-SCOPE.md), 98 allowed-axiom reports |
| Wave 44.5 | ✅ Full ranked closure: every `q≥2` has transcendental limiting unbordered probability and regular algebraic special values, with the exact simple-pole set, meromorphic natural boundary, and non-D-finiteness proved directly. | [`wave44_5_ranked_closure`](KiwiLean/Wave44_5Closure.lean); [scope and strict 18-module replay](WAVE44-5-SCOPE.md), 49 allowed-axiom reports |
| Wave 4.5 | ✅ Full ranked closure: arbitrary geometric subdivisions satisfy the weighted multicolored Sperner diameter inequality, and the actual Section 6 grid has matching explicit lower/upper `q^(d-r)` growth bounds. | [`wave4_5_ranked_closure`](KiwiLean/Wave4_5Closure.lean); [scope and strict nine-module replay](WAVE4-5-SPERNER-SCOPE.md), 13 allowed-axiom reports |
| Wave 5.7 | ✅ Full ranked closure: exact bounded-treewidth Steiner sparsifiers have the explicit quadratic bound, with a planar width-three wheel family proving `k²/8` edges necessary and all drawing/rim/bag certificates checked. | [`wave5_7_ranked_closure`](KiwiLean/Wave5_7Closure.lean); [scope and strict 31-module replay](WAVE5-7-SCOPE.md), 43 allowed-axiom reports |
| Wave 5.6 | ✅ Full ranked closure: literal 254163 and every even length from six have actual avoidance reciprocals with no entire extension; the 254163 radius is at most eight, and the sparse-exception family is also covered. | [`wave5_6_ranked_closure`](KiwiLean/Wave5_6Closure.lean); [scope and strict seven-module replay](WAVE5-6-SCOPE.md), 39 allowed-axiom reports |
| Audit 2.5 | ✅ Full ranked closure: actual Feigenbaum adjacency spectra are simple at every level `n≥2` and at `n=0`; level one has the exact repeated-root polynomial `(X−2)(X+1)^2`, with the dyadic edge characterization. | [`audit_2_5_ranked_closure`](KiwiLean/Audit2_5Closure.lean); [scope and strict two-module replay](AUDIT-2-5-SCOPE.md), 7 allowed-axiom reports |
| Audit A4 | ✅ Full ranked closure: every finite nonempty connected mixed palette has lower packing density at least `k/Qₖ`, and an explicit Unit palette attains the actual limit `k/Qₖ`, with no periodicity hypothesis. | [`audit_a4_ranked_closure`](KiwiLean/AuditA4Closure.lean); [scope and strict 42-module replay](AUDIT-A4-SCOPE.md), 65 allowed-axiom reports |
| Wave 13.4 | ✅ Full ranked closure: every positive finite ordinary pop-stack depth has an actual sortable/walk count bijection, algebraic generating function, explicit transfer formula, and unique excursion solution. | [`wave13_4_ranked_closure`](KiwiLean/Wave13_4Closure.lean); [scope and strict eight-module replay](WAVE13-4-SCOPE.md), 5 allowed-axiom reports |
| Wave 9.6 | ✅ Full ranked closure: the actual odd few-change-cycle Ramsey order has explicit eventual lower/upper bounds for every `ξ>0` and ratio limit `3/2`, proved by local lower colourings, eligible matchings, regularity, and embedding. | [`wave9_6_ranked_closure`](KiwiLean/Wave9_6Closure.lean); [scope and strict 30-module replay](WAVE9-6-SCOPE.md), 55 allowed-axiom reports |
| Wave 14.4 | ✅ Full ranked closure: the actual Novik–Zheng Λ family has a convex-boundary realization exactly at the initial cross-polytope, and every later member is excluded even at the weaker affine-facet-realization level. | [`wave14_4_ranked_closure`](KiwiLean/Wave14_4Closure.lean); [scope and strict 22-module replay](WAVE14-4-SCOPE.md), 40 allowed-axiom reports |
| Wave 51.2 | ✅ Full ranked closure: the exact histogram-conditional hypergeometric singleton law and the stronger zero-radius forest limit with `m−1` singletons and one component of size `n−m+1`, over all admissible positive-partition sizes. | [`wave51_2_ranked_closure`](KiwiLean/Wave51_2Closure.lean); [scope and strict 16-module replay](WAVE51-2-FOREST-SCOPE.md), 15 allowed-axiom reports |
| Wave 11.F | ✅ Full ranked closure: actual Feigenbaum empirical CDFs have a continuous uniform `5·2⁻ⁿ` limit, and the actual spectral radius satisfies the cube-root bound, explicit `2√n+2+O(n⁻¹ᐟ²)` estimate, and ratio limit two. | [`wave11_f_ranked_closure`](KiwiLean/Wave11FClosure.lean); [scope and strict 24-module replay](WAVE11-F-SCOPE.md), 40 allowed-axiom reports |
| Audit A3 | ✅ Full ranked closure: for every prime, positive degree, and precision, the actual maximum monic-polynomial root count stabilizes exactly at the factorial-valuation threshold, with local recurrence laws and kernel-checked binary cases. | [`audit_a3_ranked_closure`](KiwiLean/AuditA3Closure.lean); [scope and strict 16-module replay](AUDIT-A3-SCOPE.md), 32 allowed-axiom reports |
| Audit 2.3 | ✅ Full ranked closure: for every positive `n`, the minimum over all actual finite degree-six monomial covers equals the smallest colour class, the explicit colour-one class, and the integer Möbius formula `L2 n`. | [`audit_2_3_ranked_closure`](KiwiLean/Audit2_3Closure.lean); [scope and strict 16-module replay](AUDIT2-3-SCOPE.md), 28 allowed-axiom reports |
| Audit D7 | ✅ Full ranked closure: an explicit integer matrix and its rational image each have a determinant-minor antichain strictly larger than every rank, with actual nonzero determinants and inclusion antichain proofs. | [`audit_d7_ranked_closure`](KiwiLean/AuditD7/Closure.lean); [scope and strict 25-module replay](AUDIT-D7-SCOPE.md), 21 allowed-axiom reports |
| Wave 42.6 | ✅ Full ranked closure: the actual matrix worst-mean has absolute-constant order `min(1,p/√d)`, refutes every uniform `√(p/d)` bound, tends to one in the large-ratio regime, and is identified with the subspace supremum. | [`wave42_6_ranked_closure`](KiwiLean/Wave42_6Closure.lean); [scope and strict 29-module replay](WAVE42-6-SCOPE.md), 41 allowed-axiom reports |
| Wave 39.8 | ✅ Full ranked closure: mathlib's ordinary `extremalNumber 70 (cycleGraph 4)` is exactly 301, with a local degree-eight-cut upper proof and a kernel-checked literal 301-edge witness; no external enumeration premise remains. | [`wave39_8_ranked_closure`](KiwiLean/Wave39_8Closure.lean); [scope and strict nine-module replay](WAVE39-8-SCOPE.md), 28 allowed-axiom reports |
| Wave 32.6 | ✅ Full ranked closure: every finite Steiner triple system incidence graph on at least three points has minimum PSD forcing number and exact finite treewidth both equal to `v−2`, proved by local haven and decomposition constructions. | [`wave32_6_ranked_closure`](KiwiLean/Wave32_6Closure.lean); [scope and strict ten-module replay](WAVE32-6-STEINER-PSD-SCOPE.md), 10 allowed-axiom reports |
| Wave 45.3 | ✅ Full ranked closure: exact realizable-position characterization and position-set count for the unique Erdős–Szekeres subsequence, with an executable rolling evaluator and explicit `47*n^4` arithmetic bound. | [`wave45_3_ranked_closure`](KiwiLean/Wave45_3Closure.lean); [scope and strict seven-module replay](WAVE45-3-UNIQUE-POSITIONS-SCOPE.md), 15 allowed-axiom reports |
| Wave 59.2 | ✅ Full ranked closure: the unique integral binomial-basis coefficients of nested binomials are log-concave with interval support for every positive `t,d`, including the exact evaluation identity. | [`wave59_2_ranked_closure`](KiwiLean/Wave59_2Closure.lean); [scope and strict three-module replay](WAVE59-2-NESTED-BINOMIAL-SCOPE.md), 24 allowed-axiom reports |
| Wave 60.4 | ✅ Full ranked closure: divisor-six divergence, the exact even/odd zero-orbit dichotomy and odd formula, plus the explicit periodic-seed and unbounded-orbit classifications for every even divisor. | [`wave60_4_ranked_closure`](KiwiLean/Wave60_4Closure.lean); [scope and strict three-module replay](WAVE60-4-SCOPE.md), 12 allowed-axiom reports |
| Wave 27.8 | ✅ Full ranked closure: every finite `K_{2,3}`-free graph with a medico vertex has an actual injective Boolean-cube embedding preserving all graph distances; connectivity is proved from median uniqueness. | [`wave27_8_ranked_closure`](KiwiLean/Wave27_8Closure.lean); [scope and strict two-module replay](WAVE27-8-PARTIAL-CUBE-SCOPE.md), 4 allowed-axiom reports |
| Wave 42.1 | ✅ Full ranked closure: actual prescribed-size disjoint left-translate packings have density at least one third in every finite group with a sufficiently large solvable subgroup, and one third is sharp. | [`wave42_1_ranked_closure`](KiwiLean/Wave42_1Closure.lean); [scope and strict two-module replay](WAVE42-1-SCOPE.md), 11 allowed-axiom reports |
| Wave 10.4 | ✅ Full ranked closure: balanced binary biadjacency matrices have exact degree `3m−3`, nonzero determinant mod 3, zero permanent after every single-entry residue edit, and arbitrarily large strict-density examples. | [`wave10_4_ranked_closure`](KiwiLean/Wave10_4Closure.lean); [scope and strict two-module replay](WAVE10-4-SCOPE.md), 4 allowed-axiom reports |
| Wave 52.8 | ✅ Full ranked closure: uniform triangular prisms have minimum integer-lattice dimension exactly five, with the same rational height-ratio norm criterion in dimensions three and four. | [`wave52_8_ranked_closure`](KiwiLean/Wave52_8Closure.lean); [scope and strict two-module replay](WAVE52-8-SCOPE.md), 3 allowed-axiom reports |
| Wave 33.1 | ✅ Full ranked closure: the printed per-`n` period equivalence fails in both directions, with a coprime-to-six witness, all checked by Lean kernel reduction. | [`wave33_1_ranked_closure`](KiwiLean/Wave33_1Closure.lean); [scope and strict two-module replay](WAVE33-1-SCOPE.md), 3 allowed-axiom reports |
| Wave 22.7 | ✅ Full ranked closure: every nonempty convex induced subgraph inherits a unique closest-point gate and medico vertex, with all rooted medians preserved. | [`wave22_7_ranked_closure`](KiwiLean/Wave22_7Closure.lean); [scope and strict two-module replay](WAVE22-7-SCOPE.md), 3 allowed-axiom reports |
| Wave 4.3 | ✅ Full ranked closure: `J(Q₄)=1/2` by direct tail bounds over actual topological hosts with no outdegree-one vertex, including sharp topological witnesses. | [`wave4_3_ranked_closure`](KiwiLean/Wave4_3Closure.lean); [scope and strict three-module replay](WAVE4-3-SCOPE.md), 25 allowed-axiom reports |
| Wave 19.1 | ✅ Full ranked closure: exact ordinary/regular invariant triangulation denominator `|H|` for every finite group, plus unbounded denominator/exponent ratio. | [`wave19_1_ranked_closure`](KiwiLean/Wave19_1Closure.lean); [scope and strict eight-module replay](WAVE19-1-SCOPE.md), 21 allowed-axiom reports |
| Wave 2.5 | ✅ Full ranked closure: the actual clique-blowup graphs for every `k ≥ 5`, `m ≥ 2` are connected with exact degree/diameter and strictly violate the normalized curvature bound. | [`wave2_5_ranked_closure`](KiwiLean/Wave2_5Closure.lean); [scope and strict five-module replay](WAVE2-5-SCOPE.md), 33 allowed-axiom reports |
| Wave 36.5 | ✅ Full ranked closure: exact permutohedron distortion for every `N ≥ 2`, universal minimality, attainment, and optimal-map uniqueness up to similarity. | [`wave36_5_ranked_closure`](KiwiLean/Wave36_5Closure.lean); [scope and strict thirteen-module replay](WAVE36-5-SCOPE.md), 66 allowed-axiom reports |
| Wave 54.6 | ✅ Full ranked closure: both exposed-red greedy conjectures in score-difference and own-reward forms, plus the arbitrary-type weighted value/loss bounds. | [`wave54_6_ranked_closure`](KiwiLean/Wave54_6Closure.lean); [scope and strict two-module replay](WAVE54-6-SCOPE.md), 10 allowed-axiom reports |
| Wave 55.6 | ✅ Full ranked closure: every positive-order spectrum containing `1` is realized by a strictly decreasing sequence in the fixed group `ℤ`, with nonempty intersection and repeated summands allowed. | [`wave55_6_ranked_closure`](KiwiLean/Wave55_6Closure.lean); [scope and strict two-module replay](WAVE55-6-SCOPE.md), 8 allowed-axiom reports |
| Wave 51.7 | Lean proves the matching upper bound, the exact interval threshold $I(4)=41$, and the strict gap from the integer threshold. The prior lower bound is witnessed directly. | [`four_colour_interval_threshold`](KiwiLean/Wave51_7Full.lean) |

To fetch the extra prebuilt imports before compiling the results:

```bash
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Finset.Card \
  Mathlib.Basic.Real.Basic Mathlib.Tactic.Linarith Mathlib.Analysis.Convex.KreinMilman \
  Mathlib.Analysis.Convex.Topology Mathlib.Data.Finset.Max Mathlib.Tactic.NormNum Mathlib.Tactic.Push
lake build
```

Wave 51.7 uses an explicit finite instance on the integers 4 through 164
with four colors, enforcing every in-range sum, including repeated summands.
The [Lean replay](replays/wave51-7-lean.sh) checks the resolution certificate
against the colouring rules, derives the obstruction, and transfers it to
arbitrary colourings of the real interval. Run `bash replays/wave51-7-lean.sh`
from this directory. The [independent C++ replay](replays/wave51-7.sh)
uses a layered exhaustive search.

**Full Lean answer: exact C₄-free extremal number at 70 vertices (Wave 39.8).**
[`wave39_8_ranked_closure`](KiwiLean/Wave39_8Closure.lean) proves mathlib's ordinary
`extremalNumber 70 (cycleGraph 4) = 301`. `graph_survives` derives every certificate
field from an actual 302-edge C₄-free graph, while `no_surviving_profile` rules out
every such profile by the local degree-eight complementary cut and aggregate
deficit estimates. The literal 70-vertex witness is kernel-checked to have exactly
301 edges and at most one common neighbor for every distinct pair. No external
enumeration is a premise. Run `./replays/check-wave39-8.sh` for the strict
nine-module cold replay with 28 allowed-axiom reports; see [the full scope](WAVE39-8-SCOPE.md).

**Full Lean answer to the original target of Wave 60.4.** [`wave60_4_ranked_closure`](KiwiLean/Wave60_4Closure.lean) proves divisor-six divergence, the exact even/odd zero-orbit dichotomy and odd formula, and the complete periodic-seed and unbounded-orbit classifications for every even divisor. The all-start dyadic block classification and fixed-point companion are also formalized in [Wave60_4Orbits](KiwiLean/Wave60_4Orbits.lean). Run `./replays/check-wave60-4.sh` for the strict three-module cold replay with 12 allowed-axiom reports; see [the full scope](WAVE60-4-SCOPE.md).

**Full Lean answer to TheoremDB P2550 (Wave 60.1).** [The sharp dyadic-grid
constant at denominator 256 is 1](KiwiLean/Wave60_1.lean). The file proves a
universal upper bound for all grid lengths via the finite maximum principle
and Helly’s theorem, as well as an exact integer witness attaining defect 1
at denominator 256. The witness is checked by symbolic integer arithmetic,
not by an external search. The sharp constants for all other grid lengths
in the written packet are not yet formalized. Cache the additional imports
with `lake exe cache get Mathlib.Analysis.Convex.Radon Mathlib.Tactic.Tauto Mathlib.Tactic.FieldSimp`.

**Full Lean proof: Stankova’s Conjecture 1 (Wave 41.4).**
[`stankova_confluence`](KiwiLean/Wave41_4Certificate.lean) proves that the
213→123 rewrite has a unique terminal form on every Young diagram.
[The reduction](KiwiLean/Wave41_4.lean) checks that moves with disjoint
witnesses commute. Overlapping witnesses use at most five columns, and
Lean checks row/column compression, transfer of joins, termination and
terminal uniqueness. The reflected checker enumerates all small boards
and transversals, proves that a passing check supplies a genuine join, and
uses kernel reduction for the finite check. The headline theorem has only
standard Lean axioms, with no native or external oracle.

The older exact Python replay, `python replays/wave41-4.py`, is optional
independent corroboration and runs up to six dots. The all-rules companion
and 123-avoider surjection are not formalized. Source:
[Stankova (2006), §6.3](https://arxiv.org/pdf/math/0609644#page=24).

**Full Lean proof: Nathanson’s fixed-integer sumset problem (Wave 55.6).**
[`wave55_6_ranked_closure`](KiwiLean/Wave55_6Closure.lean) constructs, for
every `X : Set ℕ` with `1 ∈ X`, a strictly decreasing sequence of subsets of
ℤ with nonempty intersection and exactly the prescribed positive-order
sumset-intersection equalities. `sumset` uses actual `k`-term sums with
repetitions allowed. The proof checks cancellation packets, signed-digit
separation and support cutoff, every included and excluded order, and strict
descent, all without external computation. From this directory, run
`./replays/check-wave55-6.sh`; the strict two-module cold replay has 8
allowed-axiom reports. See [the full scope](WAVE55-6-SCOPE.md).

**Full exact sign theorem for Wave 44.1 (MathOverflow 486510).**
[Lean proves](KiwiLean/Wave44_1.lean) the rectangle-partition Wronskian is strictly
positive exactly on the feasible coefficient interval and identically zero
outside it, with the equal and reversed cases proved by symmetry. The proof pairs
finite column words by swapping their unlocked components, and constructs every
positive-support witness by filling columns. No external replay is required.
The earlier outside-support counterexample is credited in the
[proof packet](../results/enumerative-combinatorics/wave-44-1-partition-wronskian-exact-sign/PROOF.md);
the general-poset companion is not formalized here.

```bash
lake exe cache get Mathlib.Algebra.Polynomial.Derivative Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Prod
lake env lean -DwarningAsError=true KiwiLean/Wave44_1.lean
```

**Full Lean listing for the original anchored-factorization question (Wave 60.6).**
[`listing_exact_sameCycle`](KiwiLean/Wave60_6.lean) checks the deletion/insertion
recursion for every finite labeled domain, anchor set, ordering of free labels,
and target permutation. It enumerates precisely the ordered pairs whose factors
each have one anchor per cycle. The insertion data are recoverable uniquely;
a small executable example is also kernel-checked. The separate closed
character-count formula and its complexity bound are not formalized here.
See the [proof packet](../results/algebra-and-coding/wave-60-6-mo228710-anchored-factorizations/PROOF.md).

**Full Lean proof of unrestricted Q4 inducibility (Wave 4.3).**
[`wave4_3_ranked_closure`](KiwiLean/Wave4_3Closure.lean) proves `J(Q₄) = 1/2`
by direct tail bounds over `Host.Topological`, finite rooted trees with no
outdegree-one vertex. `Host.density` counts actual successful ordered
distinct leaf quadruples over all such quadruples, and the recursive `qEvent`
recognizer identifies induced `Q₄` copies. The upper bound applies to every
sufficiently large topological host; the lower witnesses are explicitly
proved topological two-star trees. This needs no external limit-existence
theorem or computation. Run `./replays/check-wave4-3.sh`; the strict
three-module cold replay has 25 allowed-axiom reports. The separate
degree-three question is outside the ranked claim. See
[the full scope](WAVE4-3-SCOPE.md).

**Exact Steiner sparsifiers at bounded treewidth (Wave 5.7).**
[`Wave5_7`](KiwiLean/Wave5_7.lean) proves that a single subgraph at the
announced budget preserves the minimum edge count for every terminal
subset. The formal planar lower-bound family has a checked width-three
decomposition and a crossing-free drawing with its rim on the outer face;
preserving opposite-pair optima forces every spoke edge. This does not
answer the unbounded-width planar question.
[Replay script](replays/check-wave5-7-steiner-width.sh).

**Algebraic series at every finite ordinary pop-stack depth (Wave 13.4).**
[`Wave13_4`](KiwiLean/Wave13_4.lean) proves algebraicity and the exact
finite transfer formula for the length counts of actual pop-stack-sortable
inversion sequences. It verifies the canonical-layer and walk bijections,
both coefficient identities, and uniqueness of the excursion solution.
The depth bound counts distinct values in each push batch. Unlimited
depth and generalized stacks are not claimed.
[Replay](replays/check-wave13-4-pop-stack.sh) ·
[proof packet](../partials/wave-13-4-all-finite-depth-pop-stack-gf/PROOF.md).

**Full negative answer to the triangulation clause of Stapledon Q3.10 (Wave 19.1).**
[`wave19_1_ranked_closure`](KiwiLean/Wave19_1Closure.lean) proves, for every
finite group `H` in both ordinary and regular modes and every positive `N`,
that `N` belongs to the actual geometric-complex predicate iff `|H|` divides
`N`, and that `|H|` is the least such denominator. The predicate includes the product-simplex space, both
independent actions, affine-lattice coordinates, finite faces, and genuine
regularity by a lifting height function. It also proves an unbounded
denominator/exponent ratio at exponent two. Run
`./replays/check-wave19-1.sh`; the strict eight-module cold replay has 21
allowed-axiom reports. The separate abelian effectiveness companion is
outside the ranked claim. See [the full scope](WAVE19-1-SCOPE.md).

**Unconditional pole locations for consecutive avoidance (Wave 5.6).**
[`FullPole`](KiwiLean/Wave5_6Continuation/FullPole.lean) checks the
continuation of the actual avoidance EGF via the finite-rank approximation
of a cube transfer operator. It removes the former meromorphic-continuation
premise from the pole results. [Scope and replay](WAVE5-6-POLE-SCOPE.md).

**Full Lean negative answer to Elizalde–Noy Question 7.2 (Wave 5.6).**
The [reciprocal avoidance series](KiwiLean/Wave5_6Identity.lean) for
the consecutive pattern 254163 does not converge at 9. Lean proves the
signed first-block decomposition of marked permutations, the
factorial-normalized convolution, and the resulting identity for the
formal reciprocal of the actual avoidance EGF. The growth bound uses
periodic marked clusters in degrees `8l+1` and verifies no sign cancellation
in those degrees. There is no external Goulden–Jackson premise or
computational oracle. The negative-real pole and infinite counterexample
family are separate and not formalized. See the
[proof packet](../results/enumerative-combinatorics/wave-5-6-consecutive-avoidance-not-entire/PROOF.md)
and [Elizalde–Noy, Question 7.2](https://arxiv.org/abs/1210.6061).

## Audit D7: determinant-minor Sperner counterexample

From this directory, build the dependency chain and then replay the final theorem
with warnings treated as errors:

```sh
lake build KiwiLean.AuditD7.RationalWitness
lake env lean -DwarningAsError=true KiwiLean/AuditD7/RationalWitness.lean
```

The bundled numerical slabs prove the seed counts with `decide +kernel`. The
formal result does not call Python or rely on a separately executed certificate.


## Audit 2.5: simple Feigenbaum adjacency spectrum

```sh
lake build KiwiLean.Audit2_5Feigenbaum
lake env lean -DwarningAsError=true KiwiLean/Audit2_5Feigenbaum.lean
```

The formalization covers every level at least two, the simple level-zero
edge, and the level-one triangle exception. It proves both pivot cases by
dyadic elimination, then applies the real spectral theorem. The root
multiplicity result and the exact dyadic adjacency description are checked
without an external replay premise. See the [proof packet](../results/graphs-and-algorithms/audit-2-5-feigenbaum-simple-spectrum/PROOF.md).


## R001: prescribed Ehrhart fluctuations and face indices

[The characterization](KiwiLean/R001/FullCharacterization.lean) checks both
directions in every dimension at least two for the actual lattice counts.
It includes the common integer scale, exact face indices, and existence with
origin symmetry. The [period spectrum](KiwiLean/R001/PeriodSpectrum.lean)
also checks every attainable least period and the componentwise minimal
suffix-LCM indices. Run `bash replays/check-r001.sh` from `formalization/`.
The ordinary polynomial part and the least achievable scale are not claimed.


## P11a: Ford's eleven-divisor endpoint separation

[The Lean statements](KiwiLean/P11a/Main.lean) obtain logarithmic powers one and
two at the square and fourth-power endpoints, and rule out any interval-only
order in Ford's range. The prime estimates come from the pinned
PrimeNumberTheoremAnd dependency. Run `bash replays/check-p11a.sh` from
`formalization/` to replay the proof and check the axioms.

## P9a: uniform quantitative lattice Helly bound (partial)

[The finite-family reduction](KiwiLean/P9a/LatticeHelly.lean) reduces the
quantitative Helly bound to a vertex estimate for lattice polytopes.
[Integral slices](KiwiLean/P9a/LatticeSlice.lean) and [parity](KiwiLean/P9a/LatticeParity.lean)
supply the finite combinatorial steps. [The uniform induction](KiwiLean/P9a/UniformReduction.lean)
derives the claimed bound for all positive dimensions and point counts
from a total-point vertex estimate and a bound on parallel lattice layers.
[The polynomial width theorem](KiwiLean/P9a/PolynomialWidth.lean) checks
the latter directly: all $L$ lattice points lie on at most
$17d^4 L^{1/d}$ parallel lattice hyperplanes. The remaining Lean input is
the total-point vertex estimate with coefficient eventually at most $2^d$.

```bash
lake build KiwiLean.P9a.PolynomialWidth
lake env lean -DwarningAsError=true KiwiLean/P9a/PolynomialWidth.lean
```

## S0001: Aldous’s nonreversible meeting-time conjecture

[Complete signed-generator theorem](KiwiLean/S0001/MeetingFinal.lean) verifies the stronger bound M ≤ 40(n−1)H and the original 160 bound; [cycle sharpness](KiwiLean/S0001/CutCycle.lean) verifies the known sharp order. See [scope and replay](S0001-SCOPE.md).

## S0006: Rademacher–Vempala random-section convexity

[All four manuscript scopes](S0006-SCOPE.md) are verified: the two-plane and affine counterexample, the fixed-dimensional obstruction, the proportional-dimensional theorem, and the exact crossover probability and distance limits. See the [strict replay script](replays/check-s0006.sh).

## S0007: Kemeny’s eventual exact barbell maximizer

[All four manuscript scopes](S0007-SCOPE.md) are verified, including the actual finite graph maximum, asymptotic error, and unrestricted stability and edit characterization. See the [strict replay script](replays/check-s0007.sh).

## S0004: Ellipse maximizes planar convex-position probability

[Full manuscript scope](S0004-SCOPE.md) verified, including the actual normalized iid law and the directional equality characterization. External Alexandrov–Fenchel source licensed and pinned; see the [strict replay script](replays/check-s0004.sh).

## S0002: Schäffer’s unrestricted girth conjecture

[Full ranked scope](S0002-SCOPE.md) verified, including strict unrestricted girth and nonellipsoidal equality at 2π. [Strict replay](replays/check-s0002.sh).

## S0012: Galton–Watson flow dimension

[Both ranked scopes](S0012-SCOPE.md) are verified: the strictly positive intrinsic heavy-tailed witness on actual boundary measures, and the general finite-extra-power strict dimension-drop theorem. [Strict replay](replays/check-s0012.sh).

## S0256: sign-real Elsner bound (✅ full closure)

[Finite-sign averaging, spectral-radius infrastructure, orthonormal Hadamard assembly, and the explicit sharpness family](S0256-SCOPE.md) prove the complete global two-matrix Hölder inequality in every positive dimension, including the dimension-one convention, and an explicit uniform bounded-set corollary. The family `I + J + εE_{n1}` has exact radius gap `ε^(1/(n+1))` and perturbation norm `|ε|`; an explicit counterexample rules out every larger exponent with the literal norm factor. `s0256_ranked_closure` packages the bound and optimality. Run `./replays/check-s0256.sh` for the strict eight-module cold replay and 42 allowed-axiom reports.

## S0333: downward-chain absorption (✅ full ranked closure)

The [complete S0333 formalization](S0333-SCOPE.md) proves the literal all-cuts raw outward bound and both ranked asymptotic families. `Chain.lean` defines the actual binary-word/countdown state with exactly `1+T(2^K-1)` states and a genuine `PMF` kernel. `Routing.lean` constructs the append-only flow and proves `κ ≤ 2/p`, including `κ ≤ 6` at `p = 1/3`. `FinPath.lean` and `RankChain.lean` prove finite-horizon hitting recursions, the gambler’s-ruin excursion bound, and capped-age expectation identities. `Projection.lean` transfers these bounds to the actual chain by an exact rank-weighted dynamic-programming comparison, without assuming an informal strong Markov theorem.

`Family.lean` proves the explicit `p = 1/3`, `n = 2^(K-3)` family with arbitrarily large state spaces and maximum expected absorption at least `(1/16)√N`. `General.lean` proves, for `r = 2^k` and `p = 1/(r+1)`, an `Ω(N^η)` family whenever `(k+1)η ≤ k`, with positive explicit constant and `κ ≤ 2(r+1)`, again with arbitrarily large state spaces. `Closure.lean` defines the finite maximum over all initial states and proves `s0333_ranked_closure_all_eta` for **every real `η < 1`**, including negative exponents. Run `./replays/check-s0333.sh` for the strict ten-module cold replay and 140 allowed-axiom reports.

## S0270: diffuse-trace partitions (first-hit kernels and diagonal refinement)

The [finite trace modules](S0270-SCOPE.md) define killed matrix-power path weights, outside first-hit sums, and the first-positive-hit `traceKernel`. They prove detailed-balance reversal for avoided paths and excursions, detailed balance of the trace on every retained subset, and the normalized restricted-weight corollary. Row mass one follows from stochastic rows together with an explicit outside-hitting hypothesis, which remains undischarged. `Recurrence.lean` proves the first-step identity `hitOutside = traceKernel` for an outside start and a target in `W`, under an explicit summability hypothesis for every avoided path weight. `Refinement.lean` proves `traceKernel P W x x ≤ traceKernel P W' x x` for nonnegative `P`, `W' ⊆ W`, and `x ∈ W'`, using killed-path comparison and explicit summability on the old excursion indices. `Summability.lean` proves that a bound `avoid P W n u z * P z y ≤ C*q^n` with `0 ≤ q < 1` makes every avoided series summable and instantiates the first-step recurrence. The same module proves each avoided sum is at most `C*(1-q)⁻¹` and `hitOutside` is at most `Fintype.card V * (C*(1-q)⁻¹)`. Almost-sure hitting, the actual-chain geometric estimate, trace composition, the quantitative diagonal gain, degree-gap estimates, and the full partition remain open. Run `./replays/check-s0270.sh` for the strict four-module cold replay and 27 allowed-axiom reports.

## S0125: zero-sum flows in simple 2-designs (generic nonvacuity proved)

The [generic flow, exact balancing, positive-relation, and coordinate modules](S0125-SCOPE.md) prove the modular intersection obstructions, determinant `-1`, all explicit inverse-count aggregate equations, the exact `(-1,0)` target, and nonnegative updated counts for `q ≥ 10`. `Design.lean` verifies the rational incidence interface and denominator clearing. `Coordinate.lean` then proves generic nonvacuity directly: for a fixed block `B`, the coefficients `δ(C=B) − |B∩C|/(r−λ) + kλ/(r(r−λ))` lie in the incidence kernel and have `B`-coordinate `1−k/r`. Double counting gives `bk = vr`, so `b > v` implies `k < r`; consequently every nonsymmetric 2-design satisfying the explicit replication/pair hypotheses has a nowhere-zero integral zero-sum flow. The four affine families, disjoint placement, prime sequence, linear bound, and explicit 62-point counterexample remain open. Run `./replays/check-s0125.sh` for the strict five-module cold replay and 40 allowed-axiom reports.

## S0689: Gleason cyclic norms (completion, quotient, and canonical greedy section)

The [weighted-norm modules](S0689-SCOPE.md) define exact finitely supported integer representations and prove `gleasonNorm x ≤ 1` for every integer `x`, `gleasonNorm 1 = 1`, and `factorialDiameter = 1`. For arbitrary admissible sequences, they also prove `min (a 0) (1 / (2 * M)) ≤ norm p a 1` and `0 < norm p a 1` under positive weights, `p 0 = 1`, strict monotonicity, `0 < M`, and the stated generator/weight ratio hypothesis. Additionally, every nonzero finitely supported relation with weighted sum zero has representation cost at least `1/M`: the largest nonzero coefficient and cancellation of its positive generator give the uniform-discreteness estimate needed for the completion. Distinct relations `c,d` consequently satisfy `1/M ≤ representationCost a (c-d)`. The general development also proves `norm 0 = 0`, `norm (-x) = norm x`, and `norm (x+y) ≤ norm x + norm y` by combining finite-support representations and eliminating their infima. `Weighted.lean` now defines the actual summable integer-sequence group and its weighted metric, proves the metric laws, embeds finite supports with exact representation cost, proves finite heads converge through shifted tails, and shows that distinct zero-sum relations are at least `1/M` apart in that metric. `Lp.lean` identifies the group isometrically with the closed scaled-integer coordinate subspace of real `lp`, proving that the weighted-sequence metric is complete. `Quotient.lean` defines the finite-support zero-sum relation subgroup, transfers the uniform `1/M` separation to it, proves it closed by a two-point triangle-inequality argument, and obtains `CompleteSpace` for its normed quotient. The quotient norm and pairwise distance are proved exactly equal to the integer representation infimum, every finite-support class is a canonical integer class, and those integer classes are dense. `Generators.lean` proves that generator classes tend to zero when weights do, and uses finite tail Bézout representations plus a `ZMod` finite-index argument to prove every nonzero integer class is a dense cyclic generator. `FactorialCyclic.lean` supplies explicit consecutive Bézout coefficients and instantiates this for the factorial family. `PartialSums.lean` also proves the greedy-section prerequisite `partialSum p k n / p_n → 0` for every weighted-summable sequence, using a fixed-head/shifted-tail split and the generator-ratio estimate. It also defines the exact integer partial-sum/tail-cost cutoff predicate, proves such cutoffs eventually exist, and verifies balanced-rounding errors at most `1/2` and scaled remainder errors at most `p/2` in `Greedy.lean`. The recursive `greedyUpTo` construction now has exact weighted-sum and support laws, vanishes above the `2|m|` threshold, and is stable at all larger bounds. `greedyExpansion` and its total `strictGreedyExpansion` wrapper therefore give a canonical finite representation with exact weighted sum, independent of the chosen threshold bound. It also proves exact coefficient recovery when `|R| < p_i/2`: rounding `(k*p_i+R)/p_i` returns `k`, and `greedyUpTo` splits off that singleton plus the recursive expansion of `R`. An explicit `GreedyRecovery` predicate now packages any multi-index chain of such decompositions, and `greedyUpTo_eq_of_greedyRecovery` proves the prescribed coefficient sum. New finite estimates bound every partial sum by `M*p_n*representationCost` and show that cost `< ε` with `M*ε < 1/8` forces the normalized partial sum below `1/8`. Shifted tails are also bounded by total weighted norm and finite representation cost, so these hypotheses directly yield `IsGreedyCutoff` at every `n`. `Recovery.lean` now proves the manuscript’s complete finite recovery statement: strong induction recovers the coefficient at a largest support index, and the cutoff theorem gives `greedyUpTo p (s + General.weightedSum p c) N = greedyUpTo p s n + c` for every finite tail, including zero, under the explicit partial-sum, cost, and generator-ratio bounds. `Section.lean` now constructs the canonical section for every arbitrary weighted-summable tail. Finite-window recovery proves independence of all valid cutoffs; explicit finite relations prove the quotient-class identity and invariance under relation shifts. Small metric balls fix the finite head and preserve the cutoff, so the section-minus-sequence difference is locally constant and the section is continuous. `FixedPoint.lean` proves the section idempotent and its fixed-point range clopen. Lifting the section through the relation quotient gives a continuous inverse and hence `greedyRangeQuotientHomeomorph`. Integer-coordinate cylinders are clopen and separate distinct sequences, so the ambient group, the fixed range, and finally the quotient are totally separated. `Dimension.lean` proves products of zero-dimensional spaces zero-dimensional and bounds `X × ℝ` by one for zero-dimensional `X` using clopen cylinders and rational intervals. The coordinate-plus-norm map is proved inducing by exact head/tail norm estimates, transferring `smallInductiveDimension ≤ 1` to the sequence group, fixed range, and relation quotient. `LowerDimension.lean` adds exact coordinate-step distances and proves that bounded sets have inside/outside pairs at arbitrarily small coordinate weight when weights tend to zero. It also proves that Cauchy sequences on opposite sides of a clopen set cannot have mutual distance tending to zero in a complete metric space. The fresh-coordinate reverse dimension construction and explicit Gleason partition assembly remain open. Run `./replays/check-s0689.sh` for the strict fifteen-module cold replay and 169 allowed-axiom reports.

## R200: minimum expected IID permutation LCS (✅ full closure)

The [complete finite-law development](R200-SCOPE.md) proves, for every `n ≥ 1`, that the infimum over all IID laws on permutation words satisfies `n^(1/3) ≤ F(n) ≤ 272 n^(1/3)`. It includes the exact three-permutation lower bound, an explicit restricted law for arbitrary `n`, prime selection, the `n = 1` case, and literal word-LCS/inverse-rank conversion. Run `./replays/check-r200.sh` for the strict cold replay and axiom audit.

## S0282: progression-free thin sumsets (full ranked closure)

`s0282_ranked_closure` proves the complete ranked statement: finite integer sets `A_k` and `S_k` with both sets progression-free, `S_k ⊆ A_k+A_k`, `n_k → ∞`, normalized representation mass tending to one, and the explicit thinning bound `|A_k+A_k| ≤ n_k exp(12 log 5 · log n_k/log log n_k)` for every `k`. `seq_counterexample_eventually` also proves that for every `ε < 1` and `δ > 0`, eventually `ε < mass_k` and `|A_k+A_k| ≤ n_k^(1+δ)`. The construction uses `D=k+200`, `d=D^10`, `m=D`, `w=D^8`, `t=2D^8`, `ℓ=32D^8`, and a Bertrand prime `4D<q≤8D`. The [complete scope and proof architecture](S0282-SCOPE.md) cover the finite syndrome construction, actual integer representation fibers, explicit exponential estimates, sequence limits, and logarithmic growth conversion. Run `./replays/check-s0282.sh` for the strict twenty-two-module cold replay and 179 allowed-axiom reports.

## S0512: fixed-prior coherent disagreement (✅ full closure)

The [complete ranked development](S0512-SCOPE.md) verifies the explicit dual, every pointwise case, all finite attaining constructions, and the exact nonlinear/affine/flat regimes and endpoints. General probability spaces use the equivalent bounded-measurable-test calibration equations. A truncation and `lintegral_iSup` argument proves integrability and zero expectation of every correction `(B-X)f(X)` from the bound on `|x f(x)|` on `[0,1]`, without assuming integrability of `q/x`; monotone convergence then integrates manuscript equation (3). Calibration against `{X=0}` proves the required support condition almost everywhere. Arbitrary-triple reflection and general upper bounds cover every regime and both endpoints. Every finite attaining law is embedded as a genuine `PMF`, with exact prior, calibration, and disagreement identities, and lifted through `ULift` to every universe. `s0512_general_ranked_closure` evaluates the literal general-probability `sSup`: `F_{1/2}(p) = 2p`, `F_1(p) = 0`, and the complete nested formula for every `1/2 < d < 1` and `0 ≤ p ≤ 1/2`. Run `./replays/check-s0512.sh` for the strict eighteen-module cold replay and 178 allowed-axiom reports.

## S0605: jointly ergodic planar matching obstruction (✅ full closure)

The [complete ranked development](S0605-SCOPE.md) constructs a simple, disjoint, stationary, jointly ergodic intensity-one pair using a compact periodic alternative with red `10ℤ²` and blue `((12ℤ² ∪ 15ℤ²) \ 10ℤ²)`. Its common normalized Haar phase is exactly translation-equivariant. Every period-tiling cell has area 36 and exactly 36 points per color; every `6N × 6N` square has exactly `36N²` points per color, proving the standard large-region intensity limit. At every phase, every red-to-blue assignment with pairwise disjoint closed segments is contradictory, without any invariance assumption on the matching. `s0605_ranked_closure` packages the full ranked statement. Run `./replays/check-s0605.sh` for the strict eight-module cold replay and 45 allowed-axiom reports.

## S0580: stationary hitting-time approximation (partial two-state family)

The [exact two-state module](S0580-SCOPE.md) reuses S0001’s uniformization and matrix-exponential infrastructure. It proves the stochastic/stationary laws, exact killed and full transitions, stationary survival and both mean formulas, worst-state TV, logarithmic mixing time, QSD distance, and exact error data. It also proves uniform positive lower bounds for rate, amplitude, QSD, time-zero TV, and normalized-W1 error divided by the mixing ratio; `normalizedW1` is defined directly by the standard survival-integral formula and linked to the mean-normalized hitting law. Only the general-chain ranked scope remains open. Run `./replays/check-s0580.sh` for the nine-module strict cold replay and axiom audit.

## S0410: ternary pure-O interval counterexample (partial)

[Both endpoints, exhaustive midpoint exclusion, and the arbitrary-field level/Hilbert companion](S0410-SCOPE.md) are verified. The midpoint certificate covers all 341,055 ordered quartets in 231 kernel-checked chunks. The companion proves type four, complementary top-multiplication injectivity, and every midpoint Hilbert rank over any field. The exact codimension-one interval property is also proved. The general codimension-two interval theorem required for “first failing codimension exactly three” remains outside the checked scope, so this is not a full ranked closure. Run `S0410_JOBS=2 ./replays/check-s0410.sh` for the strict cold replay.

## S0696: dense graphs with cyclic neighborhoods (§2 and combinatorial surface data complete)

The [permutation-vector development](S0696-SCOPE.md) verifies manuscript §2 end-to-end. It constructs the complete cyclic adjacent-value Gray ordering, deletes its second entry, and proves that the resulting odd cycle has normal moves everywhere except the exact skipped first move. Both move types have the strong unique-sum property for arbitrary permutation-vector summands. The integer and modular developments prove that the deleted vertex set and its adjacent-sum set each have exactly `D!−1` distinct elements, with modular uniqueness modulo `2D+1`. The tagged `A`/`B`/`D` tripartite relation is defined as a simple graph with exact layer-sum constraints, and `orderedTriangle_adjacencies_iff` classifies all three adjacencies of an ordered `A,B,D` triple as precisely the two consecutive-edge orientations. `Links.lean` and `DLinks.lean` prove the exact cyclic links at every `Aₓ` and `Dᵧ`. `BLinks.lean` constructs the odd-`d` bipartite double cover as an explicit two-round Hamiltonian `2d`-cycle and transfers it to every `Bᵧ`. The unified `s0696_induced_neighborSet_hamiltonianCycle` theorem now proves that every vertex’s induced open-neighborhood graph has a Hamiltonian cycle of length exactly `2(D!−1)`. `Counts.lean` proves that every fixed-sum coordinate layer has exactly `(2D+1)^(D−1)` elements and that the total graph has exactly `3(2D+1)^(D−1)` vertices. `Connected.lean` proves global connectedness for `D ≥ 4`: disjoint swapped Gray pairs supply surviving unit differences, a last-coordinate decomposition covers every zero-sum displacement, and additive-closure induction turns those differences into graph paths. `EdgeCounts.lean` proves every vertex has degree `2(D!−1)` and uses the degree-sum formula to compute exactly `e_D = 3(2D+1)^(D−1)(D!−1)` edges. `TriangleCounts.lean` normalizes every arbitrary-tag 3-clique to a unique valid ordered `A,B,D` triangle, proves the ordered-to-unordered map bijective, and parameterizes valid triangles by a zero-sum vector, a cycle index, and a Boolean sign. It thereby proves the exact graph-triangle count `f_D = 2(2D+1)^(D−1)(D!−1) = 2Ld`. `Orientability.lean` defines cyclic predecessors and signed triangle orientations, then proves exactly two oppositely oriented incident triangles at every root edge and, after adjacency normalization and all tag-order cases, at every arbitrary graph edge. `Flag.lean` proves `CliqueFree 4` by tag pigeonhole and packages `s0696_combinatorial_surface_data`: dimension at most two, connectedness, every cyclic link, and arbitrary-edge orientability. `Genus.lean` verifies the exact Euler/genus algebra `g_D = 1 + (1/2)(2D+1)^(D−1)(D!−4)` from the checked counts. `Density.lean` uses Stirling’s global lower bound and elementary layer estimates to prove `n_D² exp(−(1+log 3)D) ≤ e_D`, then proves `D log log n_D ≤ 4 log n_D` and `1 < log n_D`. Combining them gives the explicit base-family ranked bound `n_D² exp(−4(1+log 3) log n_D/log log n_D) ≤ e_D` for every `D ≥ 8`. `Stellar.lean` now verifies one generic stellar edge subdivision on `Option α`: with exactly two distinct nonadjacent common neighbors, the inserted vertex has degree four, old degree changes are explicit, the edge count increases by exactly three, and `CliqueFree 4` is preserved. `StellarS0696.lean` derives the required common-neighbor data for every base-family edge from the verified triangle census and packages the specialized count/flagness theorem. The nested-Option iteration repeatedly subdivides the newest-to-fixed-endpoint edge, whose common pair is preserved, and proves exactly `n_D+k` vertices, `e_D+3k` edges, connectedness, and `CliqueFree 4` for every `k`. `Order.lean` proves the interval selector and `n_{D+1} ≤ 9D n_D`; `PaddingDensity.lean` absorbs the resulting `81D²` factor with explicit logarithm estimates. The final `s0696_all_order_flag_density` theorem exhibits, for every `n ≥ n_8`, a connected `n`-vertex `CliqueFree 4` graph with `n² exp(-(8(1+log 3)+16) log n/log log n)` edges or more. `StellarLinks.lean` proves cyclic-link preservation for every stellar subdivision. The new link is an induced four-cycle; common-neighbor links are ordinary edge subdivisions of the old links; endpoint links are vertex-replacement isomorphisms; and unaffected links lift by `some`. The invariant `AllLinkCycles` requires both a Hamiltonian cycle and induced degree two at every vertex, and `allLinkCycles_nestGraph` iterates the one-step proof through every padding count. `Links.lean` and `BLinks.lean` prove the base-family `IsCycles` obligations by computing explicit two-element neighborhoods in the abstract link graphs and transferring them to every actual `A`/`B`/`D` link. Consequently `s0696_all_order_flag_density` now exhibits, for every sufficiently large `n`, a connected `n`-vertex `CliqueFree 4` graph with cyclic neighborhoods and the explicit density bound. Homeomorphism preservation, topological flag-surface assembly, connected sums, and prescribed-genus constructions remain open. Run `./replays/check-s0696.sh` for the strict twenty-three-module cold replay and 213 allowed-axiom reports.

## S0714: sharp block-dimension gap on polynomial grids (✅ full closure)

The [complete ranked development](S0714-SCOPE.md) proves `s0714_ranked_closure` for every `d ≥ 2`: the explicit diamond-attached grid has cover-graph block dimension at most `d`, exact dimension `d+2`, and exactly `4(4d²+7)^d` vertices. The upper bound uses `d` coordinate orders and two explicit reverse-block orders. The lower bound formalizes threshold palettes, plus/minus diagonal propagation, entrance-face injectivity, and the contradiction `m^d ≤ 2d²m^(d-1)` for `m = 2d²+1`. Cover blocks are analyzed directly using mathlib's Hasse graph and connectedness after vertex deletion: every biconnected set is base-contained or diamond-contained, with respective realizer bounds `d` and `2`. No Product Ramsey theorem or external block upper bound is assumed. Run `./replays/check-s0714.sh` for the strict seventeen-module cold replay and 184 allowed-axiom reports.

## S0141: Lassak's simplex-cycle inequality (✅ full ranked closure)

The [ambient development](S0141-SCOPE.md) proves `lassak_simplex_cycle_ambient` and `lassak_simplex_cycle_ambient_rpow` in an arbitrary real inner product space, using intrinsic Gram-determinant volumes and an arbitrary positive upper bound for simplex volumes in the gauge unit ball. This includes the ranked largest-volume formulation whenever that maximum exists, without assuming an existence theorem. `triangle_perimeter_ge_three_sqrt_three` proves the maximum-area planar corollary. Run `./replays/check-s0141.sh` for the strict four-module cold replay and 12 allowed-axiom reports.

## S0369: distinct-summands Balog–Szemerédi (✅ full ranked closure)

[`s0369_ranked_closure`](S0369-SCOPE.md) packages the complete minimax lower/upper statements, direct-density negative answer, and slow-aspect-ratio failure. `lower_bound_strong` proves the strengthened `c³/16` digit-box estimate; at `q = ⌈1/ε⌉`, `εq ≤ 2` yields the exact ranked `c³/32` lower scale. `ranked_lower_example_all` covers every `n ≥ 1`, including a separate one-dimensional case. `s0369_arbitrary_triple_upper_rectangles` gives the explicit retained-rectangle upper witness. `aspect_ratio_failure_divergent` proves both `ratio ≤ ω(|B|)` and `K|B| < |A|` for arbitrary `K`, so the ratio itself diverges. The earlier imported `εq` mismatch was rejected and is now eliminated. Run `./replays/check-s0369.sh` for the strict three-module cold replay and 33 allowed-axiom reports.

## R229: type-two pure O-sequences and the sharp type threshold (✅ closed)

The [nineteen-module R229 development](R229-SCOPE.md) proves the complete ranked result. `Closure.lean` establishes **`ranked_type_two_unimodal`** for every equal-degree distinct pair in arbitrary codimension and socle degree, with an explicit maximal plateau and strict outer ranges. `Composition.lean` proves stars and bars and exact bounded-composition drop formulas without large enumeration. `Sharp.lean` formalizes the 25-variable, degree-1240 type-three witness `A=x^804 y^413 Z`, `B=x^413 y^804 Z`, `E=(z1...z5)^248`, proving `h803 < h802` and `h803 < h804` via drops `+2252` and `-3603`. **`r229_ranked_closure`** conjoins both obligations. Run `./replays/check-r229.sh` for the strict nineteen-module cold replay, 137 allowed-axiom reports, 600 random statement checks, and the exact sharpness checks.

## R513: degree-sequence hole in dimension ten (✅ full ranked closure)

[`r513_ranked_closure`](R513-SCOPE.md) exhibits the integer vector `(162,171,126,102,228,58,211,266,129,196)` in the actual `convexHull` of all nonempty-edge simple-hypergraph degree sequences on ten vertices and proves that no such hypergraph has that degree sequence. `hole_certificate` kernel-checks the integer coefficient identity; the product convex-hull theorem and `LinearMap.image_convexHull` turn it into genuine polytope membership. For nonrealizability, the common weight `7089` forces every positive-weight edge and excludes every negative-weight edge. The explicit nine zero-weight edges all have even incidence on five marked coordinates, as does their required positive-edge contribution, while the target has odd incidence. Run `./replays/check-r513.sh` for the strict two-module cold replay and 12 allowed-axiom reports. The ranked badge is for dimension ten; the manuscript's higher-dimensional extension and minimality are not claimed.

## S0704: Möbius and stochastic monotonicity without realizable monotonicity (✅ full ranked closure)

[`s0704_ranked_closure`](S0704-SCOPE.md) constructs a strictly positive rational ten-state row-stochastic kernel on an explicit bounded ordinal-sum lattice. Kernel-checked integer certificates prove both Möbius nonnegativity conditions and stochastic monotonicity for every comparable pair and every upset. `Realizable` allows an arbitrary finite list of monotone maps with nonnegative weights summing to one and exact row marginals. The projected-diamond obstruction equals `7/60` for the kernel but is nonpositive for every deterministic isotone map, so every weighted realization is contradictory. Run `./replays/check-s0704.sh` for the strict two-module cold replay and 18 allowed-axiom reports. No minimum-state, reversibility, or Boolean-lattice-family claim is made.

## Wave 1.1: large-width local Ehrhart polynomials (✅ full ranked closure)

[`wave1_1_ranked_closure`](WAVE1-1-SCOPE.md) packages the complete Nill large-width statement for arbitrary full-dimensional lattice polytopes. It proves the explicit coefficientwise inverse-width error relative to the Eulerian vector, positive displayed coefficients, one simple zero at zero and all remaining roots distinct and negative, and the scaled-simplex lower bound showing that the inverse-width exponent is sharp. The formal ambient basis of `d+1` vectors covers every manuscript positive dimension, and the two volume normalizations are related by the stated factorial scaling. Run `./replays/check-wave1-1-cold.sh` for the strict 141-module cold replay and 213 allowed-axiom reports.

## P2a: Speyer’s quadratic coefficient (✅ full ranked closure)

[`speyer_p2a_quadratic`](P2A-SCOPE.md) proves both ranked obligations for the actual normalized Fink–Speyer basis-cone `actualG`: the degree-two coefficient is nonnegative for every finite matroid, and it is monotone for every connected minor of a connected matroid when the minor has at least two elements. Chart independence, the actual diagonal formula, mixed positivity, series/parallel and component reductions, and the connected-minor chain are all local proofs; no external positivity or structural interface remains as a premise. Run `./replays/check-speyer-p2a-cold.sh` for the strict 191-module cold replay and 285 allowed-axiom reports.

## Audit C3: sharp closed-neighborhood maxima (✅ full ranked closure)

[`sharp_ratio_kernel`](AUDIT-C3-SCOPE.md) proves the exact universal bound `81215/144144` for the actual expected number of distinct strict closed-neighborhood maximizers in every finite connected simple graph of order at least two, together with equality exactly for a cycle of length at least five with three pendant leaves per core vertex. The former `Certificate` premise is discharged by `checkedCertificate`: all 93 medium batches and the complete low-certificate tree are kernel-checked, with no Python or native-computation input. Run `./replays/check-audit-c3-cold.sh` for the strict 127-module cold replay and 79 allowed-axiom reports.

## Wave 56.7: real-rooted `(n−4)`-stack-sortable descents (✅ full ranked closure)

[`west_diagonal_verified`](WAVE56-7-SCOPE.md) proves `W_{4,0}=1` and, for every `n≥5`, that the actual West stack-sorting descent polynomial `W_{n,n−4}` is nonzero of degree `n−1` with exactly `n−1` distinct strictly negative real roots. The development derives the formerly external Zhang–Kitaev coefficient identity from the recursive sorting map by exact profile tallies and generating-function extraction, then combines finite root certificates with analytic interlacing. Run `./replays/check-wave56-7-cold.sh` for the strict 177-module cold replay and 175 allowed-axiom reports.

## P2b: Speyer’s nominal penultimate coefficient (✅ full ranked closure)

[`speyer_penultimate_nonnegative`](P2B-SCOPE.md) proves that every finite matroid with `nominalDegree M ≥ 2` has nonnegative actual `actualG` coefficient at `nominalDegree M−1`, where the nominal degree is `min(rank, corank)`. The top-coefficient input is proved locally from the actual exterior chart sign, and the no-packing, component/dual, signed sender/receiver, and Boolean cancellation arguments leave no external structural premise. Run `./replays/check-speyer-p2b-cold.sh` for the strict 565-module cold replay and 826 allowed-axiom reports.

## P2c: low nominal-degree Speyer coefficients (✅ full ranked closure)

[`speyer_small_nominal_degree_nonnegative`](P2C-SCOPE.md) proves both ranked clauses for every finite matroid: all actual `actualG` coefficients are nonnegative when `nominalDegree M ≤ 5`, and the cubic coefficient is nonnegative when `nominalDegree M ≤ 6`. The development uses the verified quadratic and penultimate theorems, local two-sum/direct-sum and cubic-ray arguments, and locally proved rank-five/rank-six circuit gates rather than literature premises. Run `./replays/check-speyer-p2c-cold.sh` for the strict 613-module cold replay and 880 allowed-axiom reports. The rank-six quartic remains outside scope.
