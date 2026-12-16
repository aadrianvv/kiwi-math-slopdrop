# R404: near-critical cluster-size profile

These are checked parts of [§5 of the manuscript](../results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/PROOF.md#5-local-limits-in-the-window).

- [Dyadic shell bound](KiwiLean/R404/DyadicLocalBound.lean) proves the
  passage from the shell envelopes (9) to the local estimate (10),
  with an explicit constant and a separate last-shell contribution.
  The percolation shell envelopes are explicit inputs.
- [Grid differences](KiwiLean/R404/GridDifferences.lean) checks exact
  telescoping for the scaled forward differences at fixed parameter
  and the grid Lipschitz bound supplied by a bound on the next difference.

The source does not prove the percolation inputs, the limiting density
or the full ranked claim. There are no added axioms or placeholder proofs.

From `formalization/`, with its existing pinned dependencies:

```sh
lake build +KiwiLean.R404.DyadicLocalBound:olean +KiwiLean.R404.GridDifferences:olean
```

[Affine grid cells](KiwiLean/R404/GridCells.lean) glue at their shared
endpoints and have slope equal to the next grid difference.
[Grid Taylor estimates](KiwiLean/R404/GridTaylor.lean) bound the
remainder in both directions. The
[floored-volume-grid theorem](KiwiLean/R404/FlooredVolumeGrid.lean)
then identifies the next limit as the derivative, using the actual
index `floor(M v)`, divergence of `M`, the respective nodal limits, and
a uniform bound two orders higher. No differentiability or convergence
of a derivative is inserted as a hypothesis. This does not yet obtain
the nodal limits from percolation or identify the zeroth limit as the
density of the limiting measure.

Replay the derivative step with
`lake build +KiwiLean.R404.GridCells:olean +KiwiLean.R404.FlooredVolumeGrid:olean`.

[The floored-grid modulus](KiwiLean/R404/FlooredModulus.lean) also bounds increments uniformly up to the mesh error.

## The shell estimate and tests against the local profile

[Lattice Fourier inversion](KiwiLean/R404/LatticeInversion.lean) checks
the inversion and its forward-difference multiplier. For an actual
measurable finite-volume radial shell, [the shell theorem](KiwiLean/R404/MeasuredShell.lean)
obtains (9) from the explicit exponential characteristic envelope
and an upper bound on one truncated-count moment. Those inputs are
not established here; in particular the reservoir envelope used in
the manuscript is not simply a published percolation theorem.

[Interpolation controls](KiwiLean/R404/InterpolationModulus.lean) give
the true mesh-window Lipschitz bound, and
[histogram tests](KiwiLean/R404/HistogramTests.lean) show that
replacing each lattice atom by a constant-density cell changes a
Lipschitz test by at most mesh × mass × Lipschitz constant. The
density-identification and percolation convergence conclusions are
still separate. Replay these additions with
`lake build +KiwiLean.R404.MeasuredShell:olean +KiwiLean.R404.InterpolationModulus:olean +KiwiLean.R404.HistogramTests:olean`.

## Local limits and the finite-reservoir estimate

[Window compactness](KiwiLean/R404/WindowCompactness.lean) gives compact
families of interpolated profiles on each local window. The
[countable diagonal argument](KiwiLean/R404/WindowDiagonal.lean)
extracts one subsequence for every window and difference order.
[Interpolation limits](KiwiLean/R404/InterpolationLimit.lean) transfer
those limits to the floored grid. [Tent tests](KiwiLean/R404/DensityUniqueness.lean)
determine a continuous profile uniquely, and
[affine histogram tests](KiwiLean/R404/AffineHistogramTests.lean) bound
the test error from replacing each constant cell by its affine profile.
Identification with the actual limiting measure remains open here.

[Reservoir records](KiwiLean/R404/ReservoirRecords.lean) factor the
shell characteristic function on each conditionally independent good
record. The [phase-gap bound](KiwiLean/R404/ReservoirPhaseGap.lean)
derives a one-coordinate contraction from a dominated coupling and a
positive separated phase window. The
[reservoir shell bound](KiwiLean/R404/ReservoirEnvelope.lean) then
supplies (9) from this finite-record setup, including quantitative
control of the bad-record mass, the shell mass and the truncated
moment. The actual percolation construction of those inputs, exterior
products and the terminal whole-plane shell are not proved here.

```sh
lake build +KiwiLean.R404.WindowDiagonal:olean +KiwiLean.R404.InterpolationLimit:olean +KiwiLean.R404.DensityUniqueness:olean +KiwiLean.R404.AffineHistogramTests:olean +KiwiLean.R404.ReservoirEnvelope:olean +KiwiLean.R404.ReservoirPhaseGap:olean
```

## From atom tests to the continuous profile; the terminal shell

[Compact test limits](KiwiLean/R404/WindowTestLimits.lean) show that
interior tent integrals determine a unique profile and remove the need
to pass to a subsequence. [Affine cell sums](KiwiLean/R404/WindowCellIntegral.lean)
are checked against the actual window integral.
[Window atom limits](KiwiLean/R404/WindowAtomLimits.lean) now give
uniform convergence of the interpolated zeroth profile from convergence
of its discrete tent tests, controlling both changes of representation.
[Interior tent coverage](KiwiLean/R404/WindowMeshCover.lean) proves that
the complete mesh cells inside a compact window eventually cover any
interior tent and have the requisite cardinal bound. The actual
percolation weak convergence and full identification of the limiting
measure are not inferred without an atom-test input.

[Exterior recording](KiwiLean/R404/ReservoirExterior.lean) preserves
the original product law of hidden sites. The [coupling estimates](KiwiLean/R404/ReservoirCoupling.lean)
verify the local characteristic gap, including bounded-scale
consecutive counts. [Countable records](KiwiLean/R404/ReservoirCountable.lean)
extend the averaging step to the
[terminal shell](KiwiLean/R404/ReservoirTerminal.lean), without a
truncated-moment premise or an artificial upper cutoff in the volume
sum. The actual geometric construction of good records and their
uniform mass and coupling bounds remain inputs. No full ranked
formalization is claimed.

```sh
lake build +KiwiLean.R404.WindowMeshCover:olean +KiwiLean.R404.ReservoirTerminal:olean +KiwiLean.R404.ReservoirExterior:olean
```

## The triangular site model and identification of local masses

[The product site measure](KiwiLean/R404/TriangularModel.lean) is the
Bernoulli law on open and closed sites of the triangular graph
represented on integer pairs. Reachability uses the six triangular
neighbors. Both the actual origin-cluster size and the cluster radius
in the basis coordinates are measurable. [The shell bridge](KiwiLean/R404/TriangularShell.lean)
identifies the whole-plane-connected truncated count on each finite
shell with that cluster's exact size and specializes both shell bounds.
[Dyadic decomposition](KiwiLean/R404/TriangularDyadic.lean) splits the
forward differences of the actual cluster-size masses for n ≥ 2 into
the finite shells and the terminal shell.

[Normalized tent averaging](KiwiLean/R404/TentApproximation.lean)
recovers ordinary Lipschitz tests with a uniform error bound. The
argument uses [Fubini for the actual kernel](KiwiLean/R404/TentFubini.lean)
and [approximation of interval indicators](KiwiLean/R404/TentBallMeasure.lean).
[Local window mass identification](KiwiLean/R404/WindowDensityMeasure.lean)
then proves that a nonnegative continuous profile giving the limiting
tent integrals integrates to the actual measure of every strictly
interior interval. No atomlessness is assumed.

The percolation weak convergence, the quantitative radius/tail inputs
and the construction of good reservoir records remain outside this
packet. The actual model and local density machinery are checked; the
full ranked percolation result remains partial.

```sh
lake build +KiwiLean.R404.TriangularDyadic:olean +KiwiLean.R404.WindowDensityMeasure:olean
```

[The actual shell sum](KiwiLean/R404/TriangularWindowBound.lean)
now yields equation (10) directly from the typed small and terminal
shell inputs. [The real-scale theorem](KiwiLean/R404/TriangularRealScale.lean)
uses the last dyadic scale and tracks the explicit constant factor.
[Infinite product regrouping](KiwiLean/R404/ReservoirInfiniteProduct.lean)
and [the triangular hidden-mask theorem](KiwiLean/R404/TriangularHiddenMasks.lean)
prove conditional independence for the actual site bits in disjoint
hidden boxes given an exterior-only positive-mass record. Verifying
that the manuscript's selected geometric records satisfy those
hypotheses and the moment and coupling bounds is still required.

Replay with `lake build +KiwiLean.R404.TriangularRealScale:olean +KiwiLean.R404.TriangularHiddenMasks:olean`.

## Deterministic reservoir gluing and actual finite records

[Triangular walks](KiwiLean/R404/TriangularPaths.lean) check first
hits of integer layers. The [reservoir geometry](KiwiLean/R404/TriangularReservoirGeometry.lean)
reroutes paths around certified connected open boundaries and
splits the actual origin cluster into the exterior cluster and
attached visible-boundary components. The
[finite shell decomposition](KiwiLean/R404/TriangularReservoirShell.lean)
checks both exterior readability of the radius test and equality
of the actual total volume with visible mass plus wired masses.
[Actual finite records](KiwiLean/R404/TriangularReservoirRecords.lean)
then construct the record partition and the shell Fourier product
under a prescribed exterior-stable exploration. The construction
does not yet prove that the manuscript's outermost-circuit selection
has that stability, or the probability and local mass bounds.

Replay with `lake build +KiwiLean.R404.TriangularReservoirRecords:olean`.
