# P3a supplement: finite digit states and radial recurrences

This checkpoint does **not** close the attainable-constants converse or the least-onset classification. It leaves the ranked P3a badge unchanged.

For actual normalized positive-weight representations with a positive eventually constant count, Lean checks:

- [A rational Mahler ratio](proof/ExactP3aMahlerRatio.lean), based on the single-direction integral Euler series.
- [Polynomial Mahler form](proof/ExactP3aPolynomialMahler.lean): cyclotomic denominator factors at orders coprime to the base cancel, and the remaining factors can be absorbed into a polynomial multiplier. The resulting constant-one formal series satisfies a polynomial dilation equation.
- [A finite digit kernel](proof/ExactP3aFiniteKernel.lean) for the actual Boolean series.
- [A finite Boolean-state certificate](proof/MahlerFiniteBooleanTest.lean): for a polynomial Mahler presentation, a closed subset of the explicit finite list of candidate multipliers exists exactly when the starting series has Boolean coefficients. This has not yet been connected to the search across all candidate representation numerators.

These results use only the ordinary Lean axioms. To also replay the supplement checkpoint, pass `--supplement` as a third argument to the [existing replay](replay.sh).

## Constants: shared radial and torsion data

- [Prime valuation formula](proof/CyclotomicPrimeMass.lean): each valuation of the eventual constant is the sum of the corresponding cyclotomic prime-power multiplicities and a multiple of the number of weights.
- [Joint arithmetic and radial data](proof/P3aRadialTorsionJoint.lean): the **same** cyclotomic factors counted in the mass formula give the right-hand sides of the radial recurrences. This is a step toward necessity; it does not yet classify the attainable constants.
- [Base-prime residue covers](proof/WeightedCoverSupport.lean): each residue stream of the shifted integral radial profile yields a cover with eventual uniqueness for the original exponent set.
- [Exact cover-excess accounting](proof/CoverExcessAccounting.lean): each removed copy changes the total excess by exactly the number of exponents. A fresh position restores that amount without changing the eventual unit tail. Thus the total excess of a weighted stream is itself realizable by an ordinary cover.
- [Base-prime necessity](proof/P3aActualBasePrimes.lean): for the actual eventual count and a common base, each prime dividing that base has valuation in the required sumset of cover excesses. The residue streams are recombined exactly, and the valuation contributed by the nontorsion factor is absorbed by adding fresh positions.
- [Integral state eigenvalue](proof/MahlerStateRootOrders.lean): at a root of unity fixed by the Mahler dilation, remove the minimum root multiplicity across the nonzero states. Lean proves the resulting scalar is an algebraic integer. This does not yet establish its sharp analytic bound or the off-base valuation formula.
