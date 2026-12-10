# Open Problem 1 replay

The coefficient in `openProblemOne` belongs to the product series of Andrews–El Bachraoui, equation (1.2), specialized to two colors and parameter m. For every integer m > 4 it has a strictly negative coefficient at some nonnegative index. The source already gives a negative example for m = 5.

The Lean theorem has four explicit inputs:

- `GaussTriangular` is Gauss's triangular-number product identity. Lean reduces the actual product to coefficients of rational factors times the square of the triangular series.
- `FiniteWitnessCheck` requires a negative exact integer coefficient at an index at most 60000 for every m from 5 through 9999. The mirror calls the bundled generator and recomputes each witness by the integer recurrence proved sound in Lean. Neither program uses floating point.
- `ShiftedDiskPoisson` is Poisson summation with the explicit Fourier transform of a translated and modulated compact disk power. The proof of this analytic input by periodization and the radial Bessel integral is in the accompanying proof. Lean handles the problem-specific triangular reflection, periodic modulation, and shifted grids.
- `HankelRealRemainder realBesselJ` gives the real-axis first-omitted-term errors in the even and odd expansions for orders 2 through 5 and positive real arguments, used here only at arguments at least 150, as in DLMF §10.17(iii). Lean checks the numerical error budget including the sixth coefficient.

For the sampling convention, let K(x) = max(R² − ‖x‖², 0)^j and let t = (1/2,1/2). Periodize K(x) exp(2πi s·x/8) on the unit square and evaluate at t. The Fourier coefficient at a is the transform of K at a − s/8. Evaluation at t introduces the factor (−1)^(a₁+a₂). The radial integral gives j! R^(j+1) J_(j+1)(2π Rρ)/(π^j ρ^(j+1)) for ρ > 0. For j ≥ 1 the coefficients decay as O(ρ^(−j−3/2)), so the Fourier series converges absolutely to the continuous periodization. These steps justify the stated external sampling input with the signs and scaling in the Lean definitions.

For m ≥ 10000 Lean selects an odd phase, bounds the signed moments and proves strict negativity. No case beyond the finite range is delegated to numerical sampling.

From the repository root:

```sh
cd results/number-theory-and-additive/audit-1-1-andrews-el-bachraoui-open-problem-1/checks
python3 analytic-andrews-finite-lean-mirror.py
python3 analytic-andrews-constants.py
python3 analytic-andrews-source-crosscheck.py
cd ../../../../formalization
lake build KiwiLean.Audit1_1
for f in KiwiLean/Audit1_1*.lean; do lake env lean -j1 -DwarningAsError=true "$f" || exit 1; done
```

The standard analytic results are external mathematical inputs. The Python witness replay is external computation. Axiom output for the conditional Lean theorem does not discharge either type of premise.
