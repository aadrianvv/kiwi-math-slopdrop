# R404: the GPS square normalization from a genuine fixed-annulus law

**Strict, conditional on the original literature inputs. Not the ranked Stauffer theorem.**

`KiwiLean.R404.Triangular.PivotalTest.square_amplitude_from_raw_gps` proves that the true square four-arm probability, multiplied by $R^{5/4}$, converges to a positive constant. Its two inputs are a sharp genuine centered disk arm (with a bounded deterministic boundary collar), and raw weak convergence and bounded second moment for the actual unmarked important-point measure on a fixed round annulus. It does **not** assume a disk/square limit ratio, an independent shape factor, an expectation limit, a limit mass on a point, or a colored-process endpoint.

For $R\ge2$ the actual measure is the sum of atoms at $R^{-1}\operatorname{center}(x)$ over hex centers in the disk of radius $R/2$ with four alternating arms from distinct neighbors to the fixed radius-$R$ circle. Each atom has mass $1/(R^2 S_\square(R))$. Weak convergence and a uniform second moment for the mass in just $B(0,3/8)$ imply expectation convergence of triangular-grid tent probes. The exact count $\sum_{\max(|i|,|j|)\le m}(m-\max(|i|,|j|))=(4m^3-m)/3$ gives limiting probe lattice mass $(4/3)b^2$ after mesh normalization. Actual annular four-arm probabilities near the origin are squeezed by disk arms at $R\pm\|\operatorname{center}(x)\|$ (and at most one tile of boundary discrepancy). Arbitrarily small positive $b$ gives a Cauchy criterion for the square-to-disk normalization; positivity and finiteness are separate consequences of the centered disk sandwich.

[Garban, Pete and Schramm](https://arxiv.org/pdf/1008.1378#page=40), §4.1 Eq. (4.2), Thm 4.3 and Lemma 4.5 Eq. (4.6), are the identified unmarked prior; see also their microscopic square convention in §2.1. The centered-disk source is [Du, Gao, Li and Zhuang](https://arxiv.org/pdf/2205.15901), §1 and §2.2 (sharp polychromatic arms and the discrete-boundary convention). No theorem from these papers is silently introduced as a Lean axiom. Neither full primary result has been ported in this check.

Sources: this branch's `Dec23PivotalAmplitudeRecovery`, `Dec23PivotalTentCounting`, `Dec23PivotalPlaneTent`, `Dec23PivotalFixedCircle`, `Dec23SquareAmplitudeFromPivots` and `Dec23SquareAmplitudeFromGPS` (last commit `edab094df7dfb101e27a4285c176672d03da4076`); the canonical `Dec23GPSLocalBump` and `Dec23GPSAtomicPivotalMean` dependency sources/receipts are at [c243f114](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/c243f11423701b2788a452b45ac48b4bf43d8f1d). The native aggregate uses original square/disk declarations and public geometry, the exact finite-measure source c725a604567a72d31a49282c869bcb8afd4545e414af8958304735309bb68ed8, and the sources above. Strict native Lean `-j1 -DwarningAsError=true --error=hasSorry --stdin`, exit 0. Driver SHA256 (including final newline): `15eed63f64c1aff5c05f4f97594a0137213a9949e2b5a57b0250af4759b18f4d`. This is a scope-audited combined check; it is not a cache rebuild from the two branch heads.

```text
'KiwiLean.R404.PivotalCalibration.of_convergent_probes' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.exact_pyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.pyramid_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.literal_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.circle_first_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.real_pivotal_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.axial_center' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.bump_zero_of_far' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.sample_off' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.volume_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.KiwiLean.R404.Triangular.PivotalTest.weighted_sandwich' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.square_amplitude_from_expected_pivotal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.GPSBump.expected_pivots' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.GPSBump.weighted_sum_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.measurable_important' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.expectation_from_fixed_annulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.PivotalTest.square_amplitude_from_raw_gps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
