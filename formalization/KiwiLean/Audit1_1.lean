module

public import KiwiLean.Audit1_1Assemble
public import KiwiLean.Audit1_1SpectralBounds
public import KiwiLean.Audit1_1QuarterPoisson
public import KiwiLean.Audit1_1ImagPoisson

@[expose] public section
namespace KiwiLean.Audit1_1

/-- Open Problem 1 for the product series in equation (1.2), under the
three named classical identities/estimates and the replayed integer checks. -/
theorem openProblemOne (G : GaussTriangular) (P : ShiftedDiskPoisson)
    (H : HankelRealRemainder realBesselJ) (finite : FiniteWitnessCheck)
    {m : ℕ} (hm : 4 < m) : ∃ n : ℕ, PowerSeries.coeff n (sourceSeries m) < 0 := by
  apply source_negative_of_moments G _ finite hm
  apply poissonMomentBounds_of_expansions _ H
  constructor
  · intro j n hj hj' hn
    simpa only [mul_div_assoc] using quarter_poisson P (j := j) (n := n) hj hj' hn
  · intro n hn
    exact imaginary_poisson P (n := n) hn

#print axioms openProblemOne
end KiwiLean.Audit1_1
