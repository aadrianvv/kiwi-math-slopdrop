import KiwiLean.R400.ThetaLambdaTransforms
import KiwiLean.R400.ReflectedSlit

/-!
# BE §7: the actual theta lambda supplies the modular slit data

The reflection law is termwise complex conjugation of the existing
integer-coefficient theta series. The other three fields are supplied
by the existing analytic, omission and S/T developments.
-/

set_option autoImplicit false

open Complex Set
open scoped ComplexConjugate

namespace KiwiLean.R400.ThetaSlitBridge

open IntervalReplay SampleD JacobiProduct StripAmplitude
open ThetaLambdaLaw ThetaLambdaTransforms ReflectedSlit ModularLogDerivative

private theorem nome_reflection (z : ℂ) :
    exactNome (-conj z) = conj (exactNome z) := by
  simp only [exactNome, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  ring

private theorem quarterPrefactor_reflection (z : ℂ) :
    quarterPrefactor (-conj z) = conj (quarterPrefactor z) := by
  unfold quarterPrefactor
  rw [map_mul, map_ofNat, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

private theorem thetaPrefactor_reflection (t : ℕ) (z : ℂ) :
    thetaPrefactor t (-conj z) = conj (thetaPrefactor t z) := by
  by_cases ht : t = 1 <;> simp [thetaPrefactor, ht, quarterPrefactor_reflection]

private theorem integerPowerSeries_conj (c : ℕ → ℕ) (q : ℂ) :
    powerSeries c (conj q) = conj (powerSeries c q) := by
  rw [powerSeries, powerSeries, Complex.conj_tsum]
  apply tsum_congr
  intro n
  simp [modeTerm]

theorem thetaSeries_reflection (t : ℕ) (z : ℂ) :
    thetaSeries t (-conj z) = conj (thetaSeries t z) := by
  simp only [thetaSeries, thetaPrefactor_reflection, nome_reflection, integerPowerSeries_conj, map_mul]

theorem thetaLambda_reflection (z : ℂ) :
    thetaLambda (-conj z) = conj (thetaLambda z) := by
  simp only [thetaLambda, thetaSeries_reflection, map_div₀, map_pow]

/-- Exact modular inputs for the normalized slit construction. -/
noncomputable def thetaUpperModularData : UpperModularData where
  value := thetaLambda
  analytic := by
    have hd : DifferentiableOn ℂ thetaLambda upperHalf :=
      fun z hz => (thetaLambdaData.derivative z hz).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)
  omits := thetaLambdaData.avoids
  conjugates := fun z _ => thetaLambda_reflection z
  periodTwo := fun z hz => by
    simpa only [ThetaLambdaTransforms.T, add_assoc, one_add_one_eq_two] using thetaLambda_T_squared hz
  inversion := fun z hz => by
    simpa only [ThetaLambdaTransforms.S, halfTurn, neg_div, one_div] using thetaLambda_S hz

/-- The actual theta-defined reflected profile already has analyticity and
omission off the two cusps. The only remaining inputs are the normalized
quadrilateral and the two local cusp limits for this exact function. -/
noncomputable def thetaPuncturedSlitData {a : ℝ} (ha : 1 < a) (φ : NormalizedQuadrilateral a)
    (cusps : CuspLimits thetaUpperModularData φ) : UpperExtremal.PuncturedSlitData
      (UpperExtremal.coveringParameter a) :=
  puncturedSlitData ha thetaUpperModularData φ cusps

/-- The witness at the exact BE covering parameter; no final disk map is an input. -/
theorem exists_BE_holomorphic_witness {a : ℝ} (ha : 1 < a) (φ : NormalizedQuadrilateral a)
    (cusps : CuspLimits thetaUpperModularData φ) :
    let μ := UpperExtremal.coveringParameter a
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h UpperExtremal.unitDisk ∧
      (∀ z ∈ UpperExtremal.unitDisk, h z = 0 ↔ z = -(μ : ℂ)) ∧
      (∀ z ∈ UpperExtremal.unitDisk, h z = 1 ↔ z = (μ : ℂ)) ∧
      analyticOrderAt h (-(μ : ℂ)) = 2 ∧
      analyticOrderAt (fun z => h z - 1) (μ : ℂ) = 1 ∧ UpperExtremal.markedRadius h = μ := by
  have bounds := UpperExtremal.coveringParameter_bounds ha
  exact UpperExtremal.exists_marked_holomorphic_witness_of_puncturedSlit bounds.1 bounds.2
    (thetaPuncturedSlitData ha φ cusps)

end KiwiLean.R400.ThetaSlitBridge
