import KiwiLean.S0006.PlaneProb
import KiwiLean.S0006.Exponential

namespace KiwiLean.S0006
open scoped ENNReal
open Set MeasureTheory

private lemma ofReal_sum2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal b = ENNReal.ofReal (2*a+b) := by
  rw [← ENNReal.ofReal_add ha ha, ← ENNReal.ofReal_add (add_nonneg ha ha) hb]
  congr 1; ring

private lemma ofReal_sum3 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal b + ENNReal.ofReal b =
      ENNReal.ofReal (3*a+3*b) := by
  rw [← ENNReal.ofReal_add ha ha, ← ENNReal.ofReal_add (add_nonneg ha ha) ha,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg ha ha) ha) hb,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg ha ha) ha) hb) hb,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg ha ha) ha) hb) hb) hb]
  congr 1; ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem central_failure_exponential (hm : 1 ≤ Module.finrank ℝ F) :
    (uniform F).prod (uniform F) (centralFailure F) ≤
      ENNReal.ofReal (expFactor*Real.exp (-expRate*(Module.finrank ℝ F+1:ℕ))) := by
  have h := central_failure_probability (F := F)
  change _ ≤ ENNReal.ofReal (latCoeff _) + ENNReal.ofReal (latCoeff _) + ENNReal.ofReal (angCoeff _) at h
  rw [ofReal_sum2 _ _ (latCoeff_nonneg _) (angCoeff_nonneg _)] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (central_coefficients_bound _ hm))

theorem affine_failure_exponential (hm : 1 ≤ Module.finrank ℝ F) :
    measureTriple F (affineFailure F) ≤
      ENNReal.ofReal (expFactor*Real.exp (-expRate*(Module.finrank ℝ F+1:ℕ))) := by
  have h := affine_failure_probability (F := F)
  change _ ≤ ENNReal.ofReal (latCoeff _) + ENNReal.ofReal (latCoeff _) + ENNReal.ofReal (latCoeff _) +
    ENNReal.ofReal (angCoeff _) + ENNReal.ofReal (angCoeff _) + ENNReal.ofReal (angCoeff _) at h
  rw [ofReal_sum3 _ _ (latCoeff_nonneg _) (angCoeff_nonneg _)] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (coefficients_bound _ hm))

end KiwiLean.S0006
