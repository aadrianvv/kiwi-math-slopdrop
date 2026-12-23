import KiwiLean.S0006.SchurResidual
import KiwiLean.S0006.ChiSquareLaw
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Exact conditional diagonal inverse-Gram law with arbitrary fixed independent
other columns and one genuinely Gaussian column. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem gaussian_residual_gamma (S : Submodule ℝ F) (hd : 0 < Module.finrank ℝ (Sᗮ : Submodule ℝ F)) :
    (stdGaussian F).map (fun x => ‖x - S.starProjection x‖^2) = chiSquaredLaw (Module.finrank ℝ (Sᗮ : Submodule ℝ F)) := by
  rw [gaussian_residual_sq_distribution,gaussianSquareSum_eq_chiSquaredLaw hd]

theorem chiSquared_ae_positive (m : ℝ) : ∀ᵐ x ∂chiSquaredLaw m, 0 < x := by
  apply (ae_withDensity_iff ((measurable_gammaPDFReal _ _).ennreal_ofReal)).mpr
  filter_upwards [volume.ae_ne (0:ℝ)] with x hx hd
  by_contra! h
  exact hd (gammaPDF_of_neg (lt_of_le_of_ne h hx))

theorem stdGaussian_ae_notMem_subspace (S : Submodule ℝ F) (hd : 0 < Module.finrank ℝ (Sᗮ : Submodule ℝ F)) :
    ∀ᵐ x ∂stdGaussian F, x ∉ S := by
  have hh := chiSquared_ae_positive (Module.finrank ℝ (Sᗮ : Submodule ℝ F))
  rw [← gaussian_residual_gamma S hd,ae_map_iff (by fun_prop) measurableSet_Ioi] at hh
  filter_upwards [hh] with x hx h
  have he := S.starProjection_eq_self_iff.mpr h
  simp [he] at hx

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
lemma deletedSpan_snoc_last {k : ℕ} (w : Fin k → F) (x : F) :
    deletedSpan (Fin.snoc w x : Fin (k+1) → F) (Fin.last k) = Submodule.span ℝ (range w) := by
  unfold deletedSpan
  congr 1
  ext y
  constructor
  · rintro ⟨j,hj,rfl⟩
    revert hj
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro l _; exact ⟨l,by simp⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j.castSucc,Fin.castSucc_ne_last j,by simp⟩

/-- Conditional finite Gaussian law for a diagonal element, without a
hypothesis on the distribution of the random column or on its residual. -/
theorem conditional_inverse_gram_last_law {k : ℕ} (w : Fin k → F)
    (hw : LinearIndependent ℝ w) (hk : k < Module.finrank ℝ F) :
    (stdGaussian F).map (fun x => inverseGramQ (Fin.snoc w x : Fin (k+1) → F)
      (Pi.single (Fin.last k) (1:ℝ))) =
      (chiSquaredLaw (Module.finrank ℝ F - k : ℕ)).map (fun t => t⁻¹) := by
  let S := Submodule.span ℝ (range w)
  have hs : Module.finrank ℝ S = k := by simpa [S] using finrank_span_eq_card hw
  have hd : Module.finrank ℝ (Sᗮ : Submodule ℝ F) = Module.finrank ℝ F - k := by
    have H := S.finrank_add_finrank_orthogonal
    omega
  have hp : 0 < Module.finrank ℝ (Sᗮ : Submodule ℝ F) := by omega
  have H := gaussian_residual_gamma S hp
  rw [hd] at H
  rw [← H,Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [stdGaussian_ae_notMem_subspace S hp] with x hx
  have hi := hw.finSnoc hx
  simpa [Function.comp_def,deletedSpan_snoc_last,S] using
    inverseGramQ_diagonal_residual (Fin.snoc w x : Fin (k+1) → F) hi (Fin.last k)

end KiwiLean.S0006
#print axioms KiwiLean.S0006.conditional_inverse_gram_last_law
